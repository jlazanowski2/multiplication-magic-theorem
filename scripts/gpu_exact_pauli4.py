#!/usr/bin/env python3
"""
Standalone exact Pauli-4 / 2-Renyi stabilizer entropy verification script for:
  "Exact 2-Renyi Stabilizer Entropy Laws for Binary Addition and Multiplication"

Zero external repository dependencies (stdlib + NumPy only; optional CuPy or
stock NVIDIA CUDA Driver + NVRTC via ctypes on Windows/Linux).

Computes exact arbitrary-precision integer values of
    Pauli(n, f) = sum_{a, b in F_2^n} WHT_n((-1)^{f(x) ^ f(x ^ a)})[b]^4
    N_odd(n, f) = (2^{4n} - Pauli(n, f) / 2^n) / 2
    2^{M_2(f)}  = 2^{5n} / Pauli(n, f)  = 2^e / D   (D odd)

across all five arithmetic families reported in the paper:
  1. Addition carry c_k (2k qubits) and reduced g_k (2k-1 qubits), k = 1..8
  2. Reduced odd-multiplication core h_k (2k-5 qubits), k = 4..11
  3. Reduced transition column T_m^{red} (2m+1 qubits), m = 1..8
  4. All-operand multiplication bit_k(x * y) (2k qubits), k = 2..9
  5. Congruence-restricted cores bit_k((2^m u + 1)(2^m v + 1)), m in {3, 4, 5}
     plus the m = 6, k = 16 (j = 4, n_red = 19) single-carry confirmation.

Modes:
  --mode auto            Use CUDA GPU if available, otherwise fall back cleanly to CPU.
  --mode cpu             Exact pure NumPy/Python FWHT (no GPU required; covers n <= max_cpu_qubits).
  --mode gpu             Overflow-free 128-bit CUDA 2D FWHT (covers all tables up to n_red = 19)
                         with mandatory bit-exact CPU == GPU cross-verification for n <= max_cpu_qubits
                         and 32 * Pauli(n-1, red) == Pauli(n, core) verification at n = 18.
  --max-cpu-qubits INT   Maximum qubit count n evaluated on CPU in the adjustable family loops
                         (default: 13; fixed checks in Sections 1, 6, 7, 8 always run up to
                         n = 15/17 on CPU; set to 17 to reproduce every n <= 17 row across all
                         tables on pure CPU via 3-limb 16-bit split accumulation, exact up to n = 24).
"""

from __future__ import annotations

import argparse
import ctypes
import glob
import itertools
import os
import sys
import time
from fractions import Fraction
from math import log2
from pathlib import Path
from typing import Any, Optional, Sequence, Tuple, Union

import numpy as np


# ---------------------------------------------------------------------------
# Basic arithmetic helpers
# ---------------------------------------------------------------------------

def v2(x: int) -> int:
    if x == 0:
        return -1
    return (x & -x).bit_length() - 1


def summarize_pauli(n: int, P: int) -> dict:
    assert P > 0 and (P & ((1 << n) - 1)) == 0, f"Invalid Pauli sum P={P} for n={n}"
    vP = v2(P)
    N_odd = ((1 << (4 * n)) - (P >> n)) >> 1
    vN = v2(N_odd)
    fr = Fraction(1 << (5 * n), P)
    e = fr.numerator.bit_length() - 1
    assert fr.numerator == (1 << e), f"Numerator not power of 2: {fr}"
    D = fr.denominator
    assert D % 2 == 1
    M2 = 5 * n - log2(P)
    return {
        "n": n,
        "P": P,
        "v2_P": vP,
        "v2_P_minus_n": vP - n,
        "N_odd": N_odd,
        "v2_N_odd": vN,
        "e": e,
        "D": D,
        "M2": M2,
    }


# ---------------------------------------------------------------------------
# Truth-table builders (matching Lean definitions bit-for-bit)
# ---------------------------------------------------------------------------

def truth_add_carry(k: int) -> Tuple[np.ndarray, int]:
    """addCarryFn k: c_k(x, y) = 1[x + y >= 2^k] on n = 2k qubits."""
    n = 2 * k
    idx = np.arange(1 << n, dtype=np.int64)
    x = idx & ((1 << k) - 1)
    y = idx >> k
    return ((x + y) >= (1 << k)).astype(np.int8), n


def truth_add_g(k: int) -> Tuple[np.ndarray, int]:
    """gFn k: reduced addition carry g_k(S, x, y) = S * 1[x + y >= 2^{k-1}] on n = 2k - 1 qubits."""
    assert k >= 1
    n = 2 * k - 1
    m = k - 1
    idx = np.arange(1 << n, dtype=np.int64)
    mask = (1 << m) - 1
    x = idx & mask
    y = (idx >> m) & mask
    S = idx >> (2 * m)
    carry = ((x + y) >= (1 << m)).astype(np.int64)
    return (S * carry).astype(np.int8), n


def truth_h(k: int) -> Tuple[np.ndarray, int]:
    """hFn k: 3-qubit-reduced odd-multiplication core h_k(S, u, v) on n = 2k - 5 qubits."""
    assert k >= 4
    r = k - 3
    n = 2 * r + 1
    mask = (1 << r) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    u = idx & mask
    v = (idx >> r) & mask
    S = idx >> (2 * r)
    prod = (4 * u + 1) * (4 * v + 1) + (S << (k - 1))
    return ((prod >> k) & 1).astype(np.int8), n


def truth_odd_mult(k: int) -> Tuple[np.ndarray, int]:
    """multColFn k k: M_{k,k}(u, v) = bit_k((2u+1)(2v+1)) on n = 2(k-1) qubits."""
    m = k - 1
    n = 2 * m
    mask = (1 << m) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    u = idx & mask
    v = idx >> m
    return ((((2 * u + 1) * (2 * v + 1)) >> k) & 1).astype(np.int8), n


def truth_2powm_core(m: int, k: int) -> Tuple[np.ndarray, int]:
    """Congruence-restricted core bit_k((2^m u + 1)(2^m v + 1)) on n = 2(k - m) qubits."""
    assert k > m >= 1
    r = k - m
    n = 2 * r
    mask = (1 << r) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    u = idx & mask
    v = idx >> r
    prod = ((u << m) | 1) * ((v << m) | 1)
    return ((prod >> k) & 1).astype(np.int8), n


def truth_2powm_red(m: int, k: int) -> Tuple[np.ndarray, int]:
    """1-qubit-reduced congruence core h_k^{(m)}(S, u_lo, v_lo) = bit_k((2^m u_lo + 1)(2^m v_lo + 1) + S * 2^{k-1})
       on n_red = 2(k - m) - 1 qubits (m >= 2, k >= m + 2)."""
    assert m >= 2 and k >= m + 2
    r = k - m - 1
    n = 2 * r + 1
    mask = (1 << r) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    u = idx & mask
    v = (idx >> r) & mask
    S = idx >> (2 * r)
    prod = (((u << m) | 1) * ((v << m) | 1)) + (S << (k - 1))
    return ((prod >> k) & 1).astype(np.int8), n


def truth_trans_red(m: int) -> Tuple[np.ndarray, int]:
    """transRedFn m in TransitionColumn.lean:
       Maj(S, u_0 v_0, c_m(u, v)) = (S * (u_0 v_0 + c_m) + u_0 v_0 * c_m) mod 2
       on n = 2m + 1 qubits."""
    assert m >= 1
    n = 2 * m + 1
    mask = (1 << m) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    u = idx & mask
    v = (idx >> m) & mask
    S = idx >> (2 * m)
    cm = ((u + v) >= (1 << m)).astype(np.int64)
    uv0 = (u & 1) * (v & 1)
    maj = (S * (uv0 + cm) + uv0 * cm) & 1
    if m >= 2:
        # Verify exact quadratic-phase relation to bit_{2m+1}((2^m u + 1)(2^m v + 1) + S * 2^{2m})
        raw = (((((u << m) | 1) * ((v << m) | 1) + (S << (2 * m))) >> (2 * m + 1)) & 1)
        quad = ((u & 1) * ((v >> 1) & 1)) ^ (((u >> 1) & 1) * (v & 1))
        assert np.array_equal(raw, maj ^ quad), f"Quadratic phase mismatch at m={m}"
    return maj.astype(np.int8), n


def truth_all_mult(k: int) -> Tuple[np.ndarray, int]:
    """All-operand multiplication bit_k(x * y) on n = 2k qubits."""
    n = 2 * k
    mask = (1 << k) - 1
    idx = np.arange(1 << n, dtype=np.int64)
    x = idx & mask
    y = idx >> k
    return (((x * y) >> k) & 1).astype(np.int8), n


# ---------------------------------------------------------------------------
# Exact CPU FWHT engine (overflow-free int64/uint64 + Python bigints)
# ---------------------------------------------------------------------------

def fwht_inplace_rows(mat: np.ndarray) -> np.ndarray:
    """In-place FWHT along axis=-1 for 2D array (B, N) where N = 2^n."""
    N = mat.shape[-1]
    h = 1
    while h < N:
        v = mat.reshape(-1, N // (2 * h), 2, h)
        a = v[:, :, 0, :].copy()
        b = v[:, :, 1, :]
        v[:, :, 0, :] = a + b
        v[:, :, 1, :] = a - b
        h <<= 1
    return mat


def certify_dim_K_exact(f_bits: np.ndarray, n: int, max_probes: int = 16, seed: int = 1) -> int:
    """Exact linear-structure dimension dim K(f) in O(probes * n * 2^n) time.

    Uses the exact inclusion K(f) <= LS(D_c f) for every probe direction c, where
    LS(g) = {a : |autocorr((-1)^g)[a]| == 2^n} is computed in two 1D FWHTs
    (Parseval bounds all intermediate sums by 2^{2n} << 2^{63} for n <= 20).
    Every surviving candidate a != 0 is then verified directly via
    max_b |WHT_n((-1)^{D_a f})[b]| == 2^n, and subspace XOR-closure is asserted.
    """
    if n == 0:
        return 0
    N = 1 << n
    assert f_bits.shape == (N,)
    F = (1 - 2 * f_bits.astype(np.int64))
    idx = np.arange(N, dtype=np.int64)
    rng = np.random.default_rng(seed)
    cand = np.ones(N, dtype=bool)

    for _ in range(max_probes):
        c = int(rng.integers(1, N))
        G = (F * F[idx ^ c]).reshape(1, N)
        W = fwht_inplace_rows(G)[0]
        R = fwht_inplace_rows((W * W).reshape(1, N))[0] // N
        cand &= (np.abs(R) == N)
        if int(np.sum(cand)) == 1:
            break

    K = [0]
    for a in np.nonzero(cand)[0].tolist():
        if a == 0:
            continue
        Wa = fwht_inplace_rows((F * F[idx ^ a]).reshape(1, N))[0]
        if int(np.max(np.abs(Wa))) == N:
            K.append(a)

    Kset = set(K)
    assert all((x ^ y) in Kset for x in K for y in K), "K(f) failed subspace closure"
    dim_K = len(K).bit_length() - 1
    assert (1 << dim_K) == len(K)
    return dim_K


def _sum_fourth_3limb_rows(half: np.ndarray) -> int:
    """Exact sum of (half)^4 across all elements using 3 x 16-bit limbs on h^2.

    Overflow analysis for n <= 24:
      |W| <= 2^n <= 2^24  ==>  |half| = |W/2| <= 2^23  ==>  h2 = half^2 <= 2^46 < 2^48.
      Decomposing h2 = c0 + 2^16 c1 + 2^32 c2 with c0, c1, c2 in [0, 2^16 - 1] (uint64):
        h2^2 = c0^2 + 2^17 (c0*c1) + 2^32 (c1^2 + 2*c0*c2) + 2^49 (c1*c2) + 2^64 c2^2.
      Across up to 2^24 columns per row, each uint64 limb sum is <= 3 * 2^32 * 2^24 < 2^58 < 2^64.
    """
    h2 = (half * half).astype(np.uint64)
    c0 = h2 & np.uint64(0xFFFF)
    c1 = (h2 >> np.uint64(16)) & np.uint64(0xFFFF)
    c2 = h2 >> np.uint64(32)
    s0 = np.sum(c0 * c0, axis=1, dtype=np.uint64)
    s01 = np.sum(c0 * c1, axis=1, dtype=np.uint64)
    s2 = np.sum(c1 * c1 + np.uint64(2) * c0 * c2, axis=1, dtype=np.uint64)
    s12 = np.sum(c1 * c2, axis=1, dtype=np.uint64)
    s4 = np.sum(c2 * c2, axis=1, dtype=np.uint64)
    acc = 0
    for r0, r01, r2, r12, r4 in zip(s0, s01, s2, s12, s4):
        acc += int(r0) + (int(r01) << 17) + (int(r2) << 32) + (int(r12) << 49) + (int(r4) << 64)
    return acc


def cpu_exact_pauli4(f_bits: np.ndarray, n: int, compute_dim_K: bool = False) -> Tuple[int, Optional[int]]:
    """Exact CPU Pauli-4 sum using batched in-place FWHT and overflow-free integer accumulation (n <= 24)."""
    assert n <= 24, "3-limb uint64 accumulator is certified overflow-free up to n = 24"
    N = 1 << n
    assert f_bits.shape == (N,)
    signs = (1 - 2 * f_bits.astype(np.int64))
    idx = np.arange(N, dtype=np.int64)
    batch = max(1, min(N, (1 << 20) // max(N, 1)))
    total_div16 = 0
    k_linear_count = 0

    for a0 in range(0, N, batch):
        a1 = min(N, a0 + batch)
        a_vec = np.arange(a0, a1, dtype=np.int64)[:, None]
        g = signs[None, :] * signs[idx[None, :] ^ a_vec]
        fwht_inplace_rows(g)
        if compute_dim_K:
            k_linear_count += int(np.sum(np.max(np.abs(g), axis=1) == N))
        if n == 0:
            total_div16 += int(np.sum(g.astype(object) ** 4))
        elif n <= 16:
            half = g >> 1
            h2 = (half * half).astype(np.uint64)
            row_sums = np.sum(h2 * h2, axis=1, dtype=np.uint64)
            limb_check = _sum_fourth_3limb_rows(half) if (n == 8 and a0 == 0) else None
            row_total = sum(int(x) for x in row_sums)
            if limb_check is not None:
                assert limb_check == row_total, "3-limb self-test failed"
            total_div16 += row_total
        else:
            half = g >> 1
            total_div16 += _sum_fourth_3limb_rows(half)

    P = total_div16 if n == 0 else (total_div16 << 4)
    dim_K = None
    if compute_dim_K:
        assert k_linear_count > 0 and (k_linear_count & (k_linear_count - 1)) == 0
        dim_K = k_linear_count.bit_length() - 1
    return P, dim_K


def derive_j2_spectral_closed_form() -> dict[int, Fraction]:
    """Derive the exact 5-term closed form for offset j = 2 (k = 2m + 2, m >= 2)
    directly from the 256-state RM(1,3) carry-transfer spectral projectors over Z[1/105]
    (zero table fitting).
    """
    rm13 = []
    for c0, c1, c2, c3 in itertools.product([0, 1], repeat=4):
        mask = 0
        for alpha in range(8):
            a1, a2, a3 = alpha & 1, (alpha >> 1) & 1, (alpha >> 2) & 1
            if c0 ^ (c1 & a1) ^ (c2 & a2) ^ (c3 & a3):
                mask |= (1 << alpha)
        rm13.append(mask)
    rm13_set = set(rm13)

    P = np.zeros((256, 256), dtype=np.int64)
    for J in range(256):
        for M in rm13:
            if (J & (~M & 255)) in rm13_set:
                P[J, J & M] += 16

    eigs = [256, 128, 64, 32, 16]
    I256 = np.eye(256, dtype=object)
    P_obj = P.astype(object)
    ann = I256.copy()
    for lam in eigs:
        ann = ann @ (P_obj - lam * I256)
    assert np.all(ann == 0), "Minimal polynomial (P-256)(P-128)(P-64)(P-32)(P-16) != 0"

    E_proj: dict[int, np.ndarray] = {}
    for lam in eigs:
        num = I256.copy()
        denom = 1
        for mu in eigs:
            if mu != lam:
                num = num @ (P_obj - mu * I256)
                denom *= (lam - mu)
        E_mat = (num * 105) // denom
        assert np.array_equal(E_mat * denom, num * 105)
        E_proj[lam] = E_mat.astype(np.int64)

    vC_mat = np.zeros((256, 256), dtype=np.int64)
    for C in range(256):
        for K in range(256):
            vC_mat[C, K] = -1 if (bin(C & K).count("1") & 1) else 1
    EvC = {lam: (E_proj[lam] @ vC_mat.T) for lam in eigs}

    # 7-bit reduced bottom space (a<4, b<4, X<4, Y<2), t = X + Y + a*b
    G0 = np.zeros(128, dtype=np.uint8)
    G1 = np.zeros(128, dtype=np.uint8)
    C_in = np.zeros(128, dtype=np.uint8)
    for z in range(128):
        a, b, X, Y = z & 3, (z >> 2) & 3, (z >> 4) & 3, (z >> 6) & 1
        t = X + Y + a * b
        G0[z] = (t >> 2) & 1
        G1[z] = 1 if (t & 3) == 3 else 0
        C_in[z] = 1 if (a + b >= 4) else 0

    def rref_subspaces_7():
        yield 0, ()
        for v1 in range(1, 128):
            p1 = v1.bit_length() - 1
            yield 1, (v1,)
            for p2 in range(p1):
                if (v1 >> p2) & 1:
                    continue
                for low2 in range(1 << p2):
                    v2 = (1 << p2) | low2
                    yield 2, (v1, v2)
                    for p3 in range(p2):
                        if ((v1 >> p3) & 1) or ((v2 >> p3) & 1):
                            continue
                        for low3 in range(1 << p3):
                            yield 3, (v1, v2, (1 << p3) | low3)

    surj_counts = {0: 1, 1: 7, 2: 42, 3: 168}
    spec_totals = {lam: 0 for lam in eigs}
    total_tuples = 0
    for d, basis in rref_subspaces_7():
        mult = (1 << d) * surj_counts[d]
        pivots = [v.bit_length() - 1 for v in basis]
        non_pivots = [i for i in range(7) if i not in pivots]
        b0 = basis[0] if d >= 1 else 0
        b1 = basis[1] if d >= 2 else 0
        b2 = basis[2] if d >= 3 else 0
        offs = [((al & 1) * b0) ^ (((al >> 1) & 1) * b1) ^ (((al >> 2) & 1) * b2) for al in range(8)]
        for mask_np in range(1 << len(non_pivots)):
            x0 = 0
            for idx_b, bp in enumerate(non_pivots):
                if (mask_np >> idx_b) & 1:
                    x0 |= (1 << bp)
            pts = [x0 ^ off for off in offs]
            sign = -1 if (sum(int(G0[p]) for p in pts) & 1) else 1
            J = 0
            C = 0
            for al, p in enumerate(pts):
                if G1[p]:
                    J |= (1 << al)
                if C_in[p]:
                    C |= (1 << al)
            for lam in eigs:
                spec_totals[lam] += mult * sign * int(EvC[lam][J, C])
            total_tuples += mult

    assert total_tuples == 128 ** 4
    deg_map = {256: 0, 128: 1, 64: 2, 32: 3, 16: 4}
    return {
        deg_map[lam]: Fraction(spec_totals[lam] * ((256 // lam) ** 2), 105 * (1 << 28))
        for lam in eigs
    }


def verify_h11_nonzero_shift_bound() -> Tuple[int, int]:
    """Deterministic 6-probe CPU certificate for the exact global maximum
    max_{a != 0} R_a on h_11 (n = 17), where R_a = sum_b (W_a(b)/2)^4.

    With cutoff tau = 3/25 (discarding shifts with 25 * |autocorr_c[a]| <= 3 * N),
    any discarded shift satisfies |W_a(b)| / N <= (1 + 3/25)/2 = 14/25 for all b, so
    Parseval bounds R_a <= (14/25)^2 * 2^64 = (196/625) * 2^64.
    Evaluating all 188 surviving candidates directly yields
    max_{a != 0} R_a = 5,848,515,595,875,647,488 > (196/625) * 2^64 and < 2^63,
    certifying both the exact global nonzero-shift maximum and zero signed-int64 overflow.
    """
    fh11, n = truth_h(11)
    assert n == 17
    N = 1 << n
    F = (1 - 2 * fh11.astype(np.int64))
    idx = np.arange(N, dtype=np.int64)
    unchecked = np.ones(N, dtype=bool)
    unchecked[0] = False
    for c in (1, 2, 128, 256, 512, 65536):
        W = fwht_inplace_rows((F * F[idx ^ c]).reshape(1, N))[0]
        ac = fwht_inplace_rows((W * W).reshape(1, N))[0] // N
        unchecked &= (25 * np.abs(ac) > 3 * N)
    survivors = np.nonzero(unchecked)[0].tolist()
    max_Ra = 0
    for a in survivors:
        Wa_half = fwht_inplace_rows((F * F[idx ^ a]).reshape(1, N))[0] >> 1
        Ra = sum(int(x) ** 4 for x in Wa_half)
        if Ra > max_Ra:
            max_Ra = Ra
    assert 625 * max_Ra > 196 * (1 << 64), "Cutoff 3/25 did not beat discarded upper bound"
    assert max_Ra < (1 << 63), f"Unexpected nonzero shift >= 2^63: {max_Ra}"
    return len(survivors), max_Ra


def run_matched_random_baseline(seed: int = 20261211, draws: int = 12) -> list[Tuple[int, Tuple[int, int], Tuple[int, int, int]]]:
    """Reproduce the matched-size random baseline protocol (Remark 6.2) at n = 7, 9, 11 qubits:
    12 uniform Boolean functions and 12 XORs of 60 distinct squarefree monomials of degrees 2..6.
    """
    rng = np.random.default_rng(seed)
    results = []
    for k_col in (6, 7, 8):
        fh, n = truth_h(k_col)
        Ph, _ = cpu_exact_pauli4(fh, n, compute_dim_K=False)
        assert v2(Ph) - n == 13 and certify_dim_K_exact(fh, n) == 0

        x = np.arange(1 << n, dtype=np.int64)
        bits = ((x[:, None] >> np.arange(n)) & 1).astype(np.int8)
        monos = [c for d in range(2, 7) for c in itertools.combinations(range(n), d)]

        vals_unif: list[int] = []
        vals_poly: list[int] = []
        for _ in range(draws):
            fu = rng.integers(0, 2, size=1 << n).astype(np.int8)
            assert certify_dim_K_exact(fu, n) == 0
            Pu, _ = cpu_exact_pauli4(fu, n, compute_dim_K=False)
            vals_unif.append(v2(Pu) - n)

            chosen = rng.choice(len(monos), size=min(60, len(monos)), replace=False)
            fp = np.zeros(1 << n, dtype=np.int8)
            for idx_m in chosen:
                fp ^= np.bitwise_and.reduce(bits[:, list(monos[idx_m])], axis=1)
            assert certify_dim_K_exact(fp, n) == 0
            Pp, _ = cpu_exact_pauli4(fp, n, compute_dim_K=False)
            vals_poly.append(v2(Pp) - n)

        med_poly = int(np.median(vals_poly))
        results.append((n, (min(vals_unif), max(vals_unif)), (min(vals_poly), max(vals_poly), med_poly)))
    return results


# ---------------------------------------------------------------------------
# Self-contained CUDA Driver + NVRTC wrapper (zero external repo imports)
# ---------------------------------------------------------------------------

CUDA_SRC = r"""
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned int uint32_t;
typedef int int32_t;

extern "C" {

__device__ __forceinline__ void add128(uint64_t &acc_hi, uint64_t &acc_lo, uint64_t add_hi, uint64_t add_lo) {
    uint64_t new_lo = acc_lo + add_lo;
    uint64_t carry = (new_lo < acc_lo) ? 1ULL : 0ULL;
    acc_lo = new_lo;
    acc_hi += add_hi + carry;
}

// Mode 0: all-operand bit_k(u * v), u,v < R = 2^k
// Mode 1: congruence-restricted bit_k(((u << m) | 1) * ((v << m) | 1)), u,v < R = 2^(k-m)
__device__ __forceinline__ uint32_t eval_2d_bit(int32_t mode, int32_t k, int32_t m_shift, uint64_t u, uint64_t v) {
    if (mode == 0) {
        return (uint32_t)(((u * v) >> k) & 1ULL);
    } else {
        uint64_t x = (u << m_shift) | 1ULL;
        uint64_t y = (v << m_shift) | 1ULL;
        return (uint32_t)(((x * y) >> k) & 1ULL);
    }
}

__global__ void exact_2d_pauli4_kernel(
    const int32_t* __restrict__ ap_arr,
    const int32_t* __restrict__ aq_arr,
    int32_t n_pairs,
    int32_t mode,
    int32_t k,
    int32_t m_shift,
    int32_t R,
    int32_t* __restrict__ scratch_all,
    uint64_t* __restrict__ out_hi,
    uint64_t* __restrict__ out_lo
) {
    int32_t bid = blockIdx.x;
    int32_t tid = threadIdx.x;
    int32_t* scratch = scratch_all + (int64_t)bid * (int64_t)R * (int64_t)R;

    __shared__ int32_t srow[512];
    __shared__ int32_t scol[512][17];
    __shared__ uint64_t red_hi[256];
    __shared__ uint64_t red_lo[256];

    uint64_t tot_hi = 0ULL;
    uint64_t tot_lo = 0ULL;
    int32_t tile_v = (R < 16) ? R : 16;

    for (int32_t pidx = bid; pidx < n_pairs; pidx += gridDim.x) {
        int32_t ap = ap_arr[pidx];
        int32_t aq = aq_arr[pidx];
        uint32_t w_sym = (ap == aq) ? 1U : 2U;

        uint64_t pair_hi = 0ULL;
        uint64_t pair_lo = 0ULL;

        for (int32_t u = 0; u < R; u++) {
            uint64_t u0 = (uint64_t)u;
            uint64_t u1 = (uint64_t)(u ^ ap);
            for (int32_t v = tid; v < R; v += 256) {
                uint32_t b0 = eval_2d_bit(mode, k, m_shift, u0, (uint64_t)v);
                uint32_t b1 = eval_2d_bit(mode, k, m_shift, u1, (uint64_t)(v ^ aq));
                srow[v] = (b0 ^ b1) ? -1 : 1;
            }
            __syncthreads();

            int32_t half = R >> 1;
            for (int32_t len = 1; len < R; len <<= 1) {
                int32_t step = len << 1;
                for (int32_t bf = tid; bf < half; bf += 256) {
                    int32_t grp = bf / len;
                    int32_t off = bf % len;
                    int32_t i0 = grp * step + off;
                    int32_t i1 = i0 + len;
                    int32_t x = srow[i0], y = srow[i1];
                    srow[i0] = x + y;
                    srow[i1] = x - y;
                }
                __syncthreads();
            }

            int32_t* dst = scratch + u * R;
            for (int32_t v = tid; v < R; v += 256) {
                dst[v] = srow[v];
            }
            __syncthreads();
        }

        for (int32_t v0 = 0; v0 < R; v0 += tile_v) {
            int32_t total_elems = R * tile_v;
            for (int32_t idx = tid; idx < total_elems; idx += 256) {
                int32_t u = idx / tile_v;
                int32_t dv = idx % tile_v;
                scol[u][dv] = scratch[u * R + v0 + dv];
            }
            __syncthreads();

            int32_t half = R >> 1;
            int32_t total_bf = half * tile_v;
            for (int32_t len = 1; len < R; len <<= 1) {
                int32_t step = len << 1;
                for (int32_t job = tid; job < total_bf; job += 256) {
                    int32_t bf = job / tile_v;
                    int32_t dv = job % tile_v;
                    int32_t grp = bf / len;
                    int32_t off = bf % len;
                    int32_t i0 = grp * step + off;
                    int32_t i1 = i0 + len;
                    int32_t x = scol[i0][dv], y = scol[i1][dv];
                    scol[i0][dv] = x + y;
                    scol[i1][dv] = x - y;
                }
                __syncthreads();
            }

            for (int32_t idx = tid; idx < total_elems; idx += 256) {
                int32_t u = idx / tile_v;
                int32_t dv = idx % tile_v;
                int64_t v = (int64_t)scol[u][dv];
                uint64_t v2 = (uint64_t)(v * v);
                uint64_t v4_lo = v2 * v2;
                uint64_t v4_hi = __umul64hi(v2, v2);
                add128(pair_hi, pair_lo, v4_hi, v4_lo);
            }
            __syncthreads();
        }

        add128(tot_hi, tot_lo, pair_hi, pair_lo);
        if (w_sym == 2U) {
            add128(tot_hi, tot_lo, pair_hi, pair_lo);
        }
    }

    red_hi[tid] = tot_hi;
    red_lo[tid] = tot_lo;
    __syncthreads();
    for (int32_t s = 128; s > 0; s >>= 1) {
        if (tid < s) {
            add128(red_hi[tid], red_lo[tid], red_hi[tid + s], red_lo[tid + s]);
        }
        __syncthreads();
    }
    if (tid == 0) {
        out_hi[bid] = red_hi[0];
        out_lo[bid] = red_lo[0];
    }
}

// Reduced (2r + 1)-qubit kernel:
//   is_maj == 0: f(S, u, v) = bit_k(((u << m_shift) | 1) * ((v << m_shift) | 1) + (S << (k - 1)))
//   is_maj == 1: transRedFn m in TransitionColumn.lean: Maj(S, u0*v0, c_m(u, v))
__device__ __forceinline__ uint32_t eval_red_bit(int32_t is_maj, int32_t k, int32_t m_shift, uint64_t S, uint64_t u, uint64_t v) {
    if (is_maj) {
        uint32_t cm = ((u + v) >= (1ULL << m_shift)) ? 1U : 0U;
        uint32_t uv0 = (uint32_t)((u & 1ULL) & (v & 1ULL));
        return ((uint32_t)S * (uv0 + cm) + uv0 * cm) & 1U;
    } else {
        uint64_t x = (u << m_shift) | 1ULL;
        uint64_t y = (v << m_shift) | 1ULL;
        return (uint32_t)((((x * y) + (S << (k - 1))) >> k) & 1ULL);
    }
}

__global__ void exact_h_pauli4_kernel(
    const int32_t* __restrict__ ap_arr,
    const int32_t* __restrict__ aq_arr,
    int32_t n_pairs,
    int32_t is_maj,
    int32_t k,
    int32_t m_shift,
    int32_t R,
    int32_t* __restrict__ scratch_all,
    uint64_t* __restrict__ out_hi,
    uint64_t* __restrict__ out_lo
) {
    int32_t bid = blockIdx.x;
    int32_t tid = threadIdx.x;
    int32_t* scratch = scratch_all + (int64_t)bid * (int64_t)R * (int64_t)R;

    __shared__ int32_t srow[512];
    __shared__ int32_t scol[512][17];
    __shared__ uint64_t red_hi[256];
    __shared__ uint64_t red_lo[256];

    uint64_t tot_hi = 0ULL;
    uint64_t tot_lo = 0ULL;
    int32_t tile_v = (R < 16) ? R : 16;

    for (int32_t pidx = bid; pidx < n_pairs; pidx += gridDim.x) {
        int32_t ap = ap_arr[pidx];
        int32_t aq = aq_arr[pidx];
        uint32_t w_sym = (ap == aq) ? 1U : 2U;

        uint64_t pair_hi = 0ULL;
        uint64_t pair_lo = 0ULL;

        for (int32_t aS = 0; aS < 2; aS++) {
            for (int32_t bS = 0; bS < 2; bS++) {
                for (int32_t u = 0; u < R; u++) {
                    uint64_t u0 = (uint64_t)u;
                    uint64_t u1 = (uint64_t)(u ^ ap);
                    for (int32_t v = tid; v < R; v += 256) {
                        uint64_t v0 = (uint64_t)v;
                        uint64_t v1 = (uint64_t)(v ^ aq);
                        uint32_t f00 = eval_red_bit(is_maj, k, m_shift, 0ULL, u0, v0);
                        uint32_t f10 = eval_red_bit(is_maj, k, m_shift, 1ULL, u0, v0);
                        uint32_t f01 = eval_red_bit(is_maj, k, m_shift, (uint64_t)aS, u1, v1);
                        uint32_t f11 = eval_red_bit(is_maj, k, m_shift, (uint64_t)(1 ^ aS), u1, v1);
                        int32_t g0 = (f00 ^ f01) ? -1 : 1;
                        int32_t g1 = (f10 ^ f11) ? -1 : 1;
                        srow[v] = (bS == 0) ? (g0 + g1) : (g0 - g1);
                    }
                    __syncthreads();

                    int32_t half = R >> 1;
                    for (int32_t len = 1; len < R; len <<= 1) {
                        int32_t step = len << 1;
                        for (int32_t bf = tid; bf < half; bf += 256) {
                            int32_t grp = bf / len;
                            int32_t off = bf % len;
                            int32_t i0 = grp * step + off;
                            int32_t i1 = i0 + len;
                            int32_t x = srow[i0], y = srow[i1];
                            srow[i0] = x + y;
                            srow[i1] = x - y;
                        }
                        __syncthreads();
                    }

                    int32_t* dst = scratch + u * R;
                    for (int32_t v = tid; v < R; v += 256) {
                        dst[v] = srow[v];
                    }
                    __syncthreads();
                }

                for (int32_t v0 = 0; v0 < R; v0 += tile_v) {
                    int32_t total_elems = R * tile_v;
                    for (int32_t idx = tid; idx < total_elems; idx += 256) {
                        int32_t u = idx / tile_v;
                        int32_t dv = idx % tile_v;
                        scol[u][dv] = scratch[u * R + v0 + dv];
                    }
                    __syncthreads();

                    int32_t half = R >> 1;
                    int32_t total_bf = half * tile_v;
                    for (int32_t len = 1; len < R; len <<= 1) {
                        int32_t step = len << 1;
                        for (int32_t job = tid; job < total_bf; job += 256) {
                            int32_t bf = job / tile_v;
                            int32_t dv = job % tile_v;
                            int32_t grp = bf / len;
                            int32_t off = bf % len;
                            int32_t i0 = grp * step + off;
                            int32_t i1 = i0 + len;
                            int32_t x = scol[i0][dv], y = scol[i1][dv];
                            scol[i0][dv] = x + y;
                            scol[i1][dv] = x - y;
                        }
                        __syncthreads();
                    }

                    for (int32_t idx = tid; idx < total_elems; idx += 256) {
                        int32_t u = idx / tile_v;
                        int32_t dv = idx % tile_v;
                        int64_t v = (int64_t)scol[u][dv];
                        uint64_t v2 = (uint64_t)(v * v);
                        uint64_t v4_lo = v2 * v2;
                        uint64_t v4_hi = __umul64hi(v2, v2);
                        add128(pair_hi, pair_lo, v4_hi, v4_lo);
                    }
                    __syncthreads();
                }
            }
        }

        add128(tot_hi, tot_lo, pair_hi, pair_lo);
        if (w_sym == 2U) {
            add128(tot_hi, tot_lo, pair_hi, pair_lo);
        }
    }

    red_hi[tid] = tot_hi;
    red_lo[tid] = tot_lo;
    __syncthreads();
    for (int32_t s = 128; s > 0; s >>= 1) {
        if (tid < s) {
            add128(red_hi[tid], red_lo[tid], red_hi[tid + s], red_lo[tid + s]);
        }
        __syncthreads();
    }
    if (tid == 0) {
        out_hi[bid] = red_hi[0];
        out_lo[bid] = red_lo[0];
    }
}

}
"""


def _find_cuda_libs() -> Tuple[Any, Any]:
    """Locate and load CUDA Driver (nvcuda / libcuda) and NVRTC shared libraries."""
    if os.name == "nt":
        cu_path = Path(r"C:\Windows\System32\nvcuda.dll")
        if not cu_path.exists():
            raise RuntimeError("nvcuda.dll not found")
        nvrtc_candidates: list[str] = []
        if os.environ.get("CUDA_PATH"):
            nvrtc_candidates.extend(glob.glob(os.path.join(os.environ["CUDA_PATH"], "bin", "nvrtc64_*.dll")))
        nvrtc_candidates.extend(
            sorted(
                glob.glob(r"C:\Program Files\NVIDIA GPU Computing Toolkit\CUDA\v*\bin\nvrtc64_*.dll"),
                reverse=True,
            )
        )
        nvrtc_candidates = [p for p in nvrtc_candidates if "alt" not in os.path.basename(p).lower()]
        if not nvrtc_candidates:
            raise RuntimeError("nvrtc64_*.dll not found in CUDA_PATH or standard NVIDIA CUDA Toolkit path")
        nvrtc_file = Path(nvrtc_candidates[0])
        os.add_dll_directory(str(nvrtc_file.parent))
        return ctypes.WinDLL(str(cu_path)), ctypes.WinDLL(str(nvrtc_file))
    else:
        cu = None
        for name in ("libcuda.so.1", "libcuda.so"):
            try:
                cu = ctypes.CDLL(name)
                break
            except OSError:
                continue
        if cu is None:
            raise RuntimeError("libcuda.so not found")
        nvrtc = None
        candidates = ["libnvrtc.so"]
        for base in (os.environ.get("CUDA_PATH", ""), "/usr/local/cuda"):
            if base:
                candidates.extend(sorted(glob.glob(os.path.join(base, "lib64", "libnvrtc.so*")), reverse=True))
        for name in candidates:
            try:
                nvrtc = ctypes.CDLL(name)
                break
            except OSError:
                continue
        if nvrtc is None:
            raise RuntimeError("libnvrtc.so not found")
        return cu, nvrtc


class StandaloneCudaDriver:
    """Minimal zero-dependency ctypes wrapper around CUDA Driver API + NVRTC."""

    def __init__(self, cu_source: str) -> None:
        self.cu, self.nvrtc = _find_cuda_libs()
        self._bind_signatures()
        self._check_cu(self.cu.cuInit(0), "cuInit")
        dev = ctypes.c_int(0)
        self._check_cu(self.cu.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
        self.dev = dev.value
        ctx = ctypes.c_void_p(0)
        self._check_cu(self.cu.cuCtxCreate_v2(ctypes.byref(ctx), 0, self.dev), "cuCtxCreate_v2")
        self.ctx = ctx

        name_buf = ctypes.create_string_buffer(128)
        self._check_cu(self.cu.cuDeviceGetName(name_buf, 128, self.dev), "cuDeviceGetName")
        mem = ctypes.c_size_t(0)
        self._check_cu(self.cu.cuDeviceTotalMem_v2(ctypes.byref(mem), self.dev), "cuDeviceTotalMem_v2")
        sms = ctypes.c_int(0)
        maj = ctypes.c_int(0)
        minr = ctypes.c_int(0)
        self._check_cu(self.cu.cuDeviceGetAttribute(ctypes.byref(sms), 16, self.dev), "SMs")
        self._check_cu(self.cu.cuDeviceGetAttribute(ctypes.byref(maj), 75, self.dev), "CC_MAJOR")
        self._check_cu(self.cu.cuDeviceGetAttribute(ctypes.byref(minr), 76, self.dev), "CC_MINOR")
        self.info = (
            f"{name_buf.value.decode('ascii', errors='replace')} | "
            f"SMs={sms.value} | sm_{maj.value}{minr.value} | VRAM={mem.value // (1024 * 1024)} MiB"
        )
        self.mod = self._compile(cu_source, f"compute_{maj.value}{minr.value}")

    @staticmethod
    def _check_cu(rc: int, msg: str) -> None:
        if rc != 0:
            raise RuntimeError(f"CUDA Driver error {rc} in {msg}")

    @staticmethod
    def _check_nvrtc(rc: int, msg: str) -> None:
        if rc != 0:
            raise RuntimeError(f"NVRTC error {rc} in {msg}")

    def _bind_signatures(self) -> None:
        cu, nvrtc = self.cu, self.nvrtc
        cu.cuInit.argtypes = [ctypes.c_uint]
        cu.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
        cu.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        cu.cuDeviceTotalMem_v2.argtypes = [ctypes.POINTER(ctypes.c_size_t), ctypes.c_int]
        cu.cuDeviceGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int]
        cu.cuCtxCreate_v2.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint, ctypes.c_int]
        cu.cuCtxSynchronize.argtypes = []
        cu.cuModuleLoadDataEx.argtypes = [
            ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_uint, ctypes.c_void_p, ctypes.c_void_p
        ]
        cu.cuModuleGetFunction.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]
        cu.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
        cu.cuMemFree_v2.argtypes = [ctypes.c_uint64]
        cu.cuMemcpyHtoD_v2.argtypes = [ctypes.c_uint64, ctypes.c_void_p, ctypes.c_size_t]
        cu.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_size_t]
        cu.cuMemsetD8_v2.argtypes = [ctypes.c_uint64, ctypes.c_ubyte, ctypes.c_size_t]
        cu.cuLaunchKernel.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p,
        ]
        nvrtc.nvrtcCreateProgram.argtypes = [
            ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p, ctypes.c_char_p,
            ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
        ]
        nvrtc.nvrtcCompileProgram.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
        nvrtc.nvrtcGetProgramLogSize.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t)]
        nvrtc.nvrtcGetProgramLog.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        nvrtc.nvrtcGetPTXSize.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t)]
        nvrtc.nvrtcGetPTX.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        nvrtc.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(ctypes.c_void_p)]

    def _compile(self, src: str, arch: str) -> ctypes.c_void_p:
        prog = ctypes.c_void_p(0)
        self._check_nvrtc(
            self.nvrtc.nvrtcCreateProgram(ctypes.byref(prog), src.encode("utf-8"), b"pauli4.cu", 0, None, None),
            "nvrtcCreateProgram",
        )
        # Fall back to compute_70 if toolkit NVRTC predates the GPU's native compute_XX
        for target in (arch, "compute_80", "compute_70"):
            opts = (ctypes.c_char_p * 1)(f"--gpu-architecture={target}".encode("ascii"))
            rc = self.nvrtc.nvrtcCompileProgram(prog, 1, opts)
            if rc == 0:
                break
        if rc != 0:
            sz = ctypes.c_size_t(0)
            self.nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(sz))
            log_buf = ctypes.create_string_buffer(max(1, sz.value))
            self.nvrtc.nvrtcGetProgramLog(prog, log_buf)
            self.nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))
            raise RuntimeError(f"NVRTC compile error:\n{log_buf.value.decode('utf-8', errors='replace')}")
        ptx_sz = ctypes.c_size_t(0)
        self._check_nvrtc(self.nvrtc.nvrtcGetPTXSize(prog, ctypes.byref(ptx_sz)), "nvrtcGetPTXSize")
        ptx_buf = ctypes.create_string_buffer(ptx_sz.value)
        self._check_nvrtc(self.nvrtc.nvrtcGetPTX(prog, ptx_buf), "nvrtcGetPTX")
        self.nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))
        mod = ctypes.c_void_p(0)
        self._check_cu(self.cu.cuModuleLoadDataEx(ctypes.byref(mod), ptx_buf, 0, None, None), "cuModuleLoadDataEx")
        return mod

    def alloc_from_numpy(self, arr: np.ndarray) -> int:
        c_arr = np.ascontiguousarray(arr)
        ptr = ctypes.c_uint64(0)
        nbytes = max(1, c_arr.nbytes)
        self._check_cu(self.cu.cuMemAlloc_v2(ctypes.byref(ptr), nbytes), "cuMemAlloc")
        if c_arr.nbytes > 0:
            self._check_cu(self.cu.cuMemcpyHtoD_v2(ptr.value, c_arr.ctypes.data, c_arr.nbytes), "cuMemcpyHtoD")
        return ptr.value

    def alloc_zeros(self, count: int, dtype: Any) -> Tuple[int, Tuple[int, ...], np.dtype]:
        dt = np.dtype(dtype)
        nbytes = max(1, int(count) * dt.itemsize)
        ptr = ctypes.c_uint64(0)
        self._check_cu(self.cu.cuMemAlloc_v2(ctypes.byref(ptr), nbytes), "cuMemAlloc")
        self._check_cu(self.cu.cuMemsetD8_v2(ptr.value, 0, nbytes), "cuMemsetD8")
        return ptr.value, (int(count),), dt

    def to_numpy(self, ptr: int, shape: Tuple[int, ...], dt: np.dtype) -> np.ndarray:
        out = np.empty(shape, dtype=dt)
        if out.nbytes > 0:
            self._check_cu(self.cu.cuMemcpyDtoH_v2(out.ctypes.data, ptr, out.nbytes), "cuMemcpyDtoH")
        return out

    def free(self, ptr: int) -> None:
        if ptr:
            self.cu.cuMemFree_v2(ptr)

    def launch(self, func_name: str, grid_x: int, block_x: int, args: Sequence[Tuple[str, Union[int, float]]]) -> None:
        fn = ctypes.c_void_p(0)
        self._check_cu(
            self.cu.cuModuleGetFunction(ctypes.byref(fn), self.mod, func_name.encode("ascii")),
            f"cuModuleGetFunction({func_name})",
        )
        c_vals: list[Any] = []
        for kind, val in args:
            if kind == "ptr":
                c_vals.append(ctypes.c_uint64(int(val)))
            elif kind == "i32":
                c_vals.append(ctypes.c_int32(int(val)))
            else:
                raise ValueError(f"Unknown arg kind: {kind}")
        ptrs = (ctypes.c_void_p * len(c_vals))(*[ctypes.cast(ctypes.byref(v), ctypes.c_void_p) for v in c_vals])
        self._check_cu(
            self.cu.cuLaunchKernel(fn, grid_x, 1, 1, block_x, 1, 1, 0, None, ptrs, None),
            "cuLaunchKernel",
        )
        self._check_cu(self.cu.cuCtxSynchronize(), "cuCtxSynchronize")


class GpuPauliEngine:
    def __init__(self) -> None:
        self.drv = StandaloneCudaDriver(CUDA_SRC)
        self.info = self.drv.info

    def _run_pairs(self, func_name: str, R: int, extra_i32: Sequence[int]) -> int:
        ap_list, aq_list = [], []
        for ap in range(R):
            for aq in range(ap, R):
                ap_list.append(ap)
                aq_list.append(aq)
        n_pairs = len(ap_list)
        n_blocks = min(n_pairs, 92 if R >= 256 else 184)

        p_ap = p_aq = p_scr = p_hi = p_lo = 0
        try:
            p_ap = self.drv.alloc_from_numpy(np.array(ap_list, dtype=np.int32))
            p_aq = self.drv.alloc_from_numpy(np.array(aq_list, dtype=np.int32))
            p_scr, _, _ = self.drv.alloc_zeros(n_blocks * R * R, np.int32)
            p_hi, sh, dt = self.drv.alloc_zeros(n_blocks, np.uint64)
            p_lo, _, _ = self.drv.alloc_zeros(n_blocks, np.uint64)

            k_args: list[Tuple[str, int]] = [
                ("ptr", p_ap),
                ("ptr", p_aq),
                ("i32", n_pairs),
                *[("i32", int(v)) for v in extra_i32],
                ("i32", R),
                ("ptr", p_scr),
                ("ptr", p_hi),
                ("ptr", p_lo),
            ]
            self.drv.launch(func_name, n_blocks, 256, k_args)
            his = self.drv.to_numpy(p_hi, sh, dt)
            los = self.drv.to_numpy(p_lo, sh, dt)
            return sum((int(h) << 64) + int(l) for h, l in zip(his, los))
        finally:
            for p in (p_ap, p_aq, p_scr, p_hi, p_lo):
                self.drv.free(p)

    def pauli4_2d(self, mode: int, k: int, m_shift: int, r: int) -> int:
        return self._run_pairs("exact_2d_pauli4_kernel", 1 << r, [mode, k, m_shift])

    def pauli4_h_like(self, k: int, m_shift: int, r: int, is_maj: int = 0) -> int:
        return self._run_pairs("exact_h_pauli4_kernel", 1 << r, [is_maj, k, m_shift])


# ---------------------------------------------------------------------------
# Main benchmark & table generator
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone exact Pauli-4 verification for addition & multiplication magic laws.")
    parser.add_argument("--mode", choices=["auto", "cpu", "gpu"], default="auto", help="Execution backend (default: auto)")
    parser.add_argument("--max-cpu-qubits", type=int, default=13, help="Max qubits evaluated on CPU in adjustable family loops (default: 13; Sections 1, 6, 7, 8 always run on CPU)")
    parser.add_argument("--out", type=str, default="", help="Optional output file path to write the exact table")
    args = parser.parse_args()
    max_cpu_q = args.max_cpu_qubits
    assert 4 <= max_cpu_q <= 24

    gpu: Optional[GpuPauliEngine] = None
    if args.mode in ("auto", "gpu"):
        try:
            gpu = GpuPauliEngine()
        except Exception as exc:
            if args.mode == "gpu":
                raise
            print(f"[INFO] CUDA GPU unavailable ({exc}); falling back cleanly to --mode cpu.", flush=True)

    active_mode = "gpu" if gpu is not None else "cpu"
    lines: list[str] = []

    def emit(s: str = "") -> None:
        print(s, flush=True)
        lines.append(s)

    emit("# Exact Pauli-4 / 2-Renyi Stabilizer Entropy Verification Table")
    emit(f"# Mode: {active_mode}" + (f" ({gpu.info})" if gpu else " (pure NumPy/Python CPU)"))
    emit("")

    # -----------------------------------------------------------------------
    # 1. Addition carry c_k and reduced g_k (Theorem 1 check)
    # -----------------------------------------------------------------------
    emit("=== 1. BINARY ADDITION CARRY c_k (2k qubits) & REDUCED g_k (2k-1 qubits) ===")
    emit(f"{'k':>2} {'n_c':>3} {'n_g':>3} {'2^e / D':>26} {'v2(N_c)':>7} {'v2(N_g)':>7} {'dimK_c':>6} {'dimK_g':>6} {'M2':>10} {'exact_P(g_k)':>30}")
    for k in range(1, 8):
        fc, nc = truth_add_carry(k)
        fg, ng = truth_add_g(k)
        Pc, dk_c_bf = cpu_exact_pauli4(fc, nc, compute_dim_K=(nc <= 12))
        Pg, dk_g_bf = cpu_exact_pauli4(fg, ng, compute_dim_K=(ng <= 12))
        dk_c = certify_dim_K_exact(fc, nc)
        dk_g = certify_dim_K_exact(fg, ng)
        if dk_c_bf is not None:
            assert dk_c == dk_c_bf
        if dk_g_bf is not None:
            assert dk_g == dk_g_bf
        assert Pc == 32 * Pg, f"c_k != 32 * g_k at k={k}"
        num_th = (1 << (4 * k - 3)) + 15 * (1 << (k - 1)) - 7
        assert 5 * Pc == num_th * (1 << (6 * k + 3)), f"Theorem 1 mismatch at k={k}"
        sc = summarize_pauli(nc, Pc)
        sg = summarize_pauli(ng, Pg)
        assert sc["e"] == sg["e"] and sc["D"] == sg["D"]
        frac_str = f"2^{sc['e']} / {sc['D']}"
        emit(
            f"{k:2d} {nc:3d} {ng:3d} {frac_str:>26} {sc['v2_N_odd']:7d} {sg['v2_N_odd']:7d} "
            f"{dk_c:6d} {dk_g:6d} {sc['M2']:10.6f} {Pg:30d}"
        )
    fc8, nc8 = truth_add_carry(8)
    fg8, ng8 = truth_add_g(8)
    dk_c8 = certify_dim_K_exact(fc8, nc8)
    dk_g8 = certify_dim_K_exact(fg8, ng8)
    Pg8, _ = cpu_exact_pauli4(fg8, ng8, compute_dim_K=False)
    Pc8 = 32 * Pg8
    assert 5 * Pc8 == ((1 << 29) + 15 * (1 << 7) - 7) * (1 << 51)
    sc8 = summarize_pauli(16, Pc8)
    sg8 = summarize_pauli(15, Pg8)
    frac8 = f"2^{sc8['e']} / {sc8['D']}"
    emit(
        f"{8:2d} {16:3d} {15:3d} {frac8:>26} {sc8['v2_N_odd']:7d} {sg8['v2_N_odd']:7d} "
        f"{dk_c8:6d} {dk_g8:6d} {sc8['M2']:10.6f} {Pg8:30d}"
    )
    emit("  [OK] Theorem 1 closed form verified bit-exactly for k = 1..8.")
    emit("")

    # -----------------------------------------------------------------------
    # 2. 3-qubit-reduced odd-multiplication core h_k (2k-5 qubits, k = 4..11)
    # -----------------------------------------------------------------------
    emit("=== 2. REDUCED ODD-MULTIPLICATION CORE h_k (2k-5 qubits, k = 4..11) ===")
    emit(f"{'k':>2} {'n_h':>3} {'2^e / D_k':>30} {'v2(N_h)':>7} {'dimK_h':>6} {'M2':>10} {'dM2':>9} {'backend':>9} {'exact_P(h_k)'}")
    prev_m2 = None
    max_h_k = min(11, (max_cpu_q + 5) // 2) if gpu is None else 11
    for k in range(4, max_h_k + 1):
        t0 = time.perf_counter()
        nh = 2 * k - 5
        fh, _ = truth_h(k)
        dim_k = certify_dim_K_exact(fh, nh)
        assert dim_k == 0, f"Expected dim K(h_{k}) == 0, got {dim_k}"
        if nh <= max_cpu_q:
            Ph_cpu, dim_k_bf = cpu_exact_pauli4(fh, nh, compute_dim_K=(nh <= 11))
            if dim_k_bf is not None:
                assert dim_k == dim_k_bf
            if k <= 7:
                fM, nM = truth_odd_mult(k)
                PM, _ = cpu_exact_pauli4(fM, nM, compute_dim_K=False)
                assert certify_dim_K_exact(fM, nM) == 3
                assert PM == 32768 * Ph_cpu, f"M_k != 32768 * h_k at k={k}"
            if gpu is not None:
                Ph_gpu = gpu.pauli4_h_like(k, 2, k - 3, is_maj=0)
                assert Ph_gpu == Ph_cpu, f"CPU!=GPU mismatch on h_{k}"
                backend = "CPU=GPU"
            else:
                backend = "CPU"
            Ph = Ph_cpu
        else:
            assert gpu is not None
            Ph = gpu.pauli4_h_like(k, 2, k - 3, is_maj=0)
            backend = "GPU"
        dt = time.perf_counter() - t0
        s = summarize_pauli(nh, Ph)
        if k >= 6:
            assert s["e"] == 8 * k - 33 and s["v2_N_odd"] == 12
        dm2 = "—" if prev_m2 is None else f"{s['M2'] - prev_m2:+.5f}"
        prev_m2 = s["M2"]
        frac = f"2^{s['e']} / {s['D']}"
        emit(
            f"{k:2d} {nh:3d} {frac:>30} {s['v2_N_odd']:7d} {dim_k:6d} "
            f"{s['M2']:10.6f} {dm2:>9} {backend:>9} {Ph}  ({dt:.2f}s)"
        )
    fh12, nh12 = truth_h(12)
    dk_h12 = certify_dim_K_exact(fh12, nh12)
    assert dk_h12 == 0
    emit(f"  [OK] h_k verified (v2(N_odd(h_k)) = 12 for k = 6..{max_h_k}; dim K(h_k) = 0 certified for k = 4..12 up to n = 19).")
    emit("")

    # -----------------------------------------------------------------------
    # 3. Transition columns T_m^{red} (2m+1 qubits, m = 1..8) — Theorem 2 check
    # -----------------------------------------------------------------------
    emit("=== 3. REDUCED TRANSITION COLUMN T_m^{red} = Maj(S, u0*v0, c_m) (2m+1 qubits, m = 1..8) ===")
    emit(f"{'m':>2} {'k':>2} {'n_r':>3} {'2^e / D_m':>28} {'v2(N_r)':>7} {'dimK_r':>6} {'M2':>10} {'backend':>9} {'exact_P(T_m^red)'}")
    max_tm = min(8, (max_cpu_q - 1) // 2) if gpu is None else 8
    for m in range(1, max_tm + 1):
        t0 = time.perf_counter()
        k = 2 * m + 1
        nr = 2 * m + 1
        ft, _ = truth_trans_red(m)
        dim_k = certify_dim_K_exact(ft, nr)
        if nr <= max_cpu_q:
            Pt_cpu, dim_k_bf = cpu_exact_pauli4(ft, nr, compute_dim_K=(nr <= 11))
            if dim_k_bf is not None:
                assert dim_k == dim_k_bf
            if m >= 2 and 2 * (k - m) <= 12:
                fc, nc = truth_2powm_core(m, k)
                Pc, _ = cpu_exact_pauli4(fc, nc, compute_dim_K=False)
                assert Pc == 32 * Pt_cpu
            if gpu is not None:
                Pt_gpu = gpu.pauli4_h_like(k, m, m, is_maj=1)
                assert Pt_gpu == Pt_cpu, f"CPU!=GPU mismatch on T_{m}"
                backend = "CPU=GPU"
            else:
                backend = "CPU"
            Pt = Pt_cpu
        else:
            assert gpu is not None
            Pt = gpu.pauli4_h_like(k, m, m, is_maj=1)
            backend = "GPU"
        dt = time.perf_counter() - t0
        lhs = 5 * Pt
        rhs = (11 * (1 << (4 * m)) + 210 * (1 << (2 * m)) + 660 * (1 << m) + 224) * (1 << (6 * m))
        assert lhs == rhs, f"Theorem 2 mismatch at m={m}: {lhs} vs {rhs}"
        s = summarize_pauli(nr, Pt)
        frac = f"2^{s['e']} / {s['D']}"
        emit(
            f"{m:2d} {k:2d} {nr:3d} {frac:>28} {s['v2_N_odd']:7d} {dim_k:6d} "
            f"{s['M2']:10.6f} {backend:>9} {Pt}  ({dt:.2f}s)"
        )
    emit(f"  [OK] Theorem 2 closed form verified bit-exactly on Maj(S, u0*v0, c_m) for m = 1..{max_tm}.")
    emit("")

    # -----------------------------------------------------------------------
    # 4. All-operand multiplication bit_k(x * y) (2k qubits, k = 2..9)
    # -----------------------------------------------------------------------
    emit("=== 4. ALL-OPERAND MULTIPLICATION bit_k(x * y) (2k qubits, k = 2..9) ===")
    emit(f"{'k':>2} {'n':>3} {'2^e / D_all':>30} {'v2(N_odd)':>9} {'dimK':>5} {'M2':>10} {'dM2':>9} {'backend':>9} {'exact_P(all_k)'}")
    prev_m2 = None
    max_all_k = min(9, max_cpu_q // 2) if gpu is None else 9
    for k in range(2, max_all_k + 1):
        t0 = time.perf_counter()
        n = 2 * k
        fa, _ = truth_all_mult(k)
        dim_k = certify_dim_K_exact(fa, n)
        assert dim_k == 0, f"Expected dim K(bit_{k}(xy)) == 0, got {dim_k}"
        if n <= max_cpu_q:
            Pa_cpu, dim_k_bf = cpu_exact_pauli4(fa, n, compute_dim_K=(n <= 12))
            if dim_k_bf is not None:
                assert dim_k == dim_k_bf
            if gpu is not None:
                Pa_gpu = gpu.pauli4_2d(0, k, 0, k)
                assert Pa_gpu == Pa_cpu, f"CPU!=GPU mismatch on all-operand k={k}"
                backend = "CPU=GPU"
            else:
                backend = "CPU"
            Pa = Pa_cpu
        else:
            assert gpu is not None
            Pa = gpu.pauli4_2d(0, k, 0, k)
            backend = "GPU"
        dt = time.perf_counter() - t0
        s = summarize_pauli(n, Pa)
        dm2 = "—" if prev_m2 is None else f"{s['M2'] - prev_m2:+.5f}"
        prev_m2 = s["M2"]
        frac = f"2^{s['e']} / {s['D']}"
        emit(
            f"{k:2d} {n:3d} {frac:>30} {s['v2_N_odd']:9d} {dim_k:5d} "
            f"{s['M2']:10.6f} {dm2:>9} {backend:>9} {Pa}  ({dt:.2f}s)"
        )
    emit("")

    # -----------------------------------------------------------------------
    # 5. Congruence-restricted cores bit_k((2^m u + 1)(2^m v + 1)), m = 3, 4, 5 (+ m = 6, j = 4)
    # -----------------------------------------------------------------------
    emit("=== 5. CONGRUENCE-RESTRICTED CORES bit_k((2^m u + 1)(2^m v + 1)) (m = 3, 4, 5 + m = 6, j = 4) ===")
    families = [
        (3, range(5, 13 if gpu is not None else min(13, 3 + max_cpu_q // 2 + 1))),
        (4, range(6, 14 if gpu is not None else min(14, 4 + max_cpu_q // 2 + 1))),
        (5, range(7, 15 if gpu is not None else min(15, 5 + max_cpu_q // 2 + 1))),
    ]
    for m, ks in families:
        emit(f"-- Family m = {m} (operands == 1 mod {1 << m}, core on n = 2(k - {m}) qubits; single-carry holds through k = {3 * m}) --")
        emit(f"{'k':>2} {'j':>2} {'n':>3} {'2^e / D':>30} {'v2(N_core)':>10} {'v2(N_red)':>9} {'dimK':>5} {'M2':>10} {'backend':>11} {'exact_P(core)'}")
        for k in ks:
            t0 = time.perf_counter()
            r = k - m
            n = 2 * r
            j_off = k - 2 * m
            fc, _ = truth_2powm_core(m, k)
            dk_core = certify_dim_K_exact(fc, n)
            assert dk_core == 1, f"Expected dim K == 1 at m={m}, k={k}, got {dk_core}"
            if n <= max_cpu_q:
                Pc_cpu, _ = cpu_exact_pauli4(fc, n, compute_dim_K=False)
                if gpu is not None:
                    Pc_gpu = gpu.pauli4_2d(1, k, m, r)
                    assert Pc_gpu == Pc_cpu, f"CPU!=GPU mismatch m={m} k={k}"
                    backend = "CPU=GPU"
                else:
                    backend = "CPU"
                Pc = Pc_cpu
            else:
                assert gpu is not None
                Pc = gpu.pauli4_2d(1, k, m, r)
                if n == 18:
                    # Cross-check n = 18 core against 1-qubit-reduced n = 17 kernel
                    Pred17 = gpu.pauli4_h_like(k, m, r - 1, is_maj=0)
                    assert Pc == 32 * Pred17, f"n=18 vs 32*n=17 mismatch at m={m}, k={k}"
                    backend = "GPU(18=17)"
                else:
                    backend = "GPU"
            dt = time.perf_counter() - t0
            s = summarize_pauli(n, Pc)
            frac = f"2^{s['e']} / {s['D']}"
            emit(
                f"{k:2d} {j_off:2d} {n:3d} {frac:>30} {s['v2_N_odd']:10d} {s['v2_N_odd'] - 4:9d} {dk_core:5d} "
                f"{s['M2']:10.6f} {backend:>11} {Pc}  ({dt:.2f}s)"
            )
        emit("")

    if gpu is not None:
        emit("-- Single-carry j = 4 confirmation at m = 6, k = 16 (reduced core on n_red = 19 qubits) --")
        t0 = time.perf_counter()
        P19 = gpu.pauli4_h_like(16, 6, 9, is_maj=0)
        dt = time.perf_counter() - t0
        s19 = summarize_pauli(19, P19)
        assert s19["v2_N_odd"] == 26, f"Expected 4m+2=26 at m=6, k=16, got {s19['v2_N_odd']}"
        frac19 = f"2^{s19['e']} / {s19['D']}"
        emit(
            f"m=6 k=16 j=4 n_red=19: {frac19} | v2(N_core)={s19['v2_N_odd'] + 4}  v2(N_red)={s19['v2_N_odd']} (= 4m+2)  "
            f"M2={s19['M2']:.6f}  exact_P(red)={P19}  ({dt:.2f}s)"
        )
        emit("  [OK] Confirms that among tested m = 4, 5, 6, the +2 jump at m=5, k=14 (v2(N_red)=24) returns to 4m+2=26 at m=6.")
        emit("")

    # -----------------------------------------------------------------------
    # 6. Exact RM(1,3) spectral closed form for offset j = 2 (k = 2m + 2, m >= 2)
    # -----------------------------------------------------------------------
    emit("=== 6. EXACT RM(1,3) SPECTRAL CLOSED FORM FOR OFFSET j = 2 (k = 2m + 2, m >= 2) ===")
    t0_j2 = time.perf_counter()
    j2_coeffs = derive_j2_spectral_closed_form()
    dt_j2 = time.perf_counter() - t0_j2
    assert j2_coeffs == {
        0: Fraction(5939, 163840),
        1: Fraction(87, 4096),
        2: Fraction(2457, 4096),
        3: Fraction(2271, 2048),
        4: Fraction(419, 2560),
    }, f"Unexpected j=2 coefficients: {j2_coeffs}"
    emit(
        f"  2^{{-M_2(F_m)}} = {j2_coeffs[0]} + {j2_coeffs[1]}*2^{{-m}} + {j2_coeffs[2]}*4^{{-m}} "
        f"+ {j2_coeffs[3]}*8^{{-m}} + {j2_coeffs[4]}*16^{{-m}}  ({dt_j2:.2f}s analytic)"
    )
    eff_j2_cpu_q = max(15, max_cpu_q)
    max_j2_m = 6
    for m_val in range(2, max_j2_m + 1):
        k_val = 2 * m_val + 2
        n_red = 2 * m_val + 3
        z_val = Fraction(1, 1 << m_val)
        inv_m2 = 1 / sum(j2_coeffs[i] * (z_val ** i) for i in range(5))
        P_pred = Fraction(1 << (5 * n_red), 1) / inv_m2
        assert P_pred.denominator == 1, f"Non-integer predicted Pauli sum: {P_pred}"
        P_pred_int = P_pred.numerator
        if n_red <= eff_j2_cpu_q:
            fred, _ = truth_2powm_red(m_val, k_val)
            P_cpu, _ = cpu_exact_pauli4(fred, n_red, compute_dim_K=False)
            assert P_cpu == P_pred_int, f"j=2 CPU!=formula at m={m_val}"
            if gpu is not None:
                P_gpu = gpu.pauli4_h_like(k_val, m_val, m_val + 1, is_maj=0)
                assert P_gpu == P_cpu, f"j=2 CPU!=GPU at m={m_val}"
                b_tag = "CPU=GPU=RM(1,3)"
            else:
                b_tag = "CPU=RM(1,3)"
        else:
            assert gpu is not None
            P_gpu = gpu.pauli4_h_like(k_val, m_val, m_val + 1, is_maj=0)
            assert P_gpu == P_pred_int, f"j=2 GPU!=formula at m={m_val}"
            b_tag = "GPU=RM(1,3)"
        sj2 = summarize_pauli(n_red, P_pred_int)
        emit(
            f"  m={m_val} k={k_val:2d} n_red={n_red:2d}: 2^{sj2['e']} / {sj2['D']} | "
            f"v2(N_red)={sj2['v2_N_odd']} | M2={sj2['M2']:.6f} | {b_tag} | exact_P(red)={P_pred_int}"
        )
    emit(
        f"  [OK] Offset j = 2 5-term closed form derived and verified bit-exactly "
        f"through m = {max_j2_m} (k = {2 * max_j2_m + 2}, n_red = {2 * max_j2_m + 3})."
    )
    emit("")

    # -----------------------------------------------------------------------
    # 7. Exact global maximum & overflow-exclusion certificate on h_11 (n = 17)
    # -----------------------------------------------------------------------
    emit("=== 7. CPU GLOBAL-MAXIMUM & OVERFLOW-EXCLUSION CERTIFICATE FOR h_11 (n = 17) ===")
    t0_ov = time.perf_counter()
    n_surv, max_ra = verify_h11_nonzero_shift_bound()
    dt_ov = time.perf_counter() - t0_ov
    emit(
        f"  6 probes (cutoff tau=3/25) leave {n_surv} nonzero shifts; certified global "
        f"max_{{a!=0}} sum_b (W_a(b)/2)^4 = {max_ra} > (196/625)*2^64 and < 2^63 ({dt_ov:.2f}s)."
    )
    emit("")

    # -----------------------------------------------------------------------
    # 8. Matched-size random Boolean & 60-monomial polynomial baseline (Remark 6.2)
    # -----------------------------------------------------------------------
    emit("=== 8. MATCHED-SIZE RANDOM BASELINE (seed=20261211, 12 draws/cell, dim K = 0) ===")
    t0_bl = time.perf_counter()
    bl_rows = run_matched_random_baseline(seed=20261211, draws=12)
    dt_bl = time.perf_counter() - t0_bl
    assert bl_rows == [(7, (7, 13), (11, 14, 11)), (9, (7, 15), (12, 19, 13)), (11, (7, 14), (14, 16, 14))], f"Unexpected baseline: {bl_rows}"
    for n_bl, (u_lo, u_hi), (p_lo, p_hi, p_med) in bl_rows:
        emit(
            f"  n={n_bl:2d}: uniform v2(P)-n in [{u_lo:2d}, {u_hi:2d}] | "
            f"60-monomial deg 2..6 in [{p_lo:2d}, {p_hi:2d}] (median {p_med:2d}) | core h_{(n_bl+5)//2} = 13"
        )
    emit(f"  [OK] Matched-size random baseline reproduced (72/72 samples dim K = 0, {dt_bl:.2f}s).")
    emit("")

    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"Wrote exact verification table to {out_path}", flush=True)


if __name__ == "__main__":
    main()
