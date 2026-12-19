/-
  MultiplicationMagic/Column4Ignition.lean
  COMPLETE ZERO-SORRY END-TO-END FORMAL PROOF IN PURE LEAN 4 OF:

    [1] oddMultBit_localization    : ∀ k ≥ 1, ∀ odd p q,
                                     bit k (p * q) = (bit k ((p % 2^k) * (q % 2^k)) + bit k p + bit k q) % 2
    [2] oddMultBit_0 .. _4         : Exact closed-form algebraic formulas for ALL odd p, q : Nat!
    [3] pauli4Sum_add_quadratic    : Universal Clifford (quadratic-phase) invariance of Pauli-4 magic!
    [4] pauli4Sum_linear_bij       : Universal GL(m, F_2) linear-bijection invariance of Pauli-4 magic!
    [5] pauli4Sum_multColFn_scale  : Universal bit-width invariance of 2^{M_2(M_k)} for ALL b ≥ k → ∞!
    [6] zero_magic_col1/2/3_all_b  : Columns 1, 2, 3 have ZERO quantum magic (2^{M_2} = 1) for ALL b ≥ k → ∞!
    [7] column4_single_ccz_all_b   : Column 4 ignites at EXACTLY 2^{M_2(M_4)} = 32 / 11 for ALL b ≥ 4 → ∞!
    [8] column4_two_leaf_clifford  : Exact 2-leaf Clifford stabilizer decomposition of M_4 (ALL odd p, q)!
    [9] column5_three_leaf_clifford: Exact 3-leaf Clifford stabilizer decomposition of M_5 (ALL odd p, q)!

  Zero Mathlib dependencies, zero `sorry`, zero `native_decide`!
-/
import MultiplicationMagic.Basic
import MultiplicationMagic.LemmaStar

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: UNIVERSAL BIT LOCALIZATION & EXACT FORMULAS FOR COLUMNS 0..4
-- ============================================================================

/-- Bit `k` of `p * q` for arbitrary odd integers `p, q : Nat`.
    Note `multBit k u v = oddMultBit k (2 * u + 1) (2 * v + 1)`. -/
@[inline] def oddMultBit (k p q : Nat) : Nat := bit k (p * q)

/-- Universal Bit Localization Theorem (ALL `k ≥ 1`, ALL odd `p, q : Nat`):
    Bit `k` of `p * q` equals bit `k` of `(p % 2^k) * (q % 2^k)` XOR `bit k p` XOR `bit k q`.
    In particular, bit `k` has ZERO dependence on any bits above position `k`,
    and bits `p_k, q_k` enter strictly linearly! -/
theorem oddMultBit_localization (k p q : Nat) (hk : k ≥ 1)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    oddMultBit k p q = (oddMultBit k (p % 2 ^ k) (q % 2 ^ k) + bit k p + bit k q) % 2 := by
  unfold oddMultBit
  let P := 2 ^ k
  let p0 := p % P
  let q0 := q % P
  let pk := bit k p
  let qk := bit k q
  have hPpos : 0 < P := Nat.two_pow_pos k
  have hP_even : P = 2 * 2 ^ (k - 1) := by
    show 2 ^ k = 2 * 2 ^ (k - 1)
    have h1 : k = (k - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.pow_succ, Nat.mul_comm]
  let Ph := 2 ^ (k - 1)
  have hP2 : P = 2 * Ph := hP_even
  have hp_div : p = 2 * P * ((p / P) / 2) + P * pk + p0 := by
    have h1 := Nat.div_add_mod p P
    have h2 := Nat.div_add_mod (p / P) 2
    have hpk : pk = (p / P) % 2 := bit_eq_div_mod k p
    rw [← hpk] at h2
    calc p = P * (p / P) + p0 := h1.symm
      _ = P * (2 * ((p / P) / 2) + pk) + p0 := by rw [h2]
      _ = 2 * P * ((p / P) / 2) + P * pk + p0 := by grind
  have hq_div : q = 2 * P * ((q / P) / 2) + P * qk + q0 := by
    have h1 := Nat.div_add_mod q P
    have h2 := Nat.div_add_mod (q / P) 2
    have hqk : qk = (q / P) % 2 := bit_eq_div_mod k q
    rw [← hqk] at h2
    calc q = P * (q / P) + q0 := h1.symm
      _ = P * (2 * ((q / P) / 2) + qk) + q0 := by rw [h2]
      _ = 2 * P * ((q / P) / 2) + P * qk + q0 := by grind
  have hp0_odd : p0 % 2 = 1 := by
    have h1 := Nat.div_add_mod p P
    have h2 : (P * (p / P) + p0) % 2 = 1 := by rw [h1]; exact hp
    have h3 : P * (p / P) = 2 * (Ph * (p / P)) := by rw [hP2]; grind
    rw [h3] at h2; omega
  have hq0_odd : q0 % 2 = 1 := by
    have h1 := Nat.div_add_mod q P
    have h2 : (P * (q / P) + q0) % 2 = 1 := by rw [h1]; exact hq
    have h3 : P * (q / P) = 2 * (Ph * (q / P)) := by rw [hP2]; grind
    rw [h3] at h2; omega
  have hp0_eq : p0 = 2 * (p0 / 2) + 1 := by omega
  have hq0_eq : q0 = 2 * (q0 / 2) + 1 := by omega
  let Ap := (p / P) / 2
  let Aq := (q / P) / 2
  let K := Ap * (2 * P * Aq + P * qk + q0) + Aq * (P * pk + p0) +
           Ph * pk * qk + pk * (q0 / 2) + qk * (p0 / 2)
  have hprod : p * q = 2 * P * K + (p0 * q0 + P * (pk + qk)) := by
    have hPP : P * P = 2 * P * Ph := by rw [hP2]; grind
    have hPQ : pk * q0 + qk * p0 = 2 * (pk * (q0 / 2) + qk * (p0 / 2)) + (pk + qk) := by
      conv => lhs; arg 1; arg 2; rw [hq0_eq]
      conv => lhs; arg 2; arg 2; rw [hp0_eq]
      grind
    calc p * q
        = (2 * P * Ap + P * pk + p0) * (2 * P * Aq + P * qk + q0) := by
            conv => lhs; arg 1; rw [hp_div]
            conv => lhs; arg 2; rw [hq_div]
      _ = 2 * P * (Ap * (2 * P * Aq + P * qk + q0) + Aq * (P * pk + p0))
          + (P * P) * (pk * qk) + P * (pk * q0 + qk * p0) + p0 * q0 := by grind
      _ = 2 * P * (Ap * (2 * P * Aq + P * qk + q0) + Aq * (P * pk + p0) + Ph * pk * qk)
          + P * (2 * (pk * (q0 / 2) + qk * (p0 / 2)) + (pk + qk)) + p0 * q0 := by
            rw [hPP, hPQ]; grind
      _ = 2 * P * K + (p0 * q0 + P * (pk + qk)) := by grind
  rw [bit_eq_div_mod, bit_eq_div_mod, hprod]
  have hdiv : (2 * P * K + (p0 * q0 + P * (pk + qk))) / P =
      2 * K + (p0 * q0) / P + (pk + qk) := by
    have hre : 2 * P * K + (p0 * q0 + P * (pk + qk)) =
        P * (2 * K + (pk + qk)) + p0 * q0 := by grind
    rw [hre, Nat.mul_add_div hPpos]
    omega
  rw [hdiv]
  change (2 * K + (p0 * q0) / P + (pk + qk)) % 2 = (((p0 * q0) / P) % 2 + pk + qk) % 2
  omega

/-- Helper: `bit j (n % 2 ^ k) = bit j n` for `j < k`. -/
theorem bit_mod_pow_lt {j k n : Nat} (hj : j < k) : bit j (n % 2 ^ k) = bit j n := by
  simp only [bit_eq_div_mod]
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (k - j) := Nat.two_pow_pos _
  have hdiv := Nat.div_add_mod n (2 ^ j)
  have hq := Nat.div_add_mod (n / 2 ^ j) (2 ^ (k - j))
  have hlt : n % 2 ^ j < 2 ^ j := Nat.mod_lt n (Nat.two_pow_pos j)
  have hlt2 : (n / 2 ^ j) % 2 ^ (k - j) < 2 ^ (k - j) := Nat.mod_lt _ hpos
  have hlt3 : 2 ^ j * ((n / 2 ^ j) % 2 ^ (k - j)) + n % 2 ^ j < 2 ^ j * 2 ^ (k - j) := by
    have h1 : (n / 2 ^ j) % 2 ^ (k - j) + 1 ≤ 2 ^ (k - j) := hlt2
    have hm := Nat.mul_le_mul_left (2 ^ j) h1
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have hmod_eq : n % (2 ^ j * 2 ^ (k - j)) = 2 ^ j * ((n / 2 ^ j) % 2 ^ (k - j)) + n % 2 ^ j := by
    have hn : n = (2 ^ j * 2 ^ (k - j)) * ((n / 2 ^ j) / 2 ^ (k - j)) +
        (2 ^ j * ((n / 2 ^ j) % 2 ^ (k - j)) + n % 2 ^ j) := by
      calc n = 2 ^ j * (n / 2 ^ j) + n % 2 ^ j := hdiv.symm
        _ = 2 ^ j * (2 ^ (k - j) * ((n / 2 ^ j) / 2 ^ (k - j)) + (n / 2 ^ j) % 2 ^ (k - j)) + n % 2 ^ j := by rw [hq]
        _ = (2 ^ j * 2 ^ (k - j)) * ((n / 2 ^ j) / 2 ^ (k - j)) +
            (2 ^ j * ((n / 2 ^ j) % 2 ^ (k - j)) + n % 2 ^ j) := by grind
    conv => lhs; rw [hn]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
  rw [hpow, hmod_eq, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have h2dvd : 2 ∣ 2 ^ (k - j) := by
    refine ⟨2 ^ (k - j - 1), ?_⟩
    have : k - j = (k - j - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  rcases h2dvd with ⟨c, hc⟩
  rw [hc, Nat.mod_mul_right_mod]

theorem oddMultBit_0 (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    oddMultBit 0 p q = 1 := by
  unfold oddMultBit; rw [bit_eq_div_mod, Nat.pow_zero, Nat.div_one, Nat.mul_mod, hp, hq]

theorem oddMultBit_1 (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    oddMultBit 1 p q = (bit 1 p + bit 1 q) % 2 := by
  rw [oddMultBit_localization 1 p q (by omega) hp hq]
  have hp1 : p % 2 ^ 1 = 1 := by simpa using hp
  have hq1 : q % 2 ^ 1 = 1 := by simpa using hq
  rw [hp1, hq1]
  have h0 : oddMultBit 1 1 1 = 0 := rfl
  rw [h0, Nat.zero_add]

def check_col2_core : Bool :=
  allRange 2 (fun u => allRange 2 (fun v => oddMultBit 2 (2 * u + 1) (2 * v + 1) == 0))
theorem check_col2_core_true : check_col2_core = true := rfl

theorem oddMultBit_2 (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    oddMultBit 2 p q = (bit 2 p + bit 2 q) % 2 := by
  rw [oddMultBit_localization 2 p q (by omega) hp hq]
  have hp2 : p % 4 = 2 * ((p % 4) / 2) + 1 := by omega
  have hq2 : q % 4 = 2 * ((q % 4) / 2) + 1 := by omega
  have hcore : oddMultBit 2 (2 * ((p % 4) / 2) + 1) (2 * ((q % 4) / 2) + 1) = 0 := by
    have h1 := allRange_sound check_col2_core_true ((p % 4) / 2) (by omega)
    have h2 := allRange_sound h1 ((q % 4) / 2) (by omega)
    simpa using h2
  change (oddMultBit 2 (p % 4) (q % 4) + bit 2 p + bit 2 q) % 2 = _
  rw [hp2, hq2, hcore, Nat.zero_add]

def check_col3_core : Bool :=
  allRange 4 (fun u => allRange 4 (fun v =>
    let p := 2 * u + 1; let q := 2 * v + 1
    oddMultBit 3 p q == (((bit 1 p + bit 2 p) % 2) * ((bit 1 q + bit 2 q) % 2)) % 2))
theorem check_col3_core_true : check_col3_core = true := rfl

theorem oddMultBit_3 (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    oddMultBit 3 p q = (bit 3 p + bit 3 q + ((bit 1 p + bit 2 p) % 2) * ((bit 1 q + bit 2 q) % 2)) % 2 := by
  rw [oddMultBit_localization 3 p q (by omega) hp hq]
  have hp3 : p % 8 = 2 * ((p % 8) / 2) + 1 := by omega
  have hq3 : q % 8 = 2 * ((q % 8) / 2) + 1 := by omega
  have hcore : oddMultBit 3 (p % 8) (q % 8) =
      (((bit 1 (p % 8) + bit 2 (p % 8)) % 2) * ((bit 1 (q % 8) + bit 2 (q % 8)) % 2)) % 2 := by
    have h1 := allRange_sound check_col3_core_true ((p % 8) / 2) (by omega)
    have h2 := allRange_sound h1 ((q % 8) / 2) (by omega)
    have h3 : oddMultBit 3 (2 * ((p % 8) / 2) + 1) (2 * ((q % 8) / 2) + 1) =
        (((bit 1 (2 * ((p % 8) / 2) + 1) + bit 2 (2 * ((p % 8) / 2) + 1)) % 2) *
         ((bit 1 (2 * ((q % 8) / 2) + 1) + bit 2 (2 * ((q % 8) / 2) + 1)) % 2)) % 2 := by simpa using h2
    rw [← hp3, ← hq3] at h3; exact h3
  change (oddMultBit 3 (p % 8) (q % 8) + bit 3 p + bit 3 q) % 2 = _
  rw [hcore, bit_mod_pow_lt (k := 3) (by omega), bit_mod_pow_lt (k := 3) (by omega),
      bit_mod_pow_lt (k := 3) (by omega), bit_mod_pow_lt (k := 3) (by omega)]
  omega

/-- Exact 64-state core identity for Column 4 (`k = 4`), pure kernel `rfl`! -/
def check_col4_core : Bool :=
  allRange 8 (fun u => allRange 8 (fun v =>
    let p := 2 * u + 1; let q := 2 * v + 1
    let p1 := bit 1 p; let p2 := bit 2 p; let p3 := bit 3 p
    let q1 := bit 1 q; let q2 := bit 2 q; let q3 := bit 3 q
    oddMultBit 4 p q ==
      (((p1 + p2) % 2) * ((q1 + q2) % 2) * ((p1 + p3 + q1 + q3) % 2)
       + p2 * q1 + p3 * q1 + p1 * q2 + p2 * q2 + p1 * q3 + p3 * q3) % 2))

theorem check_col4_core_true : check_col4_core = true := rfl

/-- **THEOREM (UNIVERSAL COLUMN-4 EXACT CUBIC FACTORIZATION, ALL ODD `p, q : Nat`)**:
    For ANY two odd integers `p, q` of ANY bit-width (`b = 5, 64, 2048, ... → ∞`):
    `M_4(p, q) = p4 ^ q4 ^ (p1^p2)(q1^q2)(p1^p3^q1^q3) ^ (p2*q1 ^ p3*q1 ^ p1*q2 ^ p2*q2 ^ p1*q3 ^ p3*q3)`! -/
theorem oddMultBit_4_exact (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    let p1 := bit 1 p; let p2 := bit 2 p; let p3 := bit 3 p; let p4 := bit 4 p
    let q1 := bit 1 q; let q2 := bit 2 q; let q3 := bit 3 q; let q4 := bit 4 q
    oddMultBit 4 p q =
      (p4 + q4
       + ((p1 + p2) % 2) * ((q1 + q2) % 2) * ((p1 + p3 + q1 + q3) % 2)
       + p2 * q1 + p3 * q1 + p1 * q2 + p2 * q2 + p1 * q3 + p3 * q3) % 2 := by
  dsimp only
  rw [oddMultBit_localization 4 p q (by omega) hp hq]
  have hp4 : p % 16 = 2 * ((p % 16) / 2) + 1 := by omega
  have hq4 : q % 16 = 2 * ((q % 16) / 2) + 1 := by omega
  have hcore : oddMultBit 4 (p % 16) (q % 16) =
      (((bit 1 (p % 16) + bit 2 (p % 16)) % 2) * ((bit 1 (q % 16) + bit 2 (q % 16)) % 2) *
       ((bit 1 (p % 16) + bit 3 (p % 16) + bit 1 (q % 16) + bit 3 (q % 16)) % 2)
       + bit 2 (p % 16) * bit 1 (q % 16) + bit 3 (p % 16) * bit 1 (q % 16)
       + bit 1 (p % 16) * bit 2 (q % 16) + bit 2 (p % 16) * bit 2 (q % 16)
       + bit 1 (p % 16) * bit 3 (q % 16) + bit 3 (p % 16) * bit 3 (q % 16)) % 2 := by
    have h1 := allRange_sound check_col4_core_true ((p % 16) / 2) (by omega)
    have h2 := allRange_sound h1 ((q % 16) / 2) (by omega)
    have h3 : oddMultBit 4 (2 * ((p % 16) / 2) + 1) (2 * ((q % 16) / 2) + 1) =
        (((bit 1 (2 * ((p % 16) / 2) + 1) + bit 2 (2 * ((p % 16) / 2) + 1)) % 2) *
         ((bit 1 (2 * ((q % 16) / 2) + 1) + bit 2 (2 * ((q % 16) / 2) + 1)) % 2) *
         ((bit 1 (2 * ((p % 16) / 2) + 1) + bit 3 (2 * ((p % 16) / 2) + 1) +
           bit 1 (2 * ((q % 16) / 2) + 1) + bit 3 (2 * ((q % 16) / 2) + 1)) % 2)
         + bit 2 (2 * ((p % 16) / 2) + 1) * bit 1 (2 * ((q % 16) / 2) + 1)
         + bit 3 (2 * ((p % 16) / 2) + 1) * bit 1 (2 * ((q % 16) / 2) + 1)
         + bit 1 (2 * ((p % 16) / 2) + 1) * bit 2 (2 * ((q % 16) / 2) + 1)
         + bit 2 (2 * ((p % 16) / 2) + 1) * bit 2 (2 * ((q % 16) / 2) + 1)
         + bit 1 (2 * ((p % 16) / 2) + 1) * bit 3 (2 * ((q % 16) / 2) + 1)
         + bit 3 (2 * ((p % 16) / 2) + 1) * bit 3 (2 * ((q % 16) / 2) + 1)) % 2 := by simpa using h2
    rw [← hp4, ← hq4] at h3; exact h3
  change (oddMultBit 4 (p % 16) (q % 16) + bit 4 p + bit 4 q) % 2 = _
  rw [hcore]
  rw [bit_mod_pow_lt (j := 1) (k := 4) (by omega), bit_mod_pow_lt (j := 2) (k := 4) (by omega),
      bit_mod_pow_lt (j := 3) (k := 4) (by omega), bit_mod_pow_lt (j := 1) (k := 4) (by omega),
      bit_mod_pow_lt (j := 2) (k := 4) (by omega), bit_mod_pow_lt (j := 3) (k := 4) (by omega)]
  omega

/-- **COROLLARY (UNIVERSAL 2-LEAF CLIFFORD DECOMPOSITION OF COLUMN 4, ALL ODD `p, q`)**:
    Splitting on the single linear hyperplane `L = (p1 + p3 + q1 + q3) % 2`:
    - On `L = 0`, `M_4(p, q)` equals pure degree-2 quadratic `Q_2(p, q)`;
    - On `L = 1`, `M_4(p, q)` equals pure degree-2 quadratic `Q_2(p, q) ^ (p1^p2)(q1^q2)`! -/
theorem column4_two_leaf_clifford (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    let p1 := bit 1 p; let p2 := bit 2 p; let p3 := bit 3 p; let p4 := bit 4 p
    let q1 := bit 1 q; let q2 := bit 2 q; let q3 := bit 3 q; let q4 := bit 4 q
    let L  := (p1 + p3 + q1 + q3) % 2
    let Q2 := (p4 + q4 + p2 * q1 + p3 * q1 + p1 * q2 + p2 * q2 + p1 * q3 + p3 * q3) % 2
    (L = 0 → oddMultBit 4 p q = Q2) ∧
    (L = 1 → oddMultBit 4 p q = (Q2 + ((p1 + p2) % 2) * ((q1 + q2) % 2)) % 2) := by
  dsimp only
  have h := oddMultBit_4_exact p q hp hq
  dsimp only at h
  constructor <;> intro hL <;> rw [h, hL] <;> omega

-- ============================================================================
-- SECTION 2: EXACT PAULI-4 MAGIC SUM & UNIVERSAL CLIFFORD / GL(m, F_2) INVARIANCE
-- ============================================================================

/-- Exact integer 4th-moment Pauli sum for an `m`-variable Boolean function `f : Nat → Nat`:
    `pauli4Sum m f = ∑_{a < 2^m} ∑_{b < 2^m} (WHT_m (x ↦ (-1)^{f(x) ^ f(x ^^^ a)}) b)^4`.
    For a pure phase state `|ψ_f⟩ = 2^{-m/2} ∑_x (-1)^{f(x)} |x⟩`, the exact 2-Rényi stabilizer
    entropy satisfies `2^{M_2(f)} = 2^{5m} / pauli4Sum m f`! -/
def pauli4Sum (m : Nat) (f : Nat → Nat) : Int :=
  sumInt (2 ^ m) (fun a =>
    sumInt (2 ^ m) (fun b =>
      (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a))) b) ^ 4))

/-- The `2*(b-1)`-variable odd-multiplication Boolean function for Column `k` at bit-width `b`:
    `x = u + 2^(b-1) * v` encodes odd integers `p = 2*u + 1`, `q = 2*v + 1` (`u, v < 2^(b-1)`). -/
def multColFn (k b : Nat) (x : Nat) : Nat :=
  multBit k (x % 2 ^ (b - 1)) (x / 2 ^ (b - 1))

/-- Predicate: `q` has affine 1st-order XOR derivatives (i.e., `q` is a degree-≤2 Clifford phase!). -/
def IsQuadratic (m : Nat) (q : Nat → Nat) : Prop :=
  ∀ a, a < 2 ^ m → ∃ c : Nat, ∃ w : Nat, w < 2 ^ m ∧
    ∀ x, x < 2 ^ m → (q x + q (x ^^^ a)) % 2 = (c + dot2 m w x) % 2

theorem pauli4Sum_congr {m : Nat} {f g : Nat → Nat}
    (h : ∀ x, x < 2 ^ m → f x % 2 = g x % 2) :
    pauli4Sum m f = pauli4Sum m g := by
  unfold pauli4Sum
  apply sumInt_congr; intro a ha
  apply sumInt_congr; intro b _
  congr 1
  apply sumInt_congr; intro x hx
  have hxa : x ^^^ a < 2 ^ m := Nat.xor_lt_two_pow hx ha
  have h1 : signBit (f x) = signBit (g x) := by simp only [signBit, h x hx]
  have h2 : signBit (f (x ^^^ a)) = signBit (g (x ^^^ a)) := by simp only [signBit, h (x ^^^ a) hxa]
  dsimp only
  rw [h1, h2]

theorem signBit_four (c : Nat) : (signBit c) ^ 4 = 1 := by
  have h : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases h with h | h <;> simp [signBit, h]

/-- **THEOREM (UNIVERSAL CLIFFORD QUADRATIC-PHASE INVARIANCE)**:
    Adding ANY quadratic (Clifford) Boolean function `q` to `f` leaves `pauli4Sum m`
    IDENTICALLY UNCHANGED (`2^{M_2(f ^ q)} = 2^{M_2(f)}`)! -/
theorem pauli4Sum_add_quadratic (m : Nat) (f q : Nat → Nat) (hq : IsQuadratic m q) :
    pauli4Sum m (fun x => f x + q x) = pauli4Sum m f := by
  unfold pauli4Sum
  apply sumInt_congr; intro a ha
  rcases hq a ha with ⟨c, w, hw, hqw⟩
  let g (x : Nat) : Int := signBit (f x) * signBit (f (x ^^^ a))
  have hwht : ∀ b, b < 2 ^ m →
      wht m (fun x => signBit (f x + q x) * signBit (f (x ^^^ a) + q (x ^^^ a))) b =
      signBit c * wht m g (b ^^^ w) := by
    intro b _
    unfold wht
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro x hx
    have hs1 : signBit (f x + q x) = signBit (f x) * signBit (q x) := signBit_add _ _
    have hs2 : signBit (f (x ^^^ a) + q (x ^^^ a)) =
        signBit (f (x ^^^ a)) * signBit (q (x ^^^ a)) := signBit_add _ _
    have hq_sgn : signBit (q x) * signBit (q (x ^^^ a)) = signBit c * chi m w x := by
      rw [← signBit_add, ← signBit_mod2, hqw x hx, signBit_mod2, signBit_add]
      rfl
    have hchi : chi m (b ^^^ w) x = chi m b x * chi m w x := by
      rw [chi_comm m (b ^^^ w) x, chi_xor_right m x b w, chi_comm m x b, chi_comm m x w]
    dsimp only
    rw [hs1, hs2, hchi]
    show (signBit (f x) * signBit (q x)) * (signBit (f (x ^^^ a)) * signBit (q (x ^^^ a))) * chi m b x =
         signBit c * (signBit (f x) * signBit (f (x ^^^ a)) * (chi m b x * chi m w x))
    have hre : (signBit (f x) * signBit (q x)) * (signBit (f (x ^^^ a)) * signBit (q (x ^^^ a))) * chi m b x =
        signBit (f x) * signBit (f (x ^^^ a)) * (signBit (q x) * signBit (q (x ^^^ a))) * chi m b x := by grind
    rw [hre, hq_sgn]; grind
  have hsum : sumInt (2 ^ m) (fun b => (wht m (fun x => signBit (f x + q x) * signBit (f (x ^^^ a) + q (x ^^^ a))) b) ^ 4) =
      sumInt (2 ^ m) (fun b => (wht m g (b ^^^ w)) ^ 4) := by
    apply sumInt_congr; intro b hb
    rw [hwht b hb]
    have hp4 : (signBit c * wht m g (b ^^^ w)) ^ 4 = (signBit c) ^ 4 * (wht m g (b ^^^ w)) ^ 4 := by grind
    rw [hp4, signBit_four, Int.one_mul]
  rw [hsum]
  exact sumInt_xor_reindex m w hw (fun b => (wht m g b) ^ 4)

/-- Base zero function has `pauli4Sum m (fun _ => 0) = 2 ^ (5 * m)` (exact zero magic: `2^{M_2} = 1`). -/
theorem pauli4Sum_zero (m : Nat) : pauli4Sum m (fun _ => 0) = (2 : Int) ^ (5 * m) := by
  unfold pauli4Sum
  have hw0 : ∀ b, b < 2 ^ m →
      (wht m (fun _ => signBit 0 * signBit 0) b) ^ 4 = if b = 0 then ((2 : Int) ^ m) ^ 4 else 0 := by
    intro b hb
    have h1 : wht m (fun _ => signBit 0 * signBit 0) b = sumInt (2 ^ m) (fun x => chi m x b) := by
      unfold wht; apply sumInt_congr; intro x _; simp [signBit, chi_comm]
    rw [h1, sumInt_chi_orthog m b hb]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0]
  have hinner : ∀ a, a < 2 ^ m →
      sumInt (2 ^ m) (fun b => (wht m (fun _ => signBit 0 * signBit 0) b) ^ 4) = ((2 : Int) ^ m) ^ 4 := by
    intro a _
    rw [sumInt_congr (fun b hb => hw0 b hb)]
    exact sumInt_single (2 ^ m) 0 (Nat.two_pow_pos m) (((2 : Int) ^ m) ^ 4)
  rw [sumInt_congr hinner, sumInt_const]
  have hcast : ∀ r : Nat, ((2 ^ r : Nat) : Int) = (2 : Int) ^ r := by
    intro r
    induction r with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl
  rw [hcast m]
  have h5 : 5 * m = m + (m + (m + (m + m))) := by omega
  rw [h5, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
  grind

/-- **THEOREM (ANY QUADRATIC / CLIFFORD BOOLEAN FUNCTION HAS ZERO QUANTUM MAGIC)**:
    If `IsQuadratic m q`, then `pauli4Sum m q = 2 ^ (5 * m)` (so `2^{M_2(q)} = 1`)! -/
theorem pauli4Sum_of_isQuadratic (m : Nat) (q : Nat → Nat) (hq : IsQuadratic m q) :
    pauli4Sum m q = (2 : Int) ^ (5 * m) := by
  have h1 := pauli4Sum_add_quadratic m (fun _ => 0) q hq
  have h2 : pauli4Sum m (fun x => 0 + q x) = pauli4Sum m q :=
    pauli4Sum_congr (fun x _ => by simp)
  rw [← h2, h1, pauli4Sum_zero]

/-- General bijection reindexing for `sumInt N` (zero Mathlib `Finset`!). -/
theorem sumInt_bij (N : Nat) (L Linv : Nat → Nat)
    (hL_lt : ∀ x, x < N → L x < N)
    (hLinv_lt : ∀ y, y < N → Linv y < N)
    (hLinvL : ∀ x, x < N → Linv (L x) = x)
    (hLLinv : ∀ y, y < N → L (Linv y) = y)
    (g : Nat → Int) :
    sumInt N (fun x => g (L x)) = sumInt N g := by
  have h1 : ∀ x, x < N → g (L x) = sumInt N (fun y => if y = L x then g y else 0) := by
    intro x hx
    have hsingle := sumInt_single N (L x) (hL_lt x hx) (g (L x))
    rw [← hsingle]
    apply sumInt_congr; intro y _
    by_cases hxy : y = L x
    · subst hxy; simp
    · simp [hxy]
  rw [sumInt_congr h1, sumInt_swap]
  apply sumInt_congr; intro y hy
  have h2 : ∀ x, x < N → (if y = L x then g y else 0) = (if x = Linv y then g y else 0) := by
    intro x hx
    split
    · next hxy =>
      have hix : x = Linv y := by rw [hxy, hLinvL x hx]
      split
      · rfl
      · next hne => exact absurd hix hne
    · next hxy =>
      have hix : x ≠ Linv y := by intro hc; apply hxy; rw [hc, hLLinv y hy]
      split
      · next heq => exact absurd heq hix
      · rfl
  rw [sumInt_congr h2, sumInt_single N (Linv y) (hLinv_lt y hy) (g y)]

/-- **THEOREM (UNIVERSAL `GL(m, F_2)` LINEAR-BIJECTION INVARIANCE OF PAULI-4 MAGIC)**:
    Any invertible `F_2`-linear change of variables `L` on `[0, 2^m)` with transpose `LT`
    (`dot2 m (LT b) (L x) = dot2 m b x`) leaves `pauli4Sum m` IDENTICALLY UNCHANGED! -/
theorem pauli4Sum_linear_bij (m : Nat) (L Linv LT LTinv : Nat → Nat)
    (hL_lt : ∀ x, x < 2 ^ m → L x < 2 ^ m)
    (hLinv_lt : ∀ y, y < 2 ^ m → Linv y < 2 ^ m)
    (hLinvL : ∀ x, x < 2 ^ m → Linv (L x) = x)
    (hLLinv : ∀ y, y < 2 ^ m → L (Linv y) = y)
    (hL_xor : ∀ x y, x < 2 ^ m → y < 2 ^ m → L (x ^^^ y) = L x ^^^ L y)
    (hLT_lt : ∀ b, b < 2 ^ m → LT b < 2 ^ m)
    (hLTinv_lt : ∀ c, c < 2 ^ m → LTinv c < 2 ^ m)
    (hLTinvT : ∀ b, b < 2 ^ m → LTinv (LT b) = b)
    (hTLTinv : ∀ c, c < 2 ^ m → LT (LTinv c) = c)
    (hdot : ∀ b x, b < 2 ^ m → x < 2 ^ m → dot2 m (LT b) (L x) = dot2 m b x)
    (f : Nat → Nat) :
    pauli4Sum m (fun x => f (L x)) = pauli4Sum m f := by
  unfold pauli4Sum
  have hinner : ∀ a, a < 2 ^ m →
      sumInt (2 ^ m) (fun b => (wht m (fun x => signBit (f (L x)) * signBit (f (L (x ^^^ a)))) b) ^ 4) =
      sumInt (2 ^ m) (fun b => (wht m (fun x => signBit (f x) * signBit (f (x ^^^ L a))) b) ^ 4) := by
    intro a ha
    have hw : ∀ b, b < 2 ^ m →
        wht m (fun x => signBit (f (L x)) * signBit (f (L (x ^^^ a)))) b =
        wht m (fun x => signBit (f x) * signBit (f (x ^^^ L a))) (LT b) := by
      intro b hb
      unfold wht
      have hcon : sumInt (2 ^ m) (fun x => signBit (f (L x)) * signBit (f (L (x ^^^ a))) * chi m b x) =
          sumInt (2 ^ m) (fun x => signBit (f (L x)) * signBit (f (L x ^^^ L a)) * chi m (LT b) (L x)) := by
        apply sumInt_congr; intro x hx
        rw [hL_xor x a hx ha]
        have hch : chi m (LT b) (L x) = chi m b x := by simp only [chi, hdot b x hb hx]
        rw [hch]
      rw [hcon]
      exact sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
        (fun y => signBit (f y) * signBit (f (y ^^^ L a)) * chi m (LT b) y)
    rw [sumInt_congr (fun b hb => by rw [hw b hb])]
    exact sumInt_bij (2 ^ m) LT LTinv hLT_lt hLTinv_lt hLTinvT hTLTinv
      (fun c => (wht m (fun x => signBit (f x) * signBit (f (x ^^^ L a))) c) ^ 4)
  rw [sumInt_congr hinner]
  exact sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
    (fun a' => sumInt (2 ^ m) (fun b => (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a'))) b) ^ 4))

-- ============================================================================
-- SECTION 3: CLEAN `dot2` BIT-SUM LEMMAS & DUMMY-VARIABLE SCALING
-- ============================================================================

/-- Exact bit-sum formula: `dot2 m a b = sumNat m (fun i => bit i a * bit i b) % 2`! -/
theorem dot2_eq_sum_bits (m a b : Nat) :
    dot2 m a b = sumNat m (fun i => bit i a * bit i b) % 2 := by
  induction m generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [dot2, ih (a / 2) (b / 2)]
    have hshift : ∀ n (g : Nat → Nat), sumNat (n + 1) g = g 0 + sumNat n (fun i => g (i + 1)) := by
      intro n g
      induction n with
      | zero => simp [sumNat]
      | succ s ihs =>
        change sumNat (s + 1) g + g (s + 1) = g 0 + (sumNat s (fun i => g (i + 1)) + g (s + 1))
        rw [ihs]; omega
    rw [hshift k (fun i => bit i a * bit i b)]
    have hb0 : bit 0 a * bit 0 b = (a % 2) * (b % 2) := by
      simp only [bit_eq_div_mod, Nat.pow_zero, Nat.div_one]
    have hbi : ∀ i, bit (i + 1) a * bit (i + 1) b = bit i (a / 2) * bit i (b / 2) := by
      intro i
      simp only [bit_eq_div_mod, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
    rw [hb0, sumNat_congr (fun i _ => hbi i)]
    omega

theorem bit_lt2 (j x : Nat) : bit j x < 2 := by
  rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)

theorem testBit_add_mul_two_pow {s A B j : Nat} (hA : A < 2 ^ s) :
    (A + 2 ^ s * B).testBit j = if j < s then A.testBit j else B.testBit (j - s) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hj : j < s
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ s = 2 ^ j * 2 ^ (s - j) := by rw [← Nat.pow_add]; congr 1; omega
    have h2dvd : 2 ∣ 2 ^ (s - j) := by
      refine ⟨2 ^ (s - j - 1), ?_⟩
      have h : s - j = (s - j - 1) + 1 := by omega
      conv => lhs; rw [h]
      rw [Nat.pow_succ, Nat.mul_comm]
    rcases h2dvd with ⟨t, ht⟩
    have hre : A + 2 ^ s * B = 2 ^ j * (2 * (t * B)) + A := by rw [hpow, ht]; grind
    rw [hre, Nat.mul_add_div (Nat.two_pow_pos j)]
    have hmod : (2 * (t * B) + A / 2 ^ j) % 2 = (A / 2 ^ j) % 2 := by omega
    rw [hmod]
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ j = 2 ^ s * 2 ^ (j - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm A, Nat.mul_add_div (Nat.two_pow_pos s),
        Nat.div_eq_of_lt hA, Nat.add_zero]

theorem testBit_two_pow_add {m x j : Nat} (hx : x < 2 ^ m) :
    (2 ^ m + x).testBit j = if j < m then x.testBit j else decide (j = m) := by
  have h1 : 2 ^ m + x = x + 2 ^ m * 1 := by omega
  rw [h1, testBit_add_mul_two_pow hx]
  by_cases hj : j < m
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp only [hjm, decide_false]
      have hge1 : 1 ≤ j - m := by omega
      have hlt : 1 < 2 ^ (j - m) := by
        have : 2 ^ 1 ≤ 2 ^ (j - m) := Nat.pow_le_pow_right (by omega) hge1
        omega
      exact Nat.testBit_lt_two_pow hlt

theorem bit_add_two_pow {m x j : Nat} (hx : x < 2 ^ m) :
    bit j (2 ^ m + x) = if j = m then 1 else bit j x := by
  have hbit_tb : ∀ z, bit j z = if z.testBit j then 1 else 0 := by
    intro z; simp only [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
    have hm : (z / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : (z / 2 ^ j) % 2 = 0 ∨ (z / 2 ^ j) % 2 = 1) with h | h <;> simp [h]
  rw [hbit_tb, hbit_tb, testBit_two_pow_add hx]
  by_cases hj : j < m
  · have hne : j ≠ m := by omega
    simp [hj, hne]
  · by_cases hjm : j = m
    · subst hjm; simp
    · have hgt : m ≤ j := by omega
      have hxf : x.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hgt))
      simp [hj, hjm, hxf]

theorem xor_add_two_pow_lo {m x a : Nat} (hx : x < 2 ^ m) (ha : a < 2 ^ m) :
    (2 ^ m + x) ^^^ a = 2 ^ m + (x ^^^ a) := by
  have hxa : x ^^^ a < 2 ^ m := Nat.xor_lt_two_pow hx ha
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_two_pow_add hx, testBit_two_pow_add hxa]
  by_cases hi : i < m
  · simp [hi, Nat.testBit_xor]
  · have haf : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, haf]

theorem xor_add_two_pow_hi {m x a : Nat} (hx : x < 2 ^ m) (ha : a < 2 ^ m) :
    (2 ^ m + x) ^^^ (2 ^ m + a) = x ^^^ a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_two_pow_add hx, testBit_two_pow_add ha]
  by_cases hi : i < m
  · simp [hi]
  · have hxf : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    have haf : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hxf, haf]

theorem bit_zero_of_lt {m x : Nat} (hx : x < 2 ^ m) : bit m x = 0 := by
  rw [bit_eq_div_mod, Nat.div_eq_of_lt hx]

theorem dot2_succ_lo_lo {m b x : Nat} (hb : b < 2 ^ m) (_hx : x < 2 ^ m) :
    dot2 (m + 1) b x = dot2 m b x := by
  rw [dot2_eq_sum_bits (m + 1), dot2_eq_sum_bits m, sumNat, bit_zero_of_lt hb, Nat.zero_mul, Nat.add_zero]

theorem dot2_succ_lo_hi {m b x : Nat} (hb : b < 2 ^ m) (hx : x < 2 ^ m) :
    dot2 (m + 1) b (2 ^ m + x) = dot2 m b x := by
  rw [dot2_eq_sum_bits (m + 1), dot2_eq_sum_bits m, sumNat, bit_zero_of_lt hb, Nat.zero_mul, Nat.add_zero]
  congr 1; apply sumNat_congr; intro i hi
  rw [bit_add_two_pow hx]
  have hne : i ≠ m := by omega
  simp [hne]

theorem dot2_succ_hi_hi {m b x : Nat} (hb : b < 2 ^ m) (hx : x < 2 ^ m) :
    dot2 (m + 1) (2 ^ m + b) (2 ^ m + x) = (dot2 m b x + 1) % 2 := by
  rw [dot2_eq_sum_bits (m + 1), dot2_eq_sum_bits m, sumNat, bit_add_two_pow hb, bit_add_two_pow hx]
  simp only [↓reduceIte, Nat.mul_one]
  have hcon : sumNat m (fun i => bit i (2 ^ m + b) * bit i (2 ^ m + x)) =
      sumNat m (fun i => bit i b * bit i x) := by
    apply sumNat_congr; intro i hi
    rw [bit_add_two_pow hb, bit_add_two_pow hx]
    have hne : i ≠ m := by omega
    simp [hne]
  rw [hcon]; omega

/-- **THEOREM (UNIVERSAL DUMMY-VARIABLE SCALING OF PAULI-4 MAGIC)**:
    Adding one unused high bit `x_m` multiplies `pauli4Sum` by EXACTLY `32`
    (matching `2^{5(m+1)} = 32 * 2^{5m}` so `2^{M_2}` is 100% invariant!). -/
theorem pauli4Sum_add_dummy (m : Nat) (f : Nat → Nat) :
    pauli4Sum (m + 1) (fun x => f (x % 2 ^ m)) = 32 * pauli4Sum m f := by
  unfold pauli4Sum
  have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  rw [h2m1]
  have hmod_hi : ∀ x, x < 2 ^ m → (2 ^ m + x) % 2 ^ m = x := by
    intro x hx; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
  have hinner : ∀ a, a < 2 ^ m → ∀ c_hi : Nat, c_hi < 2 →
      sumInt (2 ^ m + 2 ^ m) (fun b =>
        (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) b) ^ 4) =
      16 * sumInt (2 ^ m) (fun b =>
        (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a))) b) ^ 4) := by
    intro a ha c_hi hc_hi
    let g (x : Nat) : Int := signBit (f x) * signBit (f (x ^^^ a))
    have hg_eq : ∀ x, x < 2 ^ m →
        signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) = g x ∧
        signBit (f ((2 ^ m + x) % 2 ^ m)) * signBit (f (((2 ^ m + x) ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) = g x := by
      intro x hx
      have hxa : x ^^^ a < 2 ^ m := Nat.xor_lt_two_pow hx ha
      rcases (by omega : c_hi = 0 ∨ c_hi = 1) with rfl | rfl
      · simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxa, hmod_hi x hx,
            xor_add_two_pow_lo hx ha, hmod_hi (x ^^^ a) hxa]
        exact ⟨rfl, rfl⟩
      · simp only [Nat.one_mul, Nat.mod_eq_of_lt hx, hmod_hi x hx,
            xor_add_two_pow_hi hx ha, Nat.mod_eq_of_lt hxa]
        have hlo : x ^^^ (2 ^ m + a) = 2 ^ m + (x ^^^ a) := by
          rw [Nat.xor_comm, xor_add_two_pow_lo ha hx, Nat.xor_comm]
        rw [hlo, hmod_hi (x ^^^ a) hxa]
        exact ⟨rfl, rfl⟩
    rw [sumInt_split_add]
    have hlo_b : ∀ b, b < 2 ^ m →
        wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) b =
        2 * wht m g b := by
      intro b hb
      unfold wht
      rw [h2m1, sumInt_split_add]
      have h1 : sumInt (2 ^ m) (fun x => signBit (f (x % 2 ^ m)) *
            signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) * chi (m + 1) b x) =
          sumInt (2 ^ m) (fun x => g x * chi m b x) := by
        apply sumInt_congr; intro x hx
        rw [(hg_eq x hx).1]; simp only [chi, dot2_succ_lo_lo hb hx]
      have h2 : sumInt (2 ^ m) (fun x => signBit (f ((2 ^ m + x) % 2 ^ m)) *
            signBit (f (((2 ^ m + x) ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) * chi (m + 1) b (2 ^ m + x)) =
          sumInt (2 ^ m) (fun x => g x * chi m b x) := by
        apply sumInt_congr; intro x hx
        rw [(hg_eq x hx).2]; simp only [chi, dot2_succ_lo_hi hb hx]
      rw [h1, h2]; omega
    have hhi_b : ∀ b, b < 2 ^ m →
        wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) (2 ^ m + b) = 0 := by
      intro b hb
      unfold wht
      rw [h2m1, sumInt_split_add]
      have h1 : sumInt (2 ^ m) (fun x => signBit (f (x % 2 ^ m)) *
            signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) * chi (m + 1) (2 ^ m + b) x) =
          sumInt (2 ^ m) (fun x => g x * chi m b x) := by
        apply sumInt_congr; intro x hx
        rw [(hg_eq x hx).1]
        have hch : chi (m + 1) (2 ^ m + b) x = chi m b x := by
          rw [chi_comm (m + 1), chi_comm m]; simp only [chi, dot2_succ_lo_hi hx hb]
        rw [hch]
      have h2 : sumInt (2 ^ m) (fun x => signBit (f ((2 ^ m + x) % 2 ^ m)) *
            signBit (f (((2 ^ m + x) ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m)) * chi (m + 1) (2 ^ m + b) (2 ^ m + x)) =
          sumInt (2 ^ m) (fun x => -(g x * chi m b x)) := by
        apply sumInt_congr; intro x hx
        rw [(hg_eq x hx).2]
        have hch : chi (m + 1) (2 ^ m + b) (2 ^ m + x) = -chi m b x := by
          simp only [chi, dot2_succ_hi_hi hb hx, signBit]
          have hd : dot2 m b x % 2 = 0 ∨ dot2 m b x % 2 = 1 := by omega
          rcases hd with hd | hd <;> simp [hd, Nat.add_mod]
        rw [hch]; grind
      rw [h1, h2, ← sumInt_add]
      have h0 : sumInt (2 ^ m) (fun x => g x * chi m b x + -(g x * chi m b x)) = sumInt (2 ^ m) (fun _ => 0) :=
        sumInt_congr (fun x _ => by omega)
      rw [h0, sumInt_const]; omega
    have hsum_lo : sumInt (2 ^ m) (fun b =>
          (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) b) ^ 4) =
        16 * sumInt (2 ^ m) (fun b => (wht m g b) ^ 4) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro b hb
      rw [hlo_b b hb]; grind
    have hsum_hi : sumInt (2 ^ m) (fun b =>
          (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) (2 ^ m + b)) ^ 4) = 0 := by
      have : sumInt (2 ^ m) (fun b =>
          (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (c_hi * 2 ^ m + a)) % 2 ^ m))) (2 ^ m + b)) ^ 4) =
          sumInt (2 ^ m) (fun _ => 0) :=
        sumInt_congr (fun b hb => by rw [hhi_b b hb]; rfl)
      rw [this, sumInt_const]; omega
    rw [hsum_lo, hsum_hi, Int.add_zero]
  rw [sumInt_split_add]
  have h1 : sumInt (2 ^ m) (fun a => sumInt (2 ^ m + 2 ^ m) (fun b =>
        (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ a) % 2 ^ m))) b) ^ 4)) =
      16 * sumInt (2 ^ m) (fun a => sumInt (2 ^ m) (fun b =>
        (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a))) b) ^ 4)) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro a ha
    have := hinner a ha 0 (by omega); simpa using this
  have h2 : sumInt (2 ^ m) (fun a => sumInt (2 ^ m + 2 ^ m) (fun b =>
        (wht (m + 1) (fun x => signBit (f (x % 2 ^ m)) * signBit (f ((x ^^^ (2 ^ m + a)) % 2 ^ m))) b) ^ 4)) =
      16 * sumInt (2 ^ m) (fun a => sumInt (2 ^ m) (fun b =>
        (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a))) b) ^ 4)) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro a ha
    have := hinner a ha 1 (by omega); simpa using this
  rw [h1, h2]; grind

-- ============================================================================
-- SECTION 4: BIT-WIDTH INVARIANCE OF `multColFn k b` FOR ALL `b >= k -> INF`!
-- ============================================================================

theorem bit_xor_eq (j x a : Nat) : bit j (x ^^^ a) = (bit j x + bit j a) % 2 := by
  have hbit_tb : ∀ z, bit j z = if z.testBit j then 1 else 0 := by
    intro z; simp only [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
    have hm : (z / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : (z / 2 ^ j) % 2 = 0 ∨ (z / 2 ^ j) % 2 = 1) with h | h <;> simp [h]
  rw [hbit_tb, hbit_tb, hbit_tb, Nat.testBit_xor]
  cases x.testBit j <;> cases a.testBit j <;> decide

theorem dot2_two_pow (m j x : Nat) (hj : j < m) : dot2 m (2 ^ j) x = bit j x := by
  rw [dot2_eq_sum_bits]
  have hbit_p : ∀ i, bit i (2 ^ j) = if i = j then 1 else 0 := by
    intro i
    have hbit_tb : ∀ z, bit i z = if z.testBit i then 1 else 0 := by
      intro z; simp only [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
      have hm : (z / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : (z / 2 ^ i) % 2 = 0 ∨ (z / 2 ^ i) % 2 = 1) with h | h <;> simp [h]
    rw [hbit_tb, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  have hcon : sumNat m (fun i => bit i (2 ^ j) * bit i x) =
      sumNat m (fun i => if i = j then bit j x else 0) := by
    apply sumNat_congr; intro i _
    rw [hbit_p i]; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hcon]
  have hsingle : ∀ n k, k < n → ∀ v : Nat, sumNat n (fun i => if i = k then v else 0) = v := by
    intro n k hk v
    induction n with
    | zero => omega
    | succ s ih =>
      simp only [sumNat]
      by_cases hks : s = k
      · subst hks
        have h0 : sumNat s (fun i => if i = s then v else 0) = 0 := by
          rw [sumNat_congr (g := fun _ => 0)]
          · simp [sumNat_const]
          · intro i hi
            have hne : i ≠ s := by omega
            simp [hne]
        simp [h0]
      · rw [ih (by omega)]; simp [hks]
  rw [hsingle m j hj (bit j x)]
  have := bit_lt2 j x; omega

theorem isQuadratic_bit (m j : Nat) (_hj : j < m) : IsQuadratic m (fun x => bit j x) := by
  intro a _
  refine ⟨bit j a, 0, Nat.two_pow_pos m, ?_⟩
  intro x _
  dsimp only
  rw [bit_xor_eq, dot2_zero_left, Nat.add_zero]
  omega

theorem isQuadratic_add (m : Nat) (f g : Nat → Nat)
    (hf : IsQuadratic m f) (hg : IsQuadratic m g) :
    IsQuadratic m (fun x => f x + g x) := by
  intro a ha
  rcases hf a ha with ⟨c1, w1, hw1, h1⟩
  rcases hg a ha with ⟨c2, w2, hw2, h2⟩
  refine ⟨c1 + c2, w1 ^^^ w2, Nat.xor_lt_two_pow hw1 hw2, ?_⟩
  intro x hx
  have h1x := h1 x hx
  have h2x := h2 x hx
  have hdw : dot2 m (w1 ^^^ w2) x = (dot2 m w1 x + dot2 m w2 x) % 2 := by
    rw [dot2_comm, dot2_xor_right, dot2_comm m x w1, dot2_comm m x w2]
  dsimp only
  rw [hdw]
  omega

theorem isQuadratic_mul_bits (m j1 j2 : Nat) (hj1 : j1 < m) (hj2 : j2 < m) :
    IsQuadratic m (fun x => bit j1 x * bit j2 x) := by
  intro a _
  let a1 := bit j1 a
  let a2 := bit j2 a
  let w := (if a2 = 1 then 2 ^ j1 else 0) ^^^ (if a1 = 1 then 2 ^ j2 else 0)
  have hw_lt : w < 2 ^ m := by
    have h1 : (if a2 = 1 then 2 ^ j1 else 0) < 2 ^ m := by
      split
      · exact Nat.pow_lt_pow_right (by omega) hj1
      · exact Nat.two_pow_pos m
    have h2 : (if a1 = 1 then 2 ^ j2 else 0) < 2 ^ m := by
      split
      · exact Nat.pow_lt_pow_right (by omega) hj2
      · exact Nat.two_pow_pos m
    exact Nat.xor_lt_two_pow h1 h2
  refine ⟨a1 * a2, w, hw_lt, ?_⟩
  intro x _
  have ha1 := bit_lt2 j1 a; have ha2 := bit_lt2 j2 a
  have hx1 := bit_lt2 j1 x; have hx2 := bit_lt2 j2 x
  have hdw : dot2 m w x = (a2 * bit j1 x + a1 * bit j2 x) % 2 := by
    rw [dot2_comm, dot2_xor_right, dot2_comm m x, dot2_comm m x]
    rcases (by omega : a1 = 0 ∨ a1 = 1) with h1 | h1 <;>
    rcases (by omega : a2 = 0 ∨ a2 = 1) with h2 | h2 <;>
    simp [h1, h2, dot2_zero_left, dot2_two_pow m j1 x hj1, dot2_two_pow m j2 x hj2]
  dsimp only
  rw [bit_xor_eq j1, bit_xor_eq j2, hdw]
  change (bit j1 x * bit j2 x + ((bit j1 x + a1) % 2) * ((bit j2 x + a2) % 2)) % 2 =
         (a1 * a2 + (a2 * bit j1 x + a1 * bit j2 x) % 2) % 2
  rcases (by omega : bit j1 x = 0 ∨ bit j1 x = 1) with h1 | h1 <;>
  rcases (by omega : bit j2 x = 0 ∨ bit j2 x = 1) with h2 | h2 <;>
  rcases (by omega : a1 = 0 ∨ a1 = 1) with h3 | h3 <;>
  rcases (by omega : a2 = 0 ∨ a2 = 1) with h4 | h4 <;>
  simp [h1, h2, h3, h4]

/-- Bit permutation `stepPerm r`: moves the two new high bits of `(u, v)` to bit positions `2r, 2r+1`. -/
def stepPerm (r x : Nat) : Nat :=
  let u_lo := x % 2 ^ r
  let u_hi := (x / 2 ^ r) % 2
  let v_lo := (x / 2 ^ (r + 1)) % 2 ^ r
  let v_hi := (x / 2 ^ (2 * r + 1)) % 2
  u_lo + 2 ^ r * v_lo + 2 ^ (2 * r) * u_hi + 2 ^ (2 * r + 1) * v_hi

def stepPermInv (r y : Nat) : Nat :=
  let u_lo := y % 2 ^ r
  let v_lo := (y / 2 ^ r) % 2 ^ r
  let u_hi := (y / 2 ^ (2 * r)) % 2
  let v_hi := (y / 2 ^ (2 * r + 1)) % 2
  u_lo + 2 ^ r * u_hi + 2 ^ (r + 1) * v_lo + 2 ^ (2 * r + 1) * v_hi

theorem testBit_stepPerm (r x i : Nat) :
    (stepPerm r x).testBit i =
      if i < r then x.testBit i
      else if i < 2 * r then x.testBit (i + 1)
      else if i = 2 * r then x.testBit r
      else if i = 2 * r + 1 then x.testBit (2 * r + 1)
      else false := by
  unfold stepPerm
  have ha : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : (x / 2 ^ (r + 1)) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1 : x % 2 ^ r + 2 ^ r * ((x / 2 ^ (r + 1)) % 2 ^ r) < 2 ^ (2 * r) := by
    have hp : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
    have hle : (x / 2 ^ (r + 1)) % 2 ^ r + 1 ≤ 2 ^ r := hc
    have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have h2 : x % 2 ^ r + 2 ^ r * ((x / 2 ^ (r + 1)) % 2 ^ r) + 2 ^ (2 * r) * ((x / 2 ^ r) % 2) < 2 ^ (2 * r + 1) := by
    have hp : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_succ]
    have hle : (x / 2 ^ r) % 2 + 1 ≤ 2 := hb
    have hm := Nat.mul_le_mul_left (2 ^ (2 * r)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have htb1 : ∀ z j, (z % 2).testBit j = (decide (j = 0) && z.testBit 0) := by
    intro z j
    have h := Nat.testBit_mod_two_pow z 1 j; simp only [Nat.pow_one] at h; rw [h]
    by_cases hj : j = 0
    · subst hj; simp
    · have hn : ¬(j < 1) := by omega
      simp [hj, hn]
  rw [testBit_add_mul_two_pow h2]
  by_cases hi1 : i < 2 * r + 1
  · simp only [hi1, ↓reduceIte, testBit_add_mul_two_pow h1]
    by_cases hi2 : i < 2 * r
    · simp only [hi2, ↓reduceIte, testBit_add_mul_two_pow ha]
      by_cases hi3 : i < r
      · simp only [hi3, ↓reduceIte, Nat.testBit_mod_two_pow]; simp
      · simp only [hi3, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        have hlt : i - r < r := by omega
        have heq : i - r + (r + 1) = i + 1 := by omega
        simp [hlt, heq]
    · have heq : i = 2 * r := by omega
      rw [heq]
      have hn1 : ¬(2 * r < r) := by omega
      have hn2 : ¬(2 * r < 2 * r) := by omega
      simp only [hn1, hn2, ↓reduceIte, Nat.sub_self, htb1, Nat.testBit_div_two_pow]; simp
  · have hn1 : ¬(i < r) := by omega
    have hn2 : ¬(i < 2 * r) := by omega
    have hn3 : i ≠ 2 * r := by omega
    simp only [hi1, hn1, hn2, hn3, ↓reduceIte]
    by_cases hi4 : i = 2 * r + 1
    · rw [hi4]; simp only [Nat.sub_self, ↓reduceIte, htb1, Nat.testBit_div_two_pow]; simp
    · simp only [hi4, ↓reduceIte, htb1]
      have hne : i - (2 * r + 1) ≠ 0 := by omega
      simp [hne]

theorem testBit_stepPermInv (r y i : Nat) :
    (stepPermInv r y).testBit i =
      if i < r then y.testBit i
      else if i = r then y.testBit (2 * r)
      else if i < 2 * r + 1 then y.testBit (i - 1)
      else if i = 2 * r + 1 then y.testBit (2 * r + 1)
      else false := by
  unfold stepPermInv
  have ha : y % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : (y / 2 ^ (2 * r)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : (y / 2 ^ r) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1 : y % 2 ^ r + 2 ^ r * ((y / 2 ^ (2 * r)) % 2) < 2 ^ (r + 1) := by
    have hp : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [Nat.pow_succ]
    have hle : (y / 2 ^ (2 * r)) % 2 + 1 ≤ 2 := hb
    have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have h2 : y % 2 ^ r + 2 ^ r * ((y / 2 ^ (2 * r)) % 2) + 2 ^ (r + 1) * ((y / 2 ^ r) % 2 ^ r) < 2 ^ (2 * r + 1) := by
    have hp : 2 ^ (2 * r + 1) = 2 ^ (r + 1) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
    have hle : (y / 2 ^ r) % 2 ^ r + 1 ≤ 2 ^ r := hc
    have hm := Nat.mul_le_mul_left (2 ^ (r + 1)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have htb1 : ∀ z j, (z % 2).testBit j = (decide (j = 0) && z.testBit 0) := by
    intro z j
    have h := Nat.testBit_mod_two_pow z 1 j; simp only [Nat.pow_one] at h; rw [h]
    by_cases hj : j = 0
    · subst hj; simp
    · have hn : ¬(j < 1) := by omega
      simp [hj, hn]
  rw [testBit_add_mul_two_pow h2]
  by_cases hi1 : i < 2 * r + 1
  · simp only [hi1, ↓reduceIte, testBit_add_mul_two_pow h1]
    by_cases hi2 : i < r + 1
    · simp only [hi2, ↓reduceIte, testBit_add_mul_two_pow ha]
      by_cases hi3 : i < r
      · simp only [hi3, ↓reduceIte, Nat.testBit_mod_two_pow]; simp
      · have heq : i = r := by omega
        rw [heq]
        have hn : ¬(r < r) := by omega
        simp only [hn, ↓reduceIte, Nat.sub_self, htb1, Nat.testBit_div_two_pow]; simp
    · have hn1 : ¬(i < r) := by omega
      have hn2 : i ≠ r := by omega
      simp only [hn1, hn2, hi2, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      have hlt : i - (r + 1) < r := by omega
      have heq : i - (r + 1) + r = i - 1 := by omega
      simp [hlt, heq]
  · have hn1 : ¬(i < r) := by omega
    have hn2 : i ≠ r := by omega
    simp only [hi1, hn1, hn2, ↓reduceIte]
    by_cases hi4 : i = 2 * r + 1
    · rw [hi4]; simp only [Nat.sub_self, ↓reduceIte, htb1, Nat.testBit_div_two_pow]; simp
    · simp only [hi4, ↓reduceIte, htb1]
      have hne : i - (2 * r + 1) ≠ 0 := by omega
      simp [hne]

theorem stepPerm_props (r : Nat) :
    let m := 2 * r + 2
    (∀ x, x < 2 ^ m → stepPerm r x < 2 ^ m) ∧
    (∀ y, y < 2 ^ m → stepPermInv r y < 2 ^ m) ∧
    (∀ x, x < 2 ^ m → stepPermInv r (stepPerm r x) = x) ∧
    (∀ y, y < 2 ^ m → stepPerm r (stepPermInv r y) = y) ∧
    (∀ x y, x < 2 ^ m → y < 2 ^ m → stepPerm r (x ^^^ y) = stepPerm r x ^^^ stepPerm r y) ∧
    (∀ b x, b < 2 ^ m → x < 2 ^ m → dot2 m (stepPerm r b) (stepPerm r x) = dot2 m b x) := by
  dsimp only
  have hL_lt : ∀ x, x < 2 ^ (2 * r + 2) → stepPerm r x < 2 ^ (2 * r + 2) := by
    intro x _; unfold stepPerm; dsimp only
    have ha : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hc : (x / 2 ^ (r + 1)) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hd : (x / 2 ^ (2 * r + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : x % 2 ^ r + 2 ^ r * ((x / 2 ^ (r + 1)) % 2 ^ r) < 2 ^ (2 * r) := by
      have hp : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      have hle : (x / 2 ^ (r + 1)) % 2 ^ r + 1 ≤ 2 ^ r := hc
      have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h2 : x % 2 ^ r + 2 ^ r * ((x / 2 ^ (r + 1)) % 2 ^ r) + 2 ^ (2 * r) * ((x / 2 ^ r) % 2) < 2 ^ (2 * r + 1) := by
      have hp : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_succ]
      have hle : (x / 2 ^ r) % 2 + 1 ≤ 2 := hb
      have hm := Nat.mul_le_mul_left (2 ^ (2 * r)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hp : 2 ^ (2 * r + 2) = 2 ^ (2 * r + 1) * 2 := by rw [Nat.pow_succ]
    have hle : (x / 2 ^ (2 * r + 1)) % 2 + 1 ≤ 2 := hd
    have hm := Nat.mul_le_mul_left (2 ^ (2 * r + 1)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have hLinv_lt : ∀ y, y < 2 ^ (2 * r + 2) → stepPermInv r y < 2 ^ (2 * r + 2) := by
    intro y _; unfold stepPermInv; dsimp only
    have ha : y % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb : (y / 2 ^ (2 * r)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hc : (y / 2 ^ r) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hd : (y / 2 ^ (2 * r + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h1 : y % 2 ^ r + 2 ^ r * ((y / 2 ^ (2 * r)) % 2) < 2 ^ (r + 1) := by
      have hp : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [Nat.pow_succ]
      have hle : (y / 2 ^ (2 * r)) % 2 + 1 ≤ 2 := hb
      have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have h2 : y % 2 ^ r + 2 ^ r * ((y / 2 ^ (2 * r)) % 2) + 2 ^ (r + 1) * ((y / 2 ^ r) % 2 ^ r) < 2 ^ (2 * r + 1) := by
      have hp : 2 ^ (2 * r + 1) = 2 ^ (r + 1) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      have hle : (y / 2 ^ r) % 2 ^ r + 1 ≤ 2 ^ r := hc
      have hm := Nat.mul_le_mul_left (2 ^ (r + 1)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hp : 2 ^ (2 * r + 2) = 2 ^ (2 * r + 1) * 2 := by rw [Nat.pow_succ]
    have hle : (y / 2 ^ (2 * r + 1)) % 2 + 1 ≤ 2 := hd
    have hm := Nat.mul_le_mul_left (2 ^ (2 * r + 1)) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
  refine ⟨hL_lt, hLinv_lt, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_stepPermInv r _ i]
    by_cases h1 : i < r
    · simp only [h1, ↓reduceIte, testBit_stepPerm]
    · by_cases h2 : i = r
      · rw [h2]; simp only [↓reduceIte, testBit_stepPerm]
        have hn1 : ¬(2 * r < r) := by omega
        have hn2 : ¬(2 * r < 2 * r) := by omega
        simp only [hn1, hn2, ↓reduceIte]
        have hr0 : ¬(r < r) := by omega
        simp [hr0]
      · by_cases h3 : i < 2 * r + 1
        · simp only [h1, h2, h3, ↓reduceIte, testBit_stepPerm]
          have hn1 : ¬(i - 1 < r) := by omega
          have hlt2 : i - 1 < 2 * r := by omega
          have heq : i - 1 + 1 = i := by omega
          simp [hn1, hlt2, heq]
        · by_cases h4 : i = 2 * r + 1
          · rw [h4]; simp only [testBit_stepPerm]
            have hn1 : ¬(2 * r + 1 < r) := by omega
            have hn2 : ¬(2 * r + 1 < 2 * r) := by omega
            have hn3 : 2 * r + 1 ≠ r := by omega
            have hn4 : ¬(2 * r + 1 < 2 * r + 1) := by omega
            simp [hn1, hn2, hn3, hn4]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            symm
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro y hy
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_stepPerm r _ i]
    by_cases h1 : i < r
    · simp only [h1, ↓reduceIte, testBit_stepPermInv]
    · by_cases h2 : i < 2 * r
      · simp only [h1, h2, ↓reduceIte, testBit_stepPermInv]
        have hn1 : ¬(i + 1 < r) := by omega
        have hn2 : i + 1 ≠ r := by omega
        have hlt3 : i + 1 < 2 * r + 1 := by omega
        simp [hn1, hn2, hlt3]
      · by_cases h3 : i = 2 * r
        · rw [h3]; simp only [testBit_stepPermInv]
          have hn1 : ¬(2 * r < r) := by omega
          have hn2 : ¬(2 * r < 2 * r) := by omega
          have hn3 : ¬(r < r) := by omega
          simp [hn1, hn2, hn3]
        · by_cases h4 : i = 2 * r + 1
          · rw [h4]; simp only [testBit_stepPermInv]
            have hn1 : ¬(2 * r + 1 < r) := by omega
            have hn2 : ¬(2 * r + 1 < 2 * r) := by omega
            have hn4 : 2 * r + 1 ≠ r := by omega
            have hn5 : ¬(2 * r + 1 < 2 * r + 1) := by omega
            simp [hn1, hn2, hn4, hn5]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            symm
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro x y _ _
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_stepPerm, testBit_stepPerm, testBit_stepPerm]
    by_cases h1 : i < r
    · simp only [h1, ↓reduceIte, Nat.testBit_xor]
    · by_cases h2 : i < 2 * r
      · simp only [h1, h2, ↓reduceIte, Nat.testBit_xor]
      · by_cases h3 : i = 2 * r
        · simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte, Nat.testBit_xor]
        · by_cases h4 : i = 2 * r + 1
          · simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte, Nat.testBit_xor]
          · simp only [h1, h2, h3, h4, ↓reduceIte]; rfl
  · intro b x _ _
    rw [dot2_eq_sum_bits, dot2_eq_sum_bits]
    have hbit_tb : ∀ j z, bit j z = if z.testBit j then 1 else 0 := by
      intro j z; simp only [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
      have hm : (z / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : (z / 2 ^ j) % 2 = 0 ∨ (z / 2 ^ j) % 2 = 1) with h | h <;> simp [h]
    have hbit_sp : ∀ j z, bit j (stepPerm r z) =
        if j < r then bit j z
        else if j < 2 * r then bit (j + 1) z
        else if j = 2 * r then bit r z
        else if j = 2 * r + 1 then bit (2 * r + 1) z
        else 0 := by
      intro j z
      rw [hbit_tb, testBit_stepPerm]
      by_cases h1 : j < r
      · simp only [h1, ↓reduceIte, hbit_tb]
      · by_cases h2 : j < 2 * r
        · simp only [h1, h2, ↓reduceIte, hbit_tb]
        · by_cases h3 : j = 2 * r
          · simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte, hbit_tb]
          · by_cases h4 : j = 2 * r + 1
            · simp only [h1, h2, h3, ↓reduceIte]; simp only [h4, ↓reduceIte, hbit_tb]
            · simp only [h1, h2, h3, h4, ↓reduceIte]; rfl
    have hsum_eq : sumNat (2 * r + 2) (fun i => bit i (stepPerm r b) * bit i (stepPerm r x)) =
        sumNat (2 * r + 2) (fun i => bit i b * bit i x) := by
      simp only [sumNat]
      have h2r1 : bit (2 * r + 1) (stepPerm r b) * bit (2 * r + 1) (stepPerm r x) =
          bit (2 * r + 1) b * bit (2 * r + 1) x := by
        rw [hbit_sp, hbit_sp]
        have hn1 : ¬(2 * r + 1 < r) := by omega
        have hn2 : ¬(2 * r + 1 < 2 * r) := by omega
        have hn3 : 2 * r + 1 ≠ 2 * r := by omega
        simp only [hn1, hn2, hn3, ↓reduceIte]
      have h2r : bit (2 * r) (stepPerm r b) * bit (2 * r) (stepPerm r x) = bit r b * bit r x := by
        rw [hbit_sp, hbit_sp]
        have hn1 : ¬(2 * r < r) := by omega
        have hn2 : ¬(2 * r < 2 * r) := by omega
        simp only [hn1, hn2, ↓reduceIte]
      have h2r_sp : 2 * r = r + r := by omega
      rw [h2r1, h2r, h2r_sp, sumNat_split_add r r]
      have hlo : sumNat r (fun i => bit i (stepPerm r b) * bit i (stepPerm r x)) =
          sumNat r (fun i => bit i b * bit i x) := by
        apply sumNat_congr; intro i hi; rw [hbit_sp, hbit_sp]; simp only [hi, ↓reduceIte]
      have hhi : sumNat r (fun i => bit (r + i) (stepPerm r b) * bit (r + i) (stepPerm r x)) =
          sumNat r (fun i => bit (r + 1 + i) b * bit (r + 1 + i) x) := by
        apply sumNat_congr; intro i hi
        rw [hbit_sp, hbit_sp]
        have hn1 : ¬(r + i < r) := by omega
        have hlt2 : r + i < 2 * r := by omega
        have heq : r + i + 1 = r + 1 + i := by omega
        simp only [hn1, hlt2, heq, ↓reduceIte]
      rw [hlo, hhi]
      have hrhs : sumNat (r + r + 1) (fun i => bit i b * bit i x) =
          sumNat r (fun i => bit i b * bit i x) + bit r b * bit r x +
          sumNat r (fun i => bit (r + 1 + i) b * bit (r + 1 + i) x) := by
        have hsp : r + r + 1 = (r + 1) + r := by omega
        rw [hsp, sumNat_split_add (r + 1) r, sumNat]
      have hsp3 : sumNat (r + r) (fun i => bit i b * bit i x) + bit (r + r) b * bit (r + r) x =
          sumNat (r + r + 1) (fun i => bit i b * bit i x) := rfl
      rw [hsp3, hrhs]; omega
    rw [hsum_eq]

/-- **THEOREM (UNIVERSAL BIT-WIDTH SCALING OF `multColFn k b` FOR ALL `b ≥ k → ∞`)**:
    Increasing the odd-integer bit-width `b ↦ b + 1` (for ANY `b ≥ k ≥ 1`) multiplies
    `pauli4Sum` by EXACTLY `32^2 = 1024`, keeping `2^{M_2(M_k)} = 2^{5m} / pauli4Sum`
    100% INVARIANT across ALL bit-widths `b ≥ k → ∞`! -/
theorem pauli4Sum_multColFn_step (k b : Nat) (hk : k ≥ 1) (hb : b ≥ k) :
    pauli4Sum (2 * b) (multColFn k (b + 1)) = 32 ^ 2 * pauli4Sum (2 * (b - 1)) (multColFn k b) := by
  let r := b - 1
  have hm_eq : 2 * b = 2 * r + 2 := by omega
  have hr_eq : 2 * (b - 1) = 2 * r := rfl
  rw [hm_eq, hr_eq]
  have hp := stepPerm_props r
  let c := if b = k then 1 else 0
  have hrel : ∀ y, y < 2 ^ (2 * r + 2) →
      multColFn k (b + 1) (stepPermInv r y) % 2 =
      (multColFn k b (y % 2 ^ (2 * r)) + c * bit (2 * r) y + c * bit (2 * r + 1) y) % 2 := by
    intro y _
    unfold multColFn multBit
    have hb1 : b + 1 - 1 = r + 1 := by omega
    rw [hb1]
    let u_lo := y % 2 ^ r
    let v_lo := (y / 2 ^ r) % 2 ^ r
    let u_hi := (y / 2 ^ (2 * r)) % 2
    let v_hi := (y / 2 ^ (2 * r + 1)) % 2
    have hu_lo : u_lo < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv_lo : v_lo < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hu_hi : u_hi < 2 := Nat.mod_lt _ (by decide)
    have hv_hi : v_hi < 2 := Nat.mod_lt _ (by decide)
    have hu_lt : u_lo + 2 ^ r * u_hi < 2 ^ (r + 1) := by
      have hp2 : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [Nat.pow_succ]
      have hle : u_hi + 1 ≤ 2 := hu_hi
      have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hsp_eq : stepPermInv r y = (u_lo + 2 ^ r * u_hi) + 2 ^ (r + 1) * (v_lo + 2 ^ r * v_hi) := by
      unfold stepPermInv
      have hp2 : 2 ^ (2 * r + 1) = 2 ^ (r + 1) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hp2]; grind
    have hu_val : stepPermInv r y % 2 ^ (r + 1) = u_lo + 2 ^ r * u_hi := by
      rw [hsp_eq, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    have hv_val : stepPermInv r y / 2 ^ (r + 1) = v_lo + 2 ^ r * v_hi := by
      rw [hsp_eq, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt, Nat.add_zero]
    have hy_mod_u : (y % 2 ^ (2 * r)) % 2 ^ r = u_lo := by
      have hp2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hp2, Nat.mod_mul_right_mod]
    have hy_mod_v : (y % 2 ^ (2 * r)) / 2 ^ r = v_lo := by
      have hp2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv := Nat.div_add_mod y (2 ^ r)
      have hq := Nat.div_add_mod (y / 2 ^ r) (2 ^ r)
      have hlt : 2 ^ r * v_lo + u_lo < 2 ^ r * 2 ^ r := by
        have hle : v_lo + 1 ≤ 2 ^ r := hv_lo
        have hm := Nat.mul_le_mul_left (2 ^ r) hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have hmod : y % (2 ^ r * 2 ^ r) = 2 ^ r * v_lo + u_lo := by
        have hy_sp : y = (2 ^ r * 2 ^ r) * ((y / 2 ^ r) / 2 ^ r) + (2 ^ r * v_lo + u_lo) := by
          calc y = 2 ^ r * (y / 2 ^ r) + u_lo := hdiv.symm
            _ = 2 ^ r * (2 ^ r * ((y / 2 ^ r) / 2 ^ r) + v_lo) + u_lo := by rw [hq]
            _ = (2 ^ r * 2 ^ r) * ((y / 2 ^ r) / 2 ^ r) + (2 ^ r * v_lo + u_lo) := by grind
        conv => lhs; rw [hy_sp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hp2, hmod, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lo, Nat.add_zero]
    rw [hu_val, hv_val, hy_mod_u, hy_mod_v]
    have h2b_eq : 2 ^ b = 2 * 2 ^ r := by
      have : b = r + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h2u1 : 2 * (u_lo + 2 ^ r * u_hi) + 1 = (2 * u_lo + 1) + 2 ^ b * u_hi := by rw [h2b_eq]; grind
    have h2v1 : 2 * (v_lo + 2 ^ r * v_hi) + 1 = (2 * v_lo + 1) + 2 ^ b * v_hi := by rw [h2b_eq]; grind
    rw [h2u1, h2v1]
    have hu_lt_b : 2 * u_lo + 1 < 2 ^ b := by rw [h2b_eq]; omega
    have hv_lt_b : 2 * v_lo + 1 < 2 ^ b := by rw [h2b_eq]; omega
    have hb_bit_u : bit (2 * r) y = u_hi := bit_eq_div_mod (2 * r) y
    have hb_bit_v : bit (2 * r + 1) y = v_hi := bit_eq_div_mod (2 * r + 1) y
    rw [hb_bit_u, hb_bit_v]
    by_cases hbk : b = k
    · subst hbk
      simp only [c, ↓reduceIte, Nat.one_mul]
      have hodd_u : (2 * u_lo + 1 + 2 ^ b * u_hi) % 2 = 1 := by
        have : 2 ^ b * u_hi = 2 * (2 ^ r * u_hi) := by rw [h2b_eq]; grind
        omega
      have hodd_v : (2 * v_lo + 1 + 2 ^ b * v_hi) % 2 = 1 := by
        have : 2 ^ b * v_hi = 2 * (2 ^ r * v_hi) := by rw [h2b_eq]; grind
        omega
      have hloc := oddMultBit_localization b (2 * u_lo + 1 + 2 ^ b * u_hi) (2 * v_lo + 1 + 2 ^ b * v_hi) hk
        hodd_u hodd_v
      unfold oddMultBit at hloc
      rw [hloc]
      have hmu : (2 * u_lo + 1 + 2 ^ b * u_hi) % 2 ^ b = 2 * u_lo + 1 := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt_b]
      have hmv : (2 * v_lo + 1 + 2 ^ b * v_hi) % 2 ^ b = 2 * v_lo + 1 := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt_b]
      have hbu : bit b (2 * u_lo + 1 + 2 ^ b * u_hi) = u_hi := by
        rw [bit_eq_div_mod, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hu_lt_b, Nat.add_zero, Nat.mod_eq_of_lt hu_hi]
      have hbv : bit b (2 * v_lo + 1 + 2 ^ b * v_hi) = v_hi := by
        rw [bit_eq_div_mod, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hv_lt_b, Nat.add_zero, Nat.mod_eq_of_lt hv_hi]
      rw [hmu, hmv, hbu, hbv]; omega
    · simp only [c, hbk, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      have hpow_dvd : 2 ^ (k + 1) ∣ 2 ^ b := by
        refine ⟨2 ^ (b - (k + 1)), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      rw [← bit_mod_pow_lt (k := k + 1) (by omega)]
      conv => rhs; arg 1; rw [← bit_mod_pow_lt (k := k + 1) (by omega)]
      rcases hpow_dvd with ⟨t, ht⟩
      have hprod_mod : ((2 * u_lo + 1 + 2 ^ b * u_hi) * (2 * v_lo + 1 + 2 ^ b * v_hi)) % 2 ^ (k + 1) =
          ((2 * u_lo + 1) * (2 * v_lo + 1)) % 2 ^ (k + 1) := by
        rw [ht]
        have hre : (2 * u_lo + 1 + 2 ^ (k + 1) * t * u_hi) * (2 * v_lo + 1 + 2 ^ (k + 1) * t * v_hi) =
            2 ^ (k + 1) * (t * u_hi * (2 * v_lo + 1 + 2 ^ (k + 1) * t * v_hi) +
              (2 * u_lo + 1) * t * v_hi) + (2 * u_lo + 1) * (2 * v_lo + 1) := by grind
        rw [hre, Nat.mul_add_mod]
      rw [hprod_mod]
  have hbij : pauli4Sum (2 * r + 2) (fun y => multColFn k (b + 1) (stepPermInv r y)) =
      pauli4Sum (2 * r + 2) (multColFn k (b + 1)) := by
    have hLinv_xor : ∀ x y, x < 2 ^ (2 * r + 2) → y < 2 ^ (2 * r + 2) →
        stepPermInv r (x ^^^ y) = stepPermInv r x ^^^ stepPermInv r y := by
      intro x y hx hy
      have h1 := hp.2.2.1 (stepPermInv r x ^^^ stepPermInv r y)
        (Nat.xor_lt_two_pow (hp.2.1 x hx) (hp.2.1 y hy))
      rw [hp.2.2.2.2.1 _ _ (hp.2.1 x hx) (hp.2.1 y hy), hp.2.2.2.1 x hx, hp.2.2.2.1 y hy] at h1
      exact h1
    have hdot_inv : ∀ b0 x0, b0 < 2 ^ (2 * r + 2) → x0 < 2 ^ (2 * r + 2) →
        dot2 (2 * r + 2) (stepPermInv r b0) (stepPermInv r x0) = dot2 (2 * r + 2) b0 x0 := by
      intro b0 x0 hb0 hx0
      have h1 := hp.2.2.2.2.2 (stepPermInv r b0) (stepPermInv r x0) (hp.2.1 b0 hb0) (hp.2.1 x0 hx0)
      rw [hp.2.2.2.1 b0 hb0, hp.2.2.2.1 x0 hx0] at h1
      exact h1.symm
    exact pauli4Sum_linear_bij (2 * r + 2) (stepPermInv r) (stepPerm r) (stepPermInv r) (stepPerm r)
      hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hLinv_xor hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hdot_inv (multColFn k (b + 1))
  rw [← hbij]
  have hcon : pauli4Sum (2 * r + 2) (fun y => multColFn k (b + 1) (stepPermInv r y)) =
      pauli4Sum (2 * r + 2) (fun y => multColFn k b (y % 2 ^ (2 * r)) + (c * bit (2 * r) y + c * bit (2 * r + 1) y)) :=
    pauli4Sum_congr (fun y hy => by rw [hrel y hy]; omega)
  rw [hcon]
  have hq_lin : IsQuadratic (2 * r + 2) (fun y => c * bit (2 * r) y + c * bit (2 * r + 1) y) := by
    have hc01 : c = 0 ∨ c = 1 := by simp only [c]; split <;> simp
    rcases hc01 with hc0 | hc1
    · intro a _; refine ⟨0, 0, Nat.two_pow_pos _, ?_⟩
      intro x _; simp [hc0, dot2_zero_left]
    · simp only [hc1, Nat.one_mul]
      exact isQuadratic_add (2 * r + 2) _ _ (isQuadratic_bit (2 * r + 2) (2 * r) (by omega))
        (isQuadratic_bit (2 * r + 2) (2 * r + 1) (by omega))
  rw [pauli4Sum_add_quadratic (2 * r + 2) _ _ hq_lin]
  have hd1 : pauli4Sum (2 * r + 2) (fun y => multColFn k b (y % 2 ^ (2 * r))) =
      pauli4Sum ((2 * r + 1) + 1) (fun y => (fun z => multColFn k b (z % 2 ^ (2 * r))) (y % 2 ^ (2 * r + 1))) := by
    apply pauli4Sum_congr; intro y _
    dsimp only
    have hp2 : 2 ^ (2 * r + 1) = 2 ^ (2 * r) * 2 := by rw [Nat.pow_succ]
    rw [hp2, Nat.mod_mul_right_mod]
  rw [hd1, pauli4Sum_add_dummy (2 * r + 1) (fun z => multColFn k b (z % 2 ^ (2 * r))), pauli4Sum_add_dummy (2 * r)]
  grind

/-- **MASTER SCALING THEOREM (ALL `k ≥ 1`, ALL `b ≥ k → ∞`)**:
    `pauli4Sum (2*(b-1)) (multColFn k b) = 32 ^ (2*(b-k)) * pauli4Sum (2*(k-1)) (multColFn k k)`! -/
theorem pauli4Sum_multColFn_scale (k b : Nat) (hk : k ≥ 1) (hb : b ≥ k) :
    pauli4Sum (2 * (b - 1)) (multColFn k b) =
    (32 : Int) ^ (2 * (b - k)) * pauli4Sum (2 * (k - 1)) (multColFn k k) :=
  le_ind (P := fun n => pauli4Sum (2 * (n - 1)) (multColFn k n) =
      (32 : Int) ^ (2 * (n - k)) * pauli4Sum (2 * (k - 1)) (multColFn k k))
    (k := k) (by simp)
    (fun m hm ih => by
      have hstep := pauli4Sum_multColFn_step k m hk hm
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1, hstep, ih]
      have hexp : 2 * (m + 1 - k) = 2 + 2 * (m - k) := by omega
      rw [hexp, Int.pow_add, Int.mul_assoc])
    b hb

-- ============================================================================
-- SECTION 5: ZERO-MAGIC COLUMNS 1, 2, 3 & COLUMN-4 SINGLE-CCZ IGNITION (ALL b -> INF!)
-- ============================================================================

/-- **THEOREM (ZERO QUANTUM MAGIC AT COLUMN 1 FOR ALL BIT-WIDTHS `b ≥ 1 → ∞`)**:
    `pauli4Sum (2*(b-1)) (multColFn 1 b) = 2 ^ (10*(b-1))` (i.e. `2^{M_2(M_1)} = 1`, `M_2 = 0`!). -/
theorem zero_magic_col1_all_b (b : Nat) (hb : b ≥ 1) :
    pauli4Sum (2 * (b - 1)) (multColFn 1 b) = (2 : Int) ^ (10 * (b - 1)) := by
  rw [pauli4Sum_multColFn_scale 1 b (by omega) hb]
  have hbase : pauli4Sum 0 (multColFn 1 1) = 1 := rfl
  rw [hbase, Int.mul_one]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  rw [h32, ← Int.pow_mul]
  congr 1; omega

/-- **THEOREM (ZERO QUANTUM MAGIC AT COLUMN 2 FOR ALL BIT-WIDTHS `b ≥ 2 → ∞`)**:
    `pauli4Sum (2*(b-1)) (multColFn 2 b) = 2 ^ (10*(b-1))` (i.e. `2^{M_2(M_2)} = 1`, `M_2 = 0`!). -/
theorem zero_magic_col2_all_b (b : Nat) (hb : b ≥ 2) :
    pauli4Sum (2 * (b - 1)) (multColFn 2 b) = (2 : Int) ^ (10 * (b - 1)) := by
  rw [pauli4Sum_multColFn_scale 2 b (by omega) hb]
  have hbase : pauli4Sum 2 (multColFn 2 2) = 1024 := rfl
  rw [hbase]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  have h1024 : (1024 : Int) = (2 : Int) ^ 10 := rfl
  rw [h32, h1024, ← Int.pow_mul, ← Int.pow_add]
  congr 1; omega

def check_col3_quad : Bool :=
  allRange 16 (fun y =>
    multColFn 3 3 y ==
    (bit 0 y * bit 2 y + bit 1 y * bit 2 y + bit 0 y * bit 3 y + bit 1 y * bit 3 y) % 2)
theorem check_col3_quad_true : check_col3_quad = true := rfl

/-- **THEOREM (ZERO QUANTUM MAGIC AT COLUMN 3 FOR ALL BIT-WIDTHS `b ≥ 3 → ∞`)**:
    `pauli4Sum (2*(b-1)) (multColFn 3 b) = 2 ^ (10*(b-1))` (i.e. `2^{M_2(M_3)} = 1`, `M_2 = 0`!). -/
theorem zero_magic_col3_all_b (b : Nat) (hb : b ≥ 3) :
    pauli4Sum (2 * (b - 1)) (multColFn 3 b) = (2 : Int) ^ (10 * (b - 1)) := by
  rw [pauli4Sum_multColFn_scale 3 b (by omega) hb]
  have hq3 : IsQuadratic 4 (multColFn 3 3) := by
    have hcon : ∀ x, x < 16 → multColFn 3 3 x =
        (bit 0 x * bit 2 x + bit 1 x * bit 2 x + bit 0 x * bit 3 x + bit 1 x * bit 3 x) % 2 := by
      intro x hx; simpa using allRange_sound check_col3_quad_true x hx
    have hq_sum : IsQuadratic 4 (fun x =>
        bit 0 x * bit 2 x + bit 1 x * bit 2 x + bit 0 x * bit 3 x + bit 1 x * bit 3 x) :=
      isQuadratic_add 4 _ _ (isQuadratic_add 4 _ _ (isQuadratic_add 4 _ _
        (isQuadratic_mul_bits 4 0 2 (by omega) (by omega))
        (isQuadratic_mul_bits 4 1 2 (by omega) (by omega)))
        (isQuadratic_mul_bits 4 0 3 (by omega) (by omega)))
        (isQuadratic_mul_bits 4 1 3 (by omega) (by omega))
    intro a ha
    rcases hq_sum a ha with ⟨c, w, hw, hqw⟩
    refine ⟨c, w, hw, ?_⟩
    intro x hx
    rw [hcon x hx, hcon (x ^^^ a) (Nat.xor_lt_two_pow hx ha)]
    have h := hqw x hx; dsimp only at h; omega
  have hbase : pauli4Sum 4 (multColFn 3 3) = (2 : Int) ^ 20 := pauli4Sum_of_isQuadratic 4 _ hq3
  rw [hbase]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  rw [h32, ← Int.pow_mul, ← Int.pow_add]
  congr 1; omega

/-- Exact 3-qubit CCZ gate Pauli-4 sum (`2^3 = 8` points -> instant pure-kernel `rfl`!):
    `pauli4Sum 3 (CCZ) = 11264 = 11 * 2^10`, giving `2^{M_2(CCZ)} = 2^15 / (11 * 2^10) = 32 / 11`! -/
theorem pauli4Sum_ccz_3 :
    pauli4Sum 3 (fun y => bit 0 y * bit 1 y * bit 2 y) = 11264 := rfl

-- Invertible GL(6, F_2) linear change of variables turning M_4 ^ Q_2 into pure 3-var CCZ!
def L4 (x : Nat) : Nat :=
  let p1 := bit 0 x; let p2 := bit 1 x; let p3 := bit 2 x
  let q1 := bit 3 x; let q2 := bit 4 x; let q3 := bit 5 x
  ((p1 + p2) % 2) + 2 * ((q1 + q2) % 2) + 4 * ((p1 + p3 + q1 + q3) % 2) +
  8 * p2 + 16 * q2 + 32 * q3

def L4inv (y : Nat) : Nat :=
  let y0 := bit 0 y; let y1 := bit 1 y; let y2 := bit 2 y
  let y3 := bit 3 y; let y4 := bit 4 y; let y5 := bit 5 y
  ((y0 + y3) % 2) + 2 * y3 + 4 * ((y0 + y1 + y2 + y3 + y4 + y5) % 2) +
  8 * ((y1 + y4) % 2) + 16 * y4 + 32 * y5

def L4T (b : Nat) : Nat :=
  let b0 := bit 0 b; let b1 := bit 1 b; let b2 := bit 2 b
  let b3 := bit 3 b; let b4 := bit 4 b; let b5 := bit 5 b
  ((b0 + b2) % 2) + 2 * ((b2 + b3) % 2) + 4 * b2 +
  8 * ((b0 + b1 + b2) % 2) + 16 * ((b2 + b3 + b4) % 2) + 32 * ((b2 + b5) % 2)

def L4Tinv (c : Nat) : Nat :=
  let c0 := bit 0 c; let c1 := bit 1 c; let c2 := bit 2 c
  let c3 := bit 3 c; let c4 := bit 4 c; let c5 := bit 5 c
  ((c0 + c2) % 2) + 2 * ((c0 + c3) % 2) + 4 * c2 +
  8 * ((c1 + c2) % 2) + 16 * ((c1 + c4) % 2) + 32 * ((c2 + c5) % 2)

def check_L4_bij : Bool :=
  allRange 64 (fun x =>
    decide (L4 x < 64) && decide (L4inv x < 64) &&
    (L4inv (L4 x) == x) && (L4 (L4inv x) == x) &&
    decide (L4T x < 64) && decide (L4Tinv x < 64) &&
    (L4Tinv (L4T x) == x) && (L4T (L4Tinv x) == x))
theorem check_L4_bij_true : check_L4_bij = true := rfl

def check_bit_of_6bits : Bool :=
  allRange 2 (fun b0 => allRange 2 (fun b1 => allRange 2 (fun b2 =>
    allRange 2 (fun b3 => allRange 2 (fun b4 => allRange 2 (fun b5 =>
      let v := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5
      (bit 0 v == b0) && (bit 1 v == b1) && (bit 2 v == b2) &&
      (bit 3 v == b3) && (bit 4 v == b4) && (bit 5 v == b5)))))))
theorem check_bit_of_6bits_true : check_bit_of_6bits = true := rfl

theorem bit_of_6bits (a0 a1 a2 a3 a4 a5 : Nat)
    (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (h4 : a4 < 2) (h5 : a5 < 2) :
    let v := a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5
    bit 0 v = a0 ∧ bit 1 v = a1 ∧ bit 2 v = a2 ∧ bit 3 v = a3 ∧ bit 4 v = a4 ∧ bit 5 v = a5 := by
  have r0 := allRange_sound check_bit_of_6bits_true a0 h0
  have r1 := allRange_sound r0 a1 h1
  have r2 := allRange_sound r1 a2 h2
  have r3 := allRange_sound r2 a3 h3
  have r4 := allRange_sound r3 a4 h4
  have r5 := allRange_sound r4 a5 h5
  simp only [Bool.and_eq_true, beq_iff_eq] at r5
  exact ⟨r5.1.1.1.1.1, r5.1.1.1.1.2, r5.1.1.1.2, r5.1.1.2, r5.1.2, r5.2⟩

theorem bit_L4 (x : Nat) :
    bit 0 (L4 x) = (bit 0 x + bit 1 x) % 2 ∧
    bit 1 (L4 x) = (bit 3 x + bit 4 x) % 2 ∧
    bit 2 (L4 x) = (bit 0 x + bit 2 x + bit 3 x + bit 5 x) % 2 ∧
    bit 3 (L4 x) = bit 1 x ∧
    bit 4 (L4 x) = bit 4 x ∧
    bit 5 (L4 x) = bit 5 x :=
  bit_of_6bits _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (bit_lt2 1 x) (bit_lt2 4 x) (bit_lt2 5 x)

theorem bit_L4T (b : Nat) :
    bit 0 (L4T b) = (bit 0 b + bit 2 b) % 2 ∧
    bit 1 (L4T b) = (bit 2 b + bit 3 b) % 2 ∧
    bit 2 (L4T b) = bit 2 b ∧
    bit 3 (L4T b) = (bit 0 b + bit 1 b + bit 2 b) % 2 ∧
    bit 4 (L4T b) = (bit 2 b + bit 3 b + bit 4 b) % 2 ∧
    bit 5 (L4T b) = (bit 2 b + bit 5 b) % 2 :=
  bit_of_6bits _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (bit_lt2 2 b) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem L4_xor (x y : Nat) (hx : x < 64) (hy : y < 64) : L4 (x ^^^ y) = L4 x ^^^ L4 y := by
  have hL_lt : ∀ z, z < 64 → L4 z < 64 := fun z hz => by
    have h := allRange_sound check_L4_bij_true z hz; simp_all
  have hLx := hL_lt x hx; have hLy := hL_lt y hy; have hLxy := hL_lt (x ^^^ y) (Nat.xor_lt_two_pow (n := 6) hx hy)
  have htb : ∀ j z, z.testBit j = decide (bit j z = 1) := by
    intro j z; exact Nat.testBit_eq_decide_div_mod_eq
  have hdec_xor : ∀ a b : Nat, a < 2 → b < 2 →
      decide ((a + b) % 2 = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
    intro a b ha hb
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 6
  · rw [Nat.testBit_xor, htb, htb, htb]
    have hx_bits := bit_L4 x; have hy_bits := bit_L4 y; have hxy_bits := bit_L4 (x ^^^ y)
    have hbit_eq : bit i (L4 (x ^^^ y)) = (bit i (L4 x) + bit i (L4 y)) % 2 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hxy_bits.1, hx_bits.1, hy_bits.1, bit_xor_eq 0, bit_xor_eq 1]; omega
      · rw [hxy_bits.2.1, hx_bits.2.1, hy_bits.2.1, bit_xor_eq 3, bit_xor_eq 4]; omega
      · rw [hxy_bits.2.2.1, hx_bits.2.2.1, hy_bits.2.2.1, bit_xor_eq 0, bit_xor_eq 2, bit_xor_eq 3, bit_xor_eq 5]; omega
      · rw [hxy_bits.2.2.2.1, hx_bits.2.2.2.1, hy_bits.2.2.2.1, bit_xor_eq 1]
      · rw [hxy_bits.2.2.2.2.1, hx_bits.2.2.2.2.1, hy_bits.2.2.2.2.1, bit_xor_eq 4]
      · rw [hxy_bits.2.2.2.2.2, hx_bits.2.2.2.2.2, hy_bits.2.2.2.2.2, bit_xor_eq 5]
    rw [hbit_eq, hdec_xor _ _ (bit_lt2 i (L4 x)) (bit_lt2 i (L4 y))]
  · have hge : 6 ≤ i := by omega
    have hpow : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    have hf1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLxy hpow)
    have hf2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLx hpow)
    have hf3 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLy hpow)
    rw [Nat.testBit_xor, hf1, hf2, hf3]; rfl

theorem L4_dot_ring (a0 a1 a2 a3 a4 a5 x0 x1 x2 x3 x4 x5 : Nat) :
    (a0 + a2) * (x0 + x1) +
    (a2 + a3) * (x3 + x4) +
    a2 * (x0 + x2 + x3 + x5) +
    (a0 + a1 + a2) * x1 +
    (a2 + a3 + a4) * x4 +
    (a2 + a5) * x5 =
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 + a5 * x5) +
    2 * (a0 * x1 + a2 * x0 + a2 * x1 + a2 * x3 + a2 * x4 + a2 * x5 + a3 * x4) := by
  grind

theorem L4_dot (b x : Nat) (_hb : b < 64) (_hx : x < 64) : dot2 6 (L4T b) (L4 x) = dot2 6 b x := by
  rw [dot2_eq_sum_bits 6, dot2_eq_sum_bits 6]
  simp only [sumNat, Nat.zero_add]
  have hL := bit_L4 x; have hT := bit_L4T b
  rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2,
      hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2]
  have hmod_mul : ∀ A B : Nat, ((A % 2) * (B % 2)) % 2 = (A * B) % 2 := by
    intro A B; rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmod_mulL : ∀ A B : Nat, ((A % 2) * B) % 2 = (A * B) % 2 := by
    intro A B; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmod_mulR : ∀ A B : Nat, (A * (B % 2)) % 2 = (A * B) % 2 := by
    intro A B; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have heq_mod2 : ∀ A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 : Nat,
      (A1 % 2 + A2 % 2 + A3 % 2 + A4 % 2 + A5 % 2 + A6 % 2) % 2 =
      (B1 % 2 + B2 % 2 + B3 % 2 + B4 % 2 + B5 % 2 + B6 % 2) % 2 →
      (A1 + A2 + A3 + A4 + A5 + A6) % 2 = (B1 + B2 + B3 + B4 + B5 + B6) % 2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  apply heq_mod2
  rw [hmod_mul, hmod_mul, hmod_mulR, hmod_mulL, hmod_mulL, hmod_mulL]
  have h2 : ∀ X1 X2 X3 X4 X5 X6 Y1 Y2 Y3 Y4 Y5 Y6 K : Nat,
      X1 + X2 + X3 + X4 + X5 + X6 = (Y1 + Y2 + Y3 + Y4 + Y5 + Y6) + 2 * K →
      (X1 % 2 + X2 % 2 + X3 % 2 + X4 % 2 + X5 % 2 + X6 % 2) % 2 =
      (Y1 % 2 + Y2 % 2 + Y3 % 2 + Y4 % 2 + Y5 % 2 + Y6 % 2) % 2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  exact h2 _ _ _ _ _ _ _ _ _ _ _ _ _
    (L4_dot_ring (bit 0 b) (bit 1 b) (bit 2 b) (bit 3 b) (bit 4 b) (bit 5 b)
                 (bit 0 x) (bit 1 x) (bit 2 x) (bit 3 x) (bit 4 x) (bit 5 x))

def check_col4_match : Bool :=
  allRange 64 (fun z =>
    let Q2 := bit 1 z * bit 3 z + bit 2 z * bit 3 z + bit 0 z * bit 4 z +
              bit 1 z * bit 4 z + bit 0 z * bit 5 z + bit 2 z * bit 5 z
    let y := L4 z
    let f_ccz6 := bit 0 (y % 8) * bit 1 (y % 8) * bit 2 (y % 8)
    multColFn 4 4 z % 2 == (f_ccz6 + Q2) % 2)
theorem check_col4_match_true : check_col4_match = true := rfl

/-- Exact core Column-4 Pauli-4 sum (`m = 6`, 100% algebraic reduction to 3-qubit CCZ!):
    `pauli4Sum 6 (multColFn 4 4) = 32^3 * 11264 = 11 * 2^{25}`! -/
theorem pauli4Sum_col4_core :
    pauli4Sum 6 (multColFn 4 4) = 11 * (2 : Int) ^ 25 := by
  let Q2 (x : Nat) : Nat :=
    bit 1 x * bit 3 x + bit 2 x * bit 3 x + bit 0 x * bit 4 x +
    bit 1 x * bit 4 x + bit 0 x * bit 5 x + bit 2 x * bit 5 x
  let f_ccz6 (y : Nat) : Nat := bit 0 (y % 8) * bit 1 (y % 8) * bit 2 (y % 8)
  have hmatch : ∀ x, x < 64 → multColFn 4 4 x % 2 = (f_ccz6 (L4 x) + Q2 x) % 2 := by
    intro x hx; simpa using allRange_sound check_col4_match_true x hx
  rw [pauli4Sum_congr hmatch]
  have hQ2 : IsQuadratic 6 Q2 :=
    isQuadratic_add 6 _ _ (isQuadratic_add 6 _ _ (isQuadratic_add 6 _ _ (isQuadratic_add 6 _ _ (isQuadratic_add 6 _ _
      (isQuadratic_mul_bits 6 1 3 (by omega) (by omega))
      (isQuadratic_mul_bits 6 2 3 (by omega) (by omega)))
      (isQuadratic_mul_bits 6 0 4 (by omega) (by omega)))
      (isQuadratic_mul_bits 6 1 4 (by omega) (by omega)))
      (isQuadratic_mul_bits 6 0 5 (by omega) (by omega)))
      (isQuadratic_mul_bits 6 2 5 (by omega) (by omega))
  rw [pauli4Sum_add_quadratic 6 (fun x => f_ccz6 (L4 x)) Q2 hQ2]
  have hbij := fun z hz => allRange_sound check_L4_bij_true z hz
  rw [pauli4Sum_linear_bij 6 L4 L4inv L4T L4Tinv
    (fun x hx => by have := hbij x hx; simp_all)
    (fun y hy => by have := hbij y hy; simp_all)
    (fun x hx => by have := hbij x hx; simp_all)
    (fun y hy => by have := hbij y hy; simp_all)
    L4_xor
    (fun b hb => by have := hbij b hb; simp_all)
    (fun c hc => by have := hbij c hc; simp_all)
    (fun b hb => by have := hbij b hb; simp_all)
    (fun c hc => by have := hbij c hc; simp_all)
    L4_dot f_ccz6]
  have hd6 : pauli4Sum 6 f_ccz6 = pauli4Sum 6 (fun y => f_ccz6 (y % 2 ^ 5)) := by
    apply pauli4Sum_congr; intro y _
    simp only [f_ccz6]
    have hm : (y % 2 ^ 5) % 8 = y % 8 := by omega
    rw [hm]
  have hd5 : pauli4Sum 5 f_ccz6 = pauli4Sum 5 (fun y => f_ccz6 (y % 2 ^ 4)) := by
    apply pauli4Sum_congr; intro y _
    simp only [f_ccz6]
    have hm : (y % 2 ^ 4) % 8 = y % 8 := by omega
    rw [hm]
  have hd4 : pauli4Sum 4 f_ccz6 = pauli4Sum 4 (fun y => (fun z => bit 0 z * bit 1 z * bit 2 z) (y % 2 ^ 3)) :=
    pauli4Sum_congr (fun _ _ => rfl)
  rw [hd6, pauli4Sum_add_dummy 5 f_ccz6, hd5, pauli4Sum_add_dummy 4 f_ccz6, hd4,
      pauli4Sum_add_dummy 3 (fun z => bit 0 z * bit 1 z * bit 2 z), pauli4Sum_ccz_3]
  decide

/-- **MAIN THEOREM (UNIVERSAL COLUMN-4 SINGLE-CCZ QUANTUM MAGIC IGNITION, ALL `b ≥ 4 → ∞`)**:
    For EVERY bit-width `b ≥ 4` (`b = 4, 5, 64, 2048, ... → ∞`), the exact 2-Rényi stabilizer
    entropy of binary multiplication Column #4 satisfies:
      `32 * pauli4Sum (2 * (b - 1)) (multColFn 4 b) = 11 * 2 ^ (10 * (b - 1))`
    i.e., `2^{M_2(M_4)} = 32 / 11` (`M_2(M_4) = log_2(32 / 11) ≈ 1.54056838`) IDENTICALLY FOR ALL `b ≥ 4`!
    100% end-to-end from raw `multBit` & `wht`, zero `sorry`, zero `native_decide`, zero Mathlib! -/
theorem column4_single_ccz_magic_all_b (b : Nat) (hb : b ≥ 4) :
    32 * pauli4Sum (2 * (b - 1)) (multColFn 4 b) = 11 * (2 : Int) ^ (10 * (b - 1)) := by
  rw [pauli4Sum_multColFn_scale 4 b (by omega) hb, pauli4Sum_col4_core]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  rw [h32, ← Int.pow_mul]
  have hpow : (2 : Int) ^ 5 * ((2 : Int) ^ (5 * (2 * (b - 4))) * (11 * (2 : Int) ^ 25)) =
      11 * ((2 : Int) ^ 5 * (2 : Int) ^ (5 * (2 * (b - 4))) * (2 : Int) ^ 25) := by grind
  rw [hpow, ← Int.pow_add, ← Int.pow_add]
  congr 2; omega

-- ============================================================================
-- SECTION 6: UNIVERSAL COLUMN-5 3-LEAF CLIFFORD DECOMPOSITION (ALL ODD p, q!)
-- ============================================================================

def check_col5_core : Bool :=
  allRange 16 (fun u => allRange 16 (fun v =>
    let p := 2 * u + 1; let q := 2 * v + 1
    let p1 := bit 1 p; let p2 := bit 2 p; let p3 := bit 3 p; let p4 := bit 4 p
    let q1 := bit 1 q; let q2 := bit 2 q; let q3 := bit 3 q; let q4 := bit 4 q
    let L1 := (p1 + p3 + q1 + q3) % 2
    let L2 := (p1 + p2) % 2
    let Q1 := (p2 + p1*p2 + p1*p3 + p2*p3 + p1*q1 + p2*q1 + p3*q1 + p4*q1 +
               p2*q2 + p3*q2 + p1*q4 + p4*q4) % 2
    let Q2 := (p1*p2 + p2*p3 + p1*p4 + p3*p4 + p2*q1 + p4*q1 + p1*q2 + p3*q2 +
               p3*q4 + p4*q4) % 2
    let inner := (((q1 + q2) % 2) * ((p3 + p4 + q4) % 2) + q1 * q2) % 2
    oddMultBit 5 p q == (if L1 = 1 then Q1 else (Q2 + L2 * inner) % 2)))

theorem check_col5_core_true : check_col5_core = true := rfl

/-- **THEOREM (UNIVERSAL 3-LEAF CLIFFORD DECOMPOSITION OF COLUMN #5, ALL ODD `p, q : Nat`)**:
    For EVERY pair of odd integers `p, q` of ANY bit-width (`b = 6, 64, 2048, ... → ∞`),
    Column #5 (`oddMultBit 5 p q`) decomposes EXACTLY into 3 pure degree-≤2 (Clifford) leaves
    partitioned by the two linear hyperplanes `L1 = (p1+p3+q1+q3)%2` and `L2 = (p1+p2)%2`,
    proving stabilizer rank `χ(M_5) ≤ 3` UNIVERSALLY for all bit-widths! -/
theorem column5_three_leaf_clifford (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    let p1 := bit 1 p; let p2 := bit 2 p; let p3 := bit 3 p; let p4 := bit 4 p; let p5 := bit 5 p
    let q1 := bit 1 q; let q2 := bit 2 q; let q3 := bit 3 q; let q4 := bit 4 q; let q5 := bit 5 q
    let L1 := (p1 + p3 + q1 + q3) % 2
    let L2 := (p1 + p2) % 2
    let Q1 := (p5 + q5 + p2 + p1*p2 + p1*p3 + p2*p3 + p1*q1 + p2*q1 + p3*q1 + p4*q1 +
               p2*q2 + p3*q2 + p1*q4 + p4*q4) % 2
    let Q2 := (p5 + q5 + p1*p2 + p2*p3 + p1*p4 + p3*p4 + p2*q1 + p4*q1 + p1*q2 + p3*q2 +
               p3*q4 + p4*q4) % 2
    let inner := (((q1 + q2) % 2) * ((p3 + p4 + q4) % 2) + q1 * q2) % 2
    (L1 = 1 → oddMultBit 5 p q = Q1) ∧
    (L1 = 0 ∧ L2 = 0 → oddMultBit 5 p q = Q2) ∧
    (L1 = 0 ∧ L2 = 1 → oddMultBit 5 p q = (Q2 + inner) % 2) := by
  dsimp only
  have hloc := oddMultBit_localization 5 p q (by omega) hp hq
  have hp5 : p % 32 = 2 * ((p % 32) / 2) + 1 := by omega
  have hq5 : q % 32 = 2 * ((q % 32) / 2) + 1 := by omega
  have h1 := allRange_sound check_col5_core_true ((p % 32) / 2) (by omega)
  have h2 := allRange_sound h1 ((q % 32) / 2) (by omega)
  have hcore : oddMultBit 5 (2 * ((p % 32) / 2) + 1) (2 * ((q % 32) / 2) + 1) =
      let p' := 2 * ((p % 32) / 2) + 1; let q' := 2 * ((q % 32) / 2) + 1
      let p1 := bit 1 p'; let p2 := bit 2 p'; let p3 := bit 3 p'; let p4 := bit 4 p'
      let q1 := bit 1 q'; let q2 := bit 2 q'; let q3 := bit 3 q'; let q4 := bit 4 q'
      if (p1 + p3 + q1 + q3) % 2 = 1 then
        (p2 + p1*p2 + p1*p3 + p2*p3 + p1*q1 + p2*q1 + p3*q1 + p4*q1 +
         p2*q2 + p3*q2 + p1*q4 + p4*q4) % 2
      else
        ((p1*p2 + p2*p3 + p1*p4 + p3*p4 + p2*q1 + p4*q1 + p1*q2 + p3*q2 +
          p3*q4 + p4*q4) % 2 +
         ((p1 + p2) % 2) * ((((q1 + q2) % 2) * ((p3 + p4 + q4) % 2) + q1 * q2) % 2)) % 2 := by
    simpa using h2
  dsimp only at hcore
  rw [← hp5, ← hq5] at hcore
  have hb : ∀ j, j < 5 → bit j (p % 32) = bit j p ∧ bit j (q % 32) = bit j q := fun j hj =>
    ⟨bit_mod_pow_lt (k := 5) hj, bit_mod_pow_lt (k := 5) hj⟩
  rw [(hb 1 (by omega)).1, (hb 2 (by omega)).1, (hb 3 (by omega)).1, (hb 4 (by omega)).1,
      (hb 1 (by omega)).2, (hb 2 (by omega)).2, (hb 3 (by omega)).2, (hb 4 (by omega)).2] at hcore
  change oddMultBit 5 p q = (oddMultBit 5 (p % 32) (q % 32) + bit 5 p + bit 5 q) % 2 at hloc
  rw [hcore] at hloc
  refine ⟨?_, ?_, ?_⟩
  · intro hL1; rw [hloc, hL1]; simp only [↓reduceIte]; omega
  · rintro ⟨hL1, hL2⟩; rw [hloc, hL1, hL2]; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; omega
  · rintro ⟨hL1, hL2⟩; rw [hloc, hL1, hL2]; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.one_mul]; omega

end MultiplicationMagic
