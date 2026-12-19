import MultiplicationMagic.Basic
import MultiplicationMagic.Column4Ignition
import MultiplicationMagic.GowersU3
import MultiplicationMagic.AdditionCarry

/-!
# Exact Closed-Form 2-Rényi Stabilizer Entropy of the Transition Column `T_m`
# via Self-Duality of the Reed-Muller Code `RM(1, 3)`

For every congruence family `(2^m x + 1)(2^m y + 1)` (`m ≥ 2`), the first column where
the cross term `2^{2m} x y` enters is the **transition column** `k = 2m + 1`:
  `transCoreFn m (x, y) := bit (2m + 1) ((2^m x + 1)(2^m y + 1))`  on `2(m + 1)` qubits.

After removing the 1 top-bit Clifford dummy qubit `U` and a quadratic phase, it reduces to
the `(2m + 1)`-qubit function:
  `transRedFn m (S, u, v) := (S * (u_0 v_0 + c_m(u, v)) + u_0 v_0 * c_m(u, v)) % 2`.

## Main Theorems (Zero Mathlib, Zero `sorry`, Pure Kernel)

1. **`pauli4Sum_transCoreFn_eq_32_transRedFn` (`∀ m ≥ 2`):**
   `pauli4Sum (2 * (m + 1)) (transCoreFn m) = 32 * pauli4Sum (2 * m + 1) (transRedFn m)`.

2. **`carrySubSum_spectral` (General Reed-Muller `RM(1, 3)` Carry-Transfer Diagonalization):**
   On any 3-cube of `r`-bit addends with arbitrary fixed carry-in mask `C < 256` and
   subset mask `J < 256`, the MSB-splitting transfer operator `P_fast` acts by summation
   over the `[8, 4, 4]` self-dual extended Hamming / Reed-Muller code `RM(1, 3)` and is
   completely diagonalizable over `ℤ[1/105]` with exact eigenvalues `{256, 128, 64, 32, 16}`
   (normalized `{1, 1/2, 1/4, 1/8, 1/16}`). Consequently, ANY single-carry Boolean function
   coupled to an `m`-bit ripple carry has `2^{-M_2}` exponentially saturating to a rational limit.

3. **`transition_column_pauli4_exact` (`∀ m ≥ 1`):**
   `5 * pauli4Sum (2 * m + 1) (transRedFn m) =`
     `(11 * 2^(4*m) + 210 * 2^(2*m) + 660 * 2^m + 224) * 2^(6*m)`,
   i.e., `2^{-M_2(T_m)} = 11/160 + (21/16)*4^{-m} + (33/8)*8^{-m} + (7/5)*16^{-m}` and
   `lim_{m → ∞} M_2(T_m) = log_2(160/11) = M_2(CCZ) + log_2 5`.

4. **`transition_column_m3_256_25` & `transition_column_D_odd` (`∀ m ≥ 4`):**
   Explains the `m = 3` (`1 mod 8`, `k = 7`) numerator cancellation `2^{M_2} = 256/25`
   (`v_2(N_odd) = 23`), and proves for ALL `m ≥ 4` that the reduced denominator `D_m^{trans}`
   is strictly odd with `v_2(N_odd(transRedFn m)) = 4*m + 3`.
-/

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 0: TINY ARITHMETIC & DEPTH-16 FINITE-CHECK HELPERS
-- ============================================================================

private theorem lt2 {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega
private theorem lt4 {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
private theorem lt8 {n : Nat} (h : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega

private def all8 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

private theorem of_all8 {p : Nat → Bool} (h : all8 p = true) : ∀ n, n < 8 → p n = true := by
  intro n hn; unfold all8 at h; simp only [Bool.and_eq_true] at h
  rcases lt8 hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private def all16 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 &&
  p 8 && p 9 && p 10 && p 11 && p 12 && p 13 && p 14 && p 15

private theorem of_all16 {p : Nat → Bool} (h : all16 p = true) : ∀ n, n < 16 → p n = true := by
  intro n hn; unfold all16 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private def all256 (p : Nat → Bool) : Bool :=
  all16 (fun hi => all16 (fun lo => p (16 * hi + lo)))

private theorem of_all256 {p : Nat → Bool} (h : all256 p = true) : ∀ n, n < 256 → p n = true := by
  intro n hn
  have hhi := of_all16 h (n / 16) (by omega)
  have hlo := of_all16 hhi (n % 16) (by omega)
  rwa [show 16 * (n / 16) + n % 16 = n by omega] at hlo

private theorem sumInt_add_split (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih => rw [Nat.add_succ, sumInt_succ, sumInt_succ, ih, Int.add_assoc]

private theorem sumInt_scale_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumInt N (fun i => c * f i) = c * sumInt N f := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

private theorem sumInt_add_fn (N : Nat) (f g : Nat → Int) :
    sumInt N (fun i => f i + g i) = sumInt N f + sumInt N g := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]; omega

private theorem bit_mod_two_pow_local {j p n : Nat} (hjp : j < p) :
    bit j (n % 2 ^ p) = bit j n := by
  have hp : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (p - j) = 2 * 2 ^ (p - j - 1) := by
    have hsub : p - j = (p - j - 1) + 1 := by omega
    conv => lhs; rw [hsub]
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : n = n % 2 ^ p + 2 ^ p * (n / 2 ^ p) := by have := Nat.div_add_mod n (2 ^ p); omega
  conv => rhs; rw [h1, Nat.add_comm (n % 2 ^ p)]
  rw [bit_eq_div_mod, bit_eq_div_mod, hp, Nat.mul_assoc,
      Nat.mul_add_div (Nat.two_pow_pos j), hp1, Nat.mul_assoc, Nat.mul_add_mod]

/-- The `(2m + 1)`-th bit of `(2^m x + 1)(2^m y + 1)` on `2(m + 1)` qubits (`x, y < 2^(m+1)`). -/
def transCoreFn (m z : Nat) : Nat :=
  let u := z % 2 ^ (m + 1)
  let v := z / 2 ^ (m + 1)
  bit (2 * m + 1) ((2 ^ m * u + 1) * (2 ^ m * v + 1))

/-- The reduced `(2m + 1)`-qubit transition function:
    `S * (u_0 v_0 + c_m(u, v)) + u_0 v_0 * c_m(u, v) (mod 2)`. -/
def transRedFn (m z : Nat) : Nat :=
  let z_lo := z % 2 ^ (2 * m)
  let S := z / 2 ^ (2 * m)
  let u := z_lo % 2 ^ m
  let v := z_lo / 2 ^ m
  let c := addCarryFn m z_lo
  let uv := (u % 2) * (v % 2)
  (S * (uv + c) + uv * c) % 2

-- ============================================================================
-- SECTION 1: TOP-BIT CLIFFORD REDUCTION (`transCoreFn m → transRedFn m`, ALL `m ≥ 2`)
-- ============================================================================

private theorem bit_add_mul_two_pow_lt {a b p j : Nat} (_ha : a < 2 ^ p) (hj : j < p) :
    bit j (a + 2 ^ p * b) = bit j a := by
  have hp : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (p - j) = 2 * 2 ^ (p - j - 1) := by
    have hsub : p - j = (p - j - 1) + 1 := by omega
    conv => lhs; rw [hsub]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [bit_eq_div_mod, bit_eq_div_mod, hp, Nat.mul_assoc, Nat.add_comm a,
      Nat.mul_add_div (Nat.two_pow_pos j), hp1, Nat.mul_assoc, Nat.mul_add_mod]

private theorem bit_add_mul_two_pow_ge {a b p j : Nat} (ha : a < 2 ^ p) (hj : p ≤ j) :
    bit j (a + 2 ^ p * b) = bit (j - p) b := by
  have hp : 2 ^ j = 2 ^ p * 2 ^ (j - p) := by rw [← Nat.pow_add]; congr 1; omega
  rw [bit_eq_div_mod, bit_eq_div_mod, hp, ← Nat.div_div_eq_div_mul,
      Nat.add_comm a, Nat.mul_add_div (Nat.two_pow_pos p), Nat.div_eq_of_lt ha, Nat.add_zero]

/-- **TOP-BIT REDUCTION FOR THE TRANSITION COLUMN (`ALL m ≥ 2`)**:
    `pauli4Sum (2 * (m + 1)) (transCoreFn m) = 32 * pauli4Sum (2 * m + 1) (transRedFn m)`. -/
theorem pauli4Sum_transCoreFn_eq_32_transRedFn (m : Nat) (hm : m ≥ 2) :
    pauli4Sum (2 * (m + 1)) (transCoreFn m) = 32 * pauli4Sum (2 * m + 1) (transRedFn m) := by
  have hp := packMSB_props m
  have hc := cnotSU_props m
  rw [← pauli4Sum_affine_bij (2 * (m + 1)) (unpackMSB m) (packMSB m) 0 (Nat.two_pow_pos _)
        hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hp.2.2.2.2]
  simp only [Nat.xor_zero]
  rw [← pauli4Sum_affine_bij (2 * (m + 1)) (cnotSU m) (cnotSUInv m) 0 (Nat.two_pow_pos _)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2]
  simp only [Nat.xor_zero]
  have hpow2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hpow4 : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, Nat.pow_add]
  have hpowm : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
  have hpt : ∀ w, w < 2 ^ (2 * (m + 1)) →
      transCoreFn m (unpackMSB m (cnotSU m w)) % 2 =
      (transRedFn m (w % 2 ^ (2 * m + 1)) +
        (bit 1 w * bit m w + bit 0 w * bit (m + 1) w +
         bit (2 * m + 1) w + bit (2 * m) w * bit (2 * m + 1) w)) % 2 := by
    intro w hw
    let z_lo := w % 2 ^ (2 * m)
    let q := w / 2 ^ (2 * m)
    have hz_lo : z_lo < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hq : q < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    let u_lo := z_lo % 2 ^ m
    let v_lo := z_lo / 2 ^ m
    have hu_lo : u_lo < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv_lo : v_lo < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpow2m]; exact hz_lo)
    let S := q % 2
    let U := q / 2
    let X := U
    let Y := U ^^^ S
    have hS : S < 2 := Nat.mod_lt _ (by decide)
    have hU : U < 2 := by dsimp only [U]; omega
    have hX : X < 2 := hU
    have hY : Y < 2 := by rcases lt4 hq with h | h | h | h <;> simp [Y, U, S, h]
    have hw_eq : w = z_lo + 2 ^ (2 * m) * q := by
      dsimp only [z_lo, q]; have := Nat.div_add_mod w (2 ^ (2 * m)); omega
    have hz_eq : z_lo = u_lo + 2 ^ m * v_lo := by
      dsimp only [u_lo, v_lo]; have := Nat.div_add_mod z_lo (2 ^ m); omega
    have hb0 : bit 0 w = u_lo % 2 := by
      rw [hw_eq, bit_add_mul_two_pow_lt hz_lo (by omega), hz_eq,
          bit_add_mul_two_pow_lt hu_lo (by omega), bit_eq_div_mod]; simp
    have hb1 : bit 1 w = (u_lo / 2) % 2 := by
      rw [hw_eq, bit_add_mul_two_pow_lt hz_lo (by omega), hz_eq,
          bit_add_mul_two_pow_lt hu_lo (by omega), bit_eq_div_mod]
    have hbm : bit m w = v_lo % 2 := by
      rw [hw_eq, bit_add_mul_two_pow_lt hz_lo (by omega), hz_eq,
          bit_add_mul_two_pow_ge hu_lo (by omega), Nat.sub_self, bit_eq_div_mod]; simp
    have hbm1 : bit (m + 1) w = (v_lo / 2) % 2 := by
      rw [hw_eq, bit_add_mul_two_pow_lt hz_lo (by omega), hz_eq,
          bit_add_mul_two_pow_ge hu_lo (by omega), show m + 1 - m = 1 by omega, bit_eq_div_mod]
    have hb2m : bit (2 * m) w = S := by rw [bit_eq_div_mod]
    have hb2m1 : bit (2 * m + 1) w = U := by
      rw [bit_eq_div_mod, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mod_eq_of_lt hU
    have hmod2m1 : w % 2 ^ (2 * m + 1) = z_lo + 2 ^ (2 * m) * S := by
      have h2m1 : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [Nat.pow_succ]
      have hlt : z_lo + 2 ^ (2 * m) * S < 2 ^ (2 * m + 1) := by
        rw [h2m1]; rcases lt2 hS with h | h <;> rw [h] <;> omega
      have hw2 : w = 2 ^ (2 * m + 1) * U + (z_lo + 2 ^ (2 * m) * S) := by
        rw [h2m1]; have : q = 2 * U + S := by dsimp only [U, S]; omega
        calc w = z_lo + 2 ^ (2 * m) * (2 * U + S) := by rw [← this, hw_eq]
          _ = 2 ^ (2 * m) * 2 * U + (z_lo + 2 ^ (2 * m) * S) := by grind
      rw [hw2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hred_eq : transRedFn m (w % 2 ^ (2 * m + 1)) =
        (S * ((u_lo % 2) * (v_lo % 2) + addCarryFn m z_lo) +
          (u_lo % 2) * (v_lo % 2) * addCarryFn m z_lo) % 2 := by
      unfold transRedFn; simp only [hmod2m1]
      have hd : (z_lo + 2 ^ (2 * m) * S) / 2 ^ (2 * m) = S := by
        rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz_lo, Nat.add_zero]
      have hm' : (z_lo + 2 ^ (2 * m) * S) % 2 ^ (2 * m) = z_lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz_lo]
      simp only [hd, hm']; rfl
    have hcnot_eq : cnotSU m w = z_lo + 2 ^ (2 * m) * (X + 2 * Y) := rfl
    have hXY_mod : (z_lo + 2 ^ (2 * m) * (X + 2 * Y)) % 2 ^ (2 * m) = z_lo := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz_lo]
    have hXY_div : (z_lo + 2 ^ (2 * m) * (X + 2 * Y)) / 2 ^ (2 * m) = X + 2 * Y := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz_lo, Nat.add_zero]
    have hunp_eq : unpackMSB m (cnotSU m w) = (u_lo + 2 ^ m * X) + 2 ^ (m + 1) * (v_lo + 2 ^ m * Y) := by
      unfold unpackMSB; simp only [hcnot_eq, hXY_mod, hXY_div]
      have h1 : (X + 2 * Y) % 2 = X := by omega
      have h2 : (X + 2 * Y) / 2 = Y := by omega
      rw [h1, h2]
    have hu_lt : u_lo + 2 ^ m * X < 2 ^ (m + 1) := by
      rw [hpowm]; rcases lt2 hX with h | h <;> rw [h] <;> omega
    have hcore_eq : transCoreFn m (unpackMSB m (cnotSU m w)) =
        bit (2 * m + 1) ((2 ^ m * (u_lo + 2 ^ m * X) + 1) * (2 ^ m * (v_lo + 2 ^ m * Y) + 1)) := by
      unfold transCoreFn; simp only [hunp_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt,
          Nat.add_comm (u_lo + 2 ^ m * X), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt]
      simp only [Nat.add_zero]
    rw [hcore_eq, hred_eq, hb0, hb1, hbm, hbm1, hb2m, hb2m1]
    have h3m : 2 ^ m * 2 ^ (2 * m) = 2 ^ (2 * m + 2) * 2 ^ (m - 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4m : 2 ^ (2 * m) * 2 ^ (2 * m) = 2 ^ (2 * m + 2) * 2 ^ (2 * m - 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hexp : (2 ^ m * (u_lo + 2 ^ m * X) + 1) * (2 ^ m * (v_lo + 2 ^ m * Y) + 1) =
        (1 + 2 ^ m * (u_lo + v_lo) + 2 ^ (2 * m) * (u_lo * v_lo + X + Y)) +
        2 ^ (2 * m + 2) * (2 ^ (m - 2) * (X * v_lo + Y * u_lo) + 2 ^ (2 * m - 2) * (X * Y)) := by
      have h1 : 2 ^ m * (u_lo + 2 ^ m * X) + 1 = 1 + 2 ^ m * u_lo + 2 ^ (2 * m) * X := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow2m]; grind
      have h2 : 2 ^ m * (v_lo + 2 ^ m * Y) + 1 = 1 + 2 ^ m * v_lo + 2 ^ (2 * m) * Y := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow2m]; grind
      rw [h1, h2]
      calc (1 + 2 ^ m * u_lo + 2 ^ (2 * m) * X) * (1 + 2 ^ m * v_lo + 2 ^ (2 * m) * Y)
          = 1 + 2 ^ m * (u_lo + v_lo) + (2 ^ m * 2 ^ m) * (u_lo * v_lo) + 2 ^ (2 * m) * (X + Y) +
            (2 ^ m * 2 ^ (2 * m)) * (X * v_lo + Y * u_lo) + (2 ^ (2 * m) * 2 ^ (2 * m)) * (X * Y) := by grind
        _ = (1 + 2 ^ m * (u_lo + v_lo) + 2 ^ (2 * m) * (u_lo * v_lo + X + Y)) +
            2 ^ (2 * m + 2) * (2 ^ (m - 2) * (X * v_lo + Y * u_lo) + 2 ^ (2 * m - 2) * (X * Y)) := by
              rw [← hpow2m, h3m, h4m]; grind
    have hdrop : bit (2 * m + 1) ((2 ^ m * (u_lo + 2 ^ m * X) + 1) * (2 ^ m * (v_lo + 2 ^ m * Y) + 1)) =
        bit (2 * m + 1) (1 + 2 ^ m * (u_lo + v_lo) + 2 ^ (2 * m) * (u_lo * v_lo + X + Y)) := by
      rw [← bit_mod_two_pow_local (j := 2 * m + 1) (p := 2 * m + 2) (by omega)]
      conv => rhs; rw [← bit_mod_two_pow_local (j := 2 * m + 1) (p := 2 * m + 2) (by omega)]
      rw [hexp, Nat.add_mul_mod_self_left]
    rw [hdrop]
    let c := addCarryFn m z_lo
    let s := (u_lo + v_lo) % 2 ^ m
    have hc_def : c = if u_lo + v_lo ≥ 2 ^ m then 1 else 0 := rfl
    have hc_lt : c < 2 := by rw [hc_def]; split <;> omega
    have huv_split : u_lo + v_lo = s + 2 ^ m * c := by
      dsimp only [s]; rw [hc_def]; split
      · have h1 : u_lo + v_lo < 2 ^ m + 2 ^ m := by omega
        have h2 : (u_lo + v_lo) / 2 ^ m = 1 := by
          have hge : 1 ≤ (u_lo + v_lo) / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by omega)
          have hlt : (u_lo + v_lo) / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hdm := Nat.div_add_mod (u_lo + v_lo) (2 ^ m); rw [h2] at hdm; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hs_lt : s < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlow_lt : 1 + 2 ^ m * s < 2 ^ (2 * m) := by
      have h1 : s + 1 ≤ 2 ^ m := hs_lt
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.mul_add, Nat.mul_one, ← hpow2m] at h2
      have h2m_ge : 2 ^ m ≥ 2 := by
        have : m = (m - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; have := Nat.two_pow_pos (m - 1); omega
      omega
    have hrearr : 1 + 2 ^ m * (u_lo + v_lo) + 2 ^ (2 * m) * (u_lo * v_lo + X + Y) =
        (1 + 2 ^ m * s) + 2 ^ (2 * m) * (c + u_lo * v_lo + (X + Y)) := by
      rw [huv_split, Nat.mul_add, ← Nat.mul_assoc, ← hpow2m]; grind
    rw [hrearr, bit_add_mul_two_pow_ge hlow_lt (by omega), show 2 * m + 1 - 2 * m = 1 by omega]
    have huv_mul : u_lo * v_lo = (u_lo % 2) * (v_lo % 2) +
        2 * ((u_lo / 2) * (v_lo % 2) + (v_lo / 2) * (u_lo % 2) + 2 * ((u_lo / 2) * (v_lo / 2))) := by
      have hu1 : u_lo = u_lo % 2 + 2 * (u_lo / 2) := by omega
      have hv1 : v_lo = v_lo % 2 + 2 * (v_lo / 2) := by omega
      conv => lhs; rw [hu1, hv1]
      grind
    have hXY_eq : X + Y = S + 2 * ((U + U * S) % 2) := by
      rcases lt4 hq with h | h | h | h <;> simp [X, Y, U, S, h]
    rw [huv_mul, hXY_eq, bit_eq_div_mod]
    have hdiv2 : (c + ((u_lo % 2) * (v_lo % 2) +
        2 * ((u_lo / 2) * (v_lo % 2) + (v_lo / 2) * (u_lo % 2) + 2 * ((u_lo / 2) * (v_lo / 2)))) +
        (S + 2 * ((U + U * S) % 2))) / 2 ^ 1 =
        (c + (u_lo % 2) * (v_lo % 2) + S) / 2 +
        ((u_lo / 2) * (v_lo % 2) + (v_lo / 2) * (u_lo % 2) + 2 * ((u_lo / 2) * (v_lo / 2)) + (U + U * S) % 2) := by
      simp only [Nat.pow_one]; omega
    rw [hdiv2]
    have hq_mod : ((u_lo / 2) * (v_lo % 2) + (v_lo / 2) * (u_lo % 2) + 2 * ((u_lo / 2) * (v_lo / 2))) % 2 =
        ((u_lo / 2) % 2 * (v_lo % 2) + (u_lo % 2) * ((v_lo / 2) % 2)) % 2 := by
      have ha : (u_lo / 2) * (v_lo % 2) % 2 = ((u_lo / 2) % 2 * (v_lo % 2)) % 2 := by
        rw [Nat.mul_mod, Nat.mod_mod]
      have hb : (v_lo / 2) * (u_lo % 2) % 2 = ((u_lo % 2) * ((v_lo / 2) % 2)) % 2 := by
        rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod]
      omega
    have huv_lt : (u_lo % 2) * (v_lo % 2) < 2 := by
      rcases lt2 (Nat.mod_lt u_lo (by decide)) with h1 | h1 <;>
      rcases lt2 (Nat.mod_lt v_lo (by decide)) with h2 | h2 <;> simp [h1, h2]
    have hmaj : (c + (u_lo % 2) * (v_lo % 2) + S) / 2 % 2 =
        (S * ((u_lo % 2) * (v_lo % 2) + c) + (u_lo % 2) * (v_lo % 2) * c) % 2 := by
      rcases lt2 hc_lt with h1 | h1 <;>
      rcases lt2 huv_lt with h2 | h2 <;>
      rcases lt2 hS with h3 | h3 <;> simp [h1, h2, h3]
    dsimp only [c] at hmaj ⊢
    rw [Nat.mul_comm S U]
    omega
  rw [pauli4Sum_congr hpt]
  have hq : IsQuadratic (2 * (m + 1)) (fun w =>
      bit 1 w * bit m w + bit 0 w * bit (m + 1) w +
      bit (2 * m + 1) w + bit (2 * m) w * bit (2 * m + 1) w) :=
    isQuadratic_add (2 * (m + 1)) _ _
      (isQuadratic_add (2 * (m + 1)) _ _
        (isQuadratic_add (2 * (m + 1)) _ _
          (isQuadratic_bit_mul (2 * (m + 1)) 1 m (by omega) (by omega))
          (isQuadratic_bit_mul (2 * (m + 1)) 0 (m + 1) (by omega) (by omega)))
        (isQuadratic_bit (2 * (m + 1)) (2 * m + 1) (by omega)))
      (isQuadratic_bit_mul (2 * (m + 1)) (2 * m) (2 * m + 1) (by omega) (by omega))
  rw [pauli4Sum_add_quadratic (2 * (m + 1)) _ _ hq]
  have hm2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [hm2, pauli4Sum_add_dummy (2 * m + 1) (transRedFn m)]

-- ============================================================================
-- SECTION 2: REED-MULLER `RM(1, 3)` CARRY-PROPAGATION OPERATOR & DIAGONALIZATION
-- ============================================================================

/-- The `c`-th codeword (`c < 16`) of the `[8, 4, 4]` extended Hamming / Reed-Muller code
    `RM(1, 3)` inside `0..255`. -/
def rmCode (c : Nat) : Nat :=
  match c with
  | 0 => 0 | 1 => 255 | 2 => 170 | 3 => 85 | 4 => 204 | 5 => 51 | 6 => 102 | 7 => 153
  | 8 => 240 | 9 => 15 | 10 => 90 | 11 => 165 | 12 => 60 | 13 => 195 | 14 => 150 | 15 => 105
  | _ => 0

/-- Fast membership test for the 16-element self-dual code `RM(1, 3)`. -/
def isRM13 (K : Nat) : Bool :=
  match K with
  | 0 | 15 | 51 | 60 | 85 | 90 | 102 | 105 | 150 | 153 | 165 | 170 | 195 | 204 | 240 | 255 => true
  | _ => false

/-- Popcount of a 4-bit nibble. -/
private def pop4 (n : Nat) : Nat :=
  match n with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

/-- Popcount of the low 8 bits of `x`. -/
def pop8 (x : Nat) : Nat :=
  pop4 (x % 16) + pop4 ((x / 16) % 16)

/-- Parity sign `(-1)^{pop8 x}`. -/
def signPar8 (x : Nat) : Int :=
  if pop8 x % 2 = 0 then 1 else -1

private theorem rmCode_lt (d : Nat) (hd : d < 16) : rmCode d < 256 := by
  have h := of_all16 (p := fun c => decide (rmCode c < 256)) (by decide) d hd
  exact of_decide_eq_true h

/-- **SELF-DUALITY OF `RM(1, 3)`**: character sum over all 16 codewords equals `16 · 1[K ∈ RM(1,3)]`. -/
private theorem rmCode_self_dual (K : Nat) (hK : K < 256) :
    sumInt 16 (fun c => signPar8 (K &&& rmCode c)) = if isRM13 K then 16 else 0 := by
  have h := of_all256 (p := fun k => decide (sumInt 16 (fun c => signPar8 (k &&& rmCode c)) = if isRM13 k then 16 else 0)) (by decide) K hK
  exact of_decide_eq_true h

/-- The exact 256-state MSB carry-propagation operator `P_fast` in Reed-Muller form. -/
def P_fast (v : Nat → Int) (J : Nat) : Int :=
  16 * sumInt 16 (fun d =>
    if isRM13 (J &&& (255 ^^^ rmCode d)) then v (J &&& rmCode d) else 0)

/-- Diagonal multiplicity of `P_fast` at subset `J`. -/
def diagCnt (J : Nat) : Nat :=
  (List.range 16).foldl (fun acc d =>
    if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then acc + 1 else acc) 0

/-- Strict off-diagonal sum of `v(J ∩ rmCode d)` over `RM(1, 3)`. -/
def offSum (v : Nat → Int) (J : Nat) : Int :=
  sumInt 16 (fun d =>
    if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J) then v (J &&& rmCode d) else 0)

/-- Sum of `v` over the 14 weight-4 codewords of `RM(1, 3)` (`d = 2..15`). -/
def w4Sum (v : Nat → Int) : Int :=
  sumInt 16 (fun d => if d < 2 then 0 else v (rmCode d))

private theorem P_fast_add (v1 v2 : Nat → Int) (J : Nat) :
    P_fast (fun K => v1 K + v2 K) J = P_fast v1 J + P_fast v2 J := by
  unfold P_fast
  have h : sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) then v1 (J &&& rmCode d) + v2 (J &&& rmCode d) else 0) =
      sumInt 16 (fun d => (if isRM13 (J &&& (255 ^^^ rmCode d)) then v1 (J &&& rmCode d) else 0) +
                          (if isRM13 (J &&& (255 ^^^ rmCode d)) then v2 (J &&& rmCode d) else 0)) := by
    apply sumInt_congr; intro d _; split <;> omega
  rw [h, sumInt_add_fn, Int.mul_add]

private theorem P_fast_scale (c : Int) (v : Nat → Int) (J : Nat) :
    P_fast (fun K => c * v K) J = c * P_fast v J := by
  unfold P_fast
  have h : sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) then c * v (J &&& rmCode d) else 0) =
      sumInt 16 (fun d => c * (if isRM13 (J &&& (255 ^^^ rmCode d)) then v (J &&& rmCode d) else 0)) := by
    apply sumInt_congr; intro d _; split <;> simp
  rw [h, sumInt_scale_left]; grind

-- Structural finite lemmas via depth-16 `all256`/`all16` (ZERO `Fin 256` coercions, ZERO `maxRecDepth`!)
private theorem diag_sum_eq (J : Nat) (hJ : J < 256) :
    sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then (1 : Int) else 0) =
    (diagCnt J : Int) := by
  have h := of_all256 (p := fun j => decide (
    sumInt 16 (fun d => if isRM13 (j &&& (255 ^^^ rmCode d)) && ((j &&& rmCode d) == j) then (1 : Int) else 0) =
    (diagCnt j : Int))) (by decide) J hJ
  exact of_decide_eq_true h

private theorem diagCnt_formula (J : Nat) (hJ : J < 256) :
    diagCnt J =
      if pop8 J = 0 then 16
      else if pop8 J = 1 then 8
      else if pop8 J = 2 then 4
      else if pop8 J = 3 then 2
      else if pop8 J = 4 ∧ isRM13 J then 2
      else 1 := by
  have h := of_all256 (p := fun j => decide (
    diagCnt j =
      if pop8 j = 0 then 16
      else if pop8 j = 1 then 8
      else if pop8 j = 2 then 4
      else if pop8 j = 3 then 2
      else if pop8 j = 4 ∧ isRM13 j then 2
      else 1)) (by decide) J hJ
  exact of_decide_eq_true h

private theorem off_terms_prop (J d : Nat) (hJ : J < 256) (hd : d < 16)
    (h1 : isRM13 (J &&& (255 ^^^ rmCode d)) = true) (h2 : (J &&& rmCode d) ≠ J) :
    (pop8 J = 4 ∧ isRM13 J = true ∧ (J &&& rmCode d) = 0) ∨
    (pop8 J = 5 ∧ pop8 (J &&& rmCode d) = 1) ∨
    (pop8 J = 6 ∧ pop8 (J &&& rmCode d) = 2) ∨
    (pop8 J = 7 ∧ pop8 (J &&& rmCode d) = 3) ∨
    (pop8 J = 8 ∧ J = 255 ∧ (J &&& rmCode d) = rmCode d ∧ d ≠ 1) := by
  have hall := of_all256 (p := fun j => all16 (fun c => decide (
    isRM13 (j &&& (255 ^^^ rmCode c)) = true →
    (j &&& rmCode c) ≠ j →
    (pop8 j = 4 ∧ isRM13 j = true ∧ (j &&& rmCode c) = 0) ∨
    (pop8 j = 5 ∧ pop8 (j &&& rmCode c) = 1) ∨
    (pop8 j = 6 ∧ pop8 (j &&& rmCode c) = 2) ∨
    (pop8 j = 7 ∧ pop8 (j &&& rmCode c) = 3) ∨
    (pop8 j = 8 ∧ j = 255 ∧ (j &&& rmCode c) = rmCode c ∧ c ≠ 1)))) (by decide) J hJ
  exact (of_decide_eq_true (of_all16 hall d hd)) h1 h2

private theorem off_j255_cond (d : Nat) (hd : d < 16) :
    (isRM13 (255 &&& (255 ^^^ rmCode d)) && ((255 &&& rmCode d) != 255)) = (d != 1) := by
  exact of_decide_eq_true (of_all16 (p := fun c => decide (
    (isRM13 (255 &&& (255 ^^^ rmCode c)) && ((255 &&& rmCode c) != 255)) = (c != 1))) (by decide) d hd)

private theorem pop8_le_8 (J : Nat) (hJ : J < 256) : pop8 J ≤ 8 :=
  of_decide_eq_true (of_all256 (p := fun j => decide (pop8 j ≤ 8)) (by decide) J hJ)

private theorem pop8_eq_0_iff (J : Nat) (hJ : J < 256) : pop8 J = 0 ↔ J = 0 :=
  of_decide_eq_true (of_all256 (p := fun j => decide (pop8 j = 0 ↔ j = 0)) (by decide) J hJ)

private theorem pop8_eq_8_iff (J : Nat) (hJ : J < 256) : pop8 J = 8 ↔ J = 255 :=
  of_decide_eq_true (of_all256 (p := fun j => decide (pop8 j = 8 ↔ j = 255)) (by decide) J hJ)

private theorem pop8_rmCode_ge2 (d : Nat) (hd : d < 16) (hge : 2 ≤ d) :
    pop8 (rmCode d) = 4 ∧ isRM13 (rmCode d) = true ∧ rmCode d < 256 :=
  (of_decide_eq_true (of_all16 (p := fun c => decide (
    2 ≤ c → pop8 (rmCode c) = 4 ∧ isRM13 (rmCode c) = true ∧ rmCode c < 256)) (by decide) d hd)) hge

private theorem and_255_rmCode (d : Nat) (hd : d < 16) : 255 &&& rmCode d = rmCode d :=
  of_decide_eq_true (of_all16 (p := fun c => decide (255 &&& rmCode c = rmCode c)) (by decide) d hd)

private theorem P_fast_decomp (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast v J = 16 * (diagCnt J : Int) * v J + 16 * offSum v J := by
  unfold P_fast offSum
  have hsplit : sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) then v (J &&& rmCode d) else 0) =
      sumInt 16 (fun d => (if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then (1 : Int) else 0) * v J) +
      sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J) then v (J &&& rmCode d) else 0) := by
    rw [← sumInt_add_fn]
    apply sumInt_congr; intro d _
    by_cases hrm : isRM13 (J &&& (255 ^^^ rmCode d)) = true
    · by_cases heq : J &&& rmCode d = J <;> simp [hrm, heq]
    · simp [hrm]
  rw [hsplit]
  have h1 : sumInt 16 (fun d => (if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then (1 : Int) else 0) * v J) =
      (diagCnt J : Int) * v J := by
    have hs := diag_sum_eq J hJ
    have hc : sumInt 16 (fun d => (if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then (1 : Int) else 0) * v J) =
        v J * sumInt 16 (fun d => if isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) == J) then (1 : Int) else 0) := by
      rw [← sumInt_scale_left]; apply sumInt_congr; intro d _; exact Int.mul_comm _ _
    rw [hc, hs, Int.mul_comm]
  rw [h1]; grind

/-- The 5 exact spectral projections of `P_fast` (scaled by `105 = 3 · 5 · 7`):
    `105 * v = E256 v + E128 v + E64 v + E32 v + E16 v` and `P_fast (E_λ v) = λ * E_λ v`. -/
def E256 (v : Nat → Int) (J : Nat) : Int :=
  let w := pop8 J
  if w = 0 then 105 * v 0
  else if w = 4 ∧ isRM13 J then 15 * v 0
  else if w = 8 then 21 * v 0
  else 0

def E128 (v : Nat → Int) (J : Nat) : Int :=
  let w := pop8 J
  if w = 1 then 105 * v J
  else if w = 5 then 15 * offSum v J
  else 0

def E64 (v : Nat → Int) (J : Nat) : Int :=
  let w := pop8 J
  if w = 2 then 105 * v J
  else if w = 6 then 35 * offSum v J
  else 0

def E32 (v : Nat → Int) (J : Nat) : Int :=
  let w := pop8 J
  if w = 3 then 105 * v J
  else if w = 4 ∧ isRM13 J then 105 * v J - 15 * v 0
  else if w = 7 then 105 * offSum v J
  else if w = 8 then 105 * w4Sum v - 210 * v 0
  else 0

def E16 (v : Nat → Int) (J : Nat) : Int :=
  let w := pop8 J
  if w = 4 ∧ !isRM13 J then 105 * v J
  else if w = 5 then 105 * v J - 15 * offSum v J
  else if w = 6 then 105 * v J - 35 * offSum v J
  else if w = 7 then 105 * v J - 105 * offSum v J
  else if w = 8 then 105 * v 255 - 105 * w4Sum v + 189 * v 0
  else 0

private theorem E_proj_sum (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    E256 v J + E128 v J + E64 v J + E32 v J + E16 v J = 105 * v J := by
  have hw8 : pop8 J ≤ 8 := pop8_le_8 J hJ
  unfold E256 E128 E64 E32 E16
  rcases (by omega : pop8 J = 0 ∨ pop8 J = 1 ∨ pop8 J = 2 ∨ pop8 J = 3 ∨
      pop8 J = 4 ∨ pop8 J = 5 ∨ pop8 J = 6 ∨ pop8 J = 7 ∨ pop8 J = 8) with
      h | h | h | h | h | h | h | h | h
  · have hJ0 : J = 0 := (pop8_eq_0_iff J hJ).mp h
    simp only [h]; rw [hJ0]; simp
  · simp [h]
  · simp [h]
  · simp [h]
  · cases hrm : isRM13 J <;> simp [h] <;> omega
  · simp [h]; omega
  · simp [h]; omega
  · simp [h]; omega
  · have hJ255 : J = 255 := (pop8_eq_8_iff J hJ).mp h
    simp only [h]; rw [hJ255]; simp; omega

private def c256 (J : Nat) : Int :=
  let w := pop8 J
  if w = 0 then 105 else if w = 4 ∧ isRM13 J then 15 else if w = 8 then 21 else 0

private theorem P_fast_c256 (J : Nat) (hJ : J < 256) : P_fast c256 J = 256 * c256 J :=
  of_decide_eq_true (of_all256 (p := fun j => decide (P_fast c256 j = 256 * c256 j)) (by decide) J hJ)

private theorem P_fast_E256 (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast (E256 v) J = 256 * E256 v J := by
  have heq : ∀ K, E256 v K = v 0 * c256 K := fun K => by
    unfold E256 c256; dsimp only
    by_cases h0 : pop8 K = 0
    · simp [h0]; omega
    · by_cases h4 : pop8 K = 4 ∧ isRM13 K = true
      · simp [h4.1, h4.2]; omega
      · by_cases h8 : pop8 K = 8
        · simp [h8]; omega
        · simp [h0, h4, h8]
  have hp : P_fast (E256 v) J = v 0 * P_fast c256 J := by
    have h1 : P_fast (E256 v) J = P_fast (fun K => v 0 * c256 K) J := by
      unfold P_fast; congr 1; apply sumInt_congr; intro d _
      split
      · exact heq _
      · rfl
    rw [h1, P_fast_scale]
  rw [hp, P_fast_c256 J hJ, heq J]; grind

private theorem sumInt16_zero : sumInt 16 (fun _ => (0 : Int)) = 0 := by decide

private theorem P_fast_E128 (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast (E128 v) J = 128 * E128 v J := by
  rw [P_fast_decomp _ J hJ, diagCnt_formula J hJ]
  have hoff : (pop8 J = 5 → offSum (E128 v) J = 105 * offSum v J) ∧
      (pop8 J ≠ 5 → offSum (E128 v) J = 0) := by
    constructor
    · intro h5
      unfold offSum; rw [← sumInt_scale_left]; apply sumInt_congr; intro d hd
      by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
      · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
        have h1 : pop8 (J &&& rmCode d) = 1 := by omega
        simp [hcond.1, hcond.2, E128, h1]
      · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
          cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
        simp [hf]
    · intro hne5
      unfold offSum; conv => rhs; rw [← sumInt16_zero]
      apply sumInt_congr; intro d hd
      by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
      · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
        have hne15 : pop8 (J &&& rmCode d) ≠ 1 ∧ pop8 (J &&& rmCode d) ≠ 5 := by
          rcases hp with ⟨_, _, h0⟩ | ⟨h5, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, _, heq, hne1⟩
          · rw [h0]; decide
          · exact absurd h5 hne5
          · omega
          · omega
          · rw [heq]
            by_cases hd0 : d = 0
            · subst hd0; decide
            · have h4 := (pop8_rmCode_ge2 d hd (by omega)).1; omega
        simp [hcond.1, hcond.2, E128, hne15.1, hne15.2]
      · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
          cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
        simp [hf]
  by_cases h1 : pop8 J = 1
  · rw [hoff.2 (by omega)]; simp [E128, h1]
  · by_cases h5 : pop8 J = 5
    · rw [hoff.1 h5]; simp [E128, h5]; grind
    · rw [hoff.2 h5]; simp [E128, h1, h5]

private theorem P_fast_E64 (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast (E64 v) J = 64 * E64 v J := by
  rw [P_fast_decomp _ J hJ, diagCnt_formula J hJ]
  have hoff : (pop8 J = 6 → offSum (E64 v) J = 105 * offSum v J) ∧
      (pop8 J ≠ 6 → offSum (E64 v) J = 0) := by
    constructor
    · intro h6
      unfold offSum; rw [← sumInt_scale_left]; apply sumInt_congr; intro d hd
      by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
      · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
        have h2 : pop8 (J &&& rmCode d) = 2 := by omega
        simp [hcond.1, hcond.2, E64, h2]
      · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
          cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
        simp [hf]
    · intro hne6
      unfold offSum; conv => rhs; rw [← sumInt16_zero]
      apply sumInt_congr; intro d hd
      by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
      · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
        have hne26 : pop8 (J &&& rmCode d) ≠ 2 ∧ pop8 (J &&& rmCode d) ≠ 6 := by
          rcases hp with ⟨_, _, h0⟩ | ⟨_, h1⟩ | ⟨h6, _⟩ | ⟨_, h3⟩ | ⟨_, _, heq, hne1⟩
          · rw [h0]; decide
          · omega
          · exact absurd h6 hne6
          · omega
          · rw [heq]
            by_cases hd0 : d = 0
            · subst hd0; decide
            · have h4 := (pop8_rmCode_ge2 d hd (by omega)).1; omega
        simp [hcond.1, hcond.2, E64, hne26.1, hne26.2]
      · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
          cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
        simp [hf]
  by_cases h2 : pop8 J = 2
  · rw [hoff.2 (by omega)]; simp [E64, h2]
  · by_cases h6 : pop8 J = 6
    · rw [hoff.1 h6]; simp [E64, h6]; grind
    · rw [hoff.2 h6]; simp [E64, h2, h6]

private theorem P_fast_E32 (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast (E32 v) J = 32 * E32 v J := by
  rw [P_fast_decomp _ J hJ, diagCnt_formula J hJ]
  have hE32_0 : E32 v 0 = 0 := by unfold E32; simp [show pop8 0 = 0 by decide]
  by_cases h3 : pop8 J = 3
  · have hoff0 : offSum (E32 v) J = 0 := by
      unfold offSum; conv => rhs; rw [← sumInt16_zero]
      apply sumInt_congr; intro d hd
      by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
      · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2; omega
      · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
          cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
        simp [hf]
    rw [hoff0]; simp [E32, h3]
  · by_cases h4 : pop8 J = 4 ∧ isRM13 J = true
    · have hoff0 : offSum (E32 v) J = 0 := by
        unfold offSum; conv => rhs; rw [← sumInt16_zero]
        apply sumInt_congr; intro d hd
        by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
        · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
          have h0 : J &&& rmCode d = 0 := by
            rcases hp with ⟨_, _, h0⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ | ⟨h7, _⟩ | ⟨h8, _⟩
            · exact h0
            · omega
            · omega
            · omega
            · omega
          simp [hcond.1, h0, hE32_0]
        · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
            cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
          simp [hf]
      rw [hoff0]; simp [E32, h4.1, h4.2]
    · by_cases h7 : pop8 J = 7
      · have hoff7 : offSum (E32 v) J = 105 * offSum v J := by
          unfold offSum; rw [← sumInt_scale_left]; apply sumInt_congr; intro d hd
          by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
          · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
            have h3' : pop8 (J &&& rmCode d) = 3 := by omega
            simp [hcond.1, hcond.2, E32, h3']
          · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
              cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
            simp [hf]
        rw [hoff7]; simp [E32, h7]; grind
      · by_cases h8 : pop8 J = 8
        · have hJ255 : J = 255 := (pop8_eq_8_iff J hJ).mp h8
          have hoff8 : offSum (E32 v) J = 105 * w4Sum v - 210 * v 0 := by
            subst hJ255
            unfold offSum w4Sum
            have hstep : sumInt 16 (fun d =>
                if isRM13 (255 &&& (255 ^^^ rmCode d)) && ((255 &&& rmCode d) != 255) then E32 v (255 &&& rmCode d) else 0) =
                sumInt 16 (fun d => (if d < 2 then 0 else 105 * v (rmCode d)) + (if d < 2 then 0 else -15 * v 0)) := by
              apply sumInt_congr; intro d hd
              rw [off_j255_cond d hd]
              by_cases hd0 : d = 0
              · subst hd0; simp [rmCode, hE32_0]
              · by_cases hd1 : d = 1
                · subst hd1; simp
                · have hp4 := pop8_rmCode_ge2 d hd (by omega)
                  have hlt2 : ¬ (d < 2) := by omega
                  have hand := and_255_rmCode d hd
                  simp only [hd1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, hlt2, hand]
                  unfold E32; simp [hp4.1, hp4.2.1]; omega
            rw [hstep, sumInt_add_fn]
            have h1 : sumInt 16 (fun d => if d < 2 then 0 else 105 * v (rmCode d)) =
                105 * sumInt 16 (fun d => if d < 2 then 0 else v (rmCode d)) := by
              rw [← sumInt_scale_left]; apply sumInt_congr; intro d _; split <;> simp
            have h2 : sumInt 16 (fun d => if d < 2 then 0 else -15 * v 0) = -210 * v 0 := by
              have hc : sumInt 16 (fun d => if d < 2 then 0 else -15 * v 0) =
                  v 0 * sumInt 16 (fun d => if d < 2 then (0 : Int) else -15) := by
                rw [← sumInt_scale_left]; apply sumInt_congr; intro d _
                split
                · simp
                · grind
              rw [hc, show sumInt 16 (fun d => if d < 2 then (0 : Int) else -15) = -210 by decide]; grind
            rw [h1, h2]; omega
          rw [hoff8]; simp [E32, h8]; grind
        · have hoff0 : offSum (E32 v) J = 0 := by
            unfold offSum; conv => rhs; rw [← sumInt16_zero]
            apply sumInt_congr; intro d hd
            by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
            · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
              have h12 : pop8 (J &&& rmCode d) = 1 ∨ pop8 (J &&& rmCode d) = 2 := by
                rcases hp with ⟨h4', hrm', _⟩ | ⟨_, h1'⟩ | ⟨_, h2'⟩ | ⟨h7', _⟩ | ⟨h8', _⟩
                · exact absurd ⟨h4', hrm'⟩ h4
                · exact Or.inl h1'
                · exact Or.inr h2'
                · exact absurd h7' h7
                · exact absurd h8' h8
              rcases h12 with h' | h' <;> simp [hcond.1, hcond.2, E32, h']
            · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
                cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
              simp [hf]
          rw [hoff0]
          have hE0 : E32 v J = 0 := by unfold E32; simp [h3, h4, h7, h8]
          rw [hE0]; simp

private theorem P_fast_E16 (v : Nat → Int) (J : Nat) (hJ : J < 256) :
    P_fast (E16 v) J = 16 * E16 v J := by
  rw [P_fast_decomp _ J hJ, diagCnt_formula J hJ]
  have hE16_0 : E16 v 0 = 0 := by unfold E16; simp [show pop8 0 = 0 by decide]
  have hoff0 : offSum (E16 v) J = 0 := by
    unfold offSum; conv => rhs; rw [← sumInt16_zero]
    apply sumInt_congr; intro d hd
    by_cases hcond : isRM13 (J &&& (255 ^^^ rmCode d)) = true ∧ (J &&& rmCode d) ≠ J
    · have hp := off_terms_prop J d hJ hd hcond.1 hcond.2
      have hE0 : E16 v (J &&& rmCode d) = 0 := by
        rcases hp with ⟨_, _, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, _, heq, hne1⟩
        · rw [h0]; exact hE16_0
        · unfold E16; simp [h1]
        · unfold E16; simp [h2]
        · unfold E16; simp [h3]
        · rw [heq]
          by_cases hd0 : d = 0
          · subst hd0; rw [show rmCode 0 = 0 by decide]; exact hE16_0
          · have hp4 := pop8_rmCode_ge2 d hd (by omega)
            unfold E16; simp [hp4.1, hp4.2.1]
      simp [hcond.1, hcond.2, hE0]
    · have hf : (isRM13 (J &&& (255 ^^^ rmCode d)) && ((J &&& rmCode d) != J)) = false := by
        cases h1 : isRM13 (J &&& (255 ^^^ rmCode d)) <;> cases h2 : ((J &&& rmCode d) == J) <;> simp_all
      simp [hf]
  rw [hoff0]
  have hw8 : pop8 J ≤ 8 := pop8_le_8 J hJ
  rcases (by omega : pop8 J = 0 ∨ pop8 J = 1 ∨ pop8 J = 2 ∨ pop8 J = 3 ∨
      pop8 J = 4 ∨ pop8 J = 5 ∨ pop8 J = 6 ∨ pop8 J = 7 ∨ pop8 J = 8) with
      h | h | h | h | h | h | h | h | h
  · simp [E16, h]
  · simp [E16, h]
  · simp [E16, h]
  · simp [E16, h]
  · cases hrm : isRM13 J <;> simp [E16, h, hrm]
  · simp [E16, h]
  · simp [E16, h]
  · simp [E16, h]
  · simp [E16, h]

/-- **EXACT SPECTRAL DECOMPOSITION OF ANY ITERATED `P_fast` SEQUENCE**:
    `105 * f r J = E256 v J * 256^r + E128 v J * 128^r + E64 v J * 64^r + E32 v J * 32^r + E16 v J * 16^r`. -/
theorem P_fast_iter_spectral (v : Nat → Int) (f : Nat → Nat → Int)
    (h0 : ∀ J, J < 256 → f 0 J = v J)
    (hstep : ∀ r J, J < 256 → f (r + 1) J = P_fast (f r) J) :
    ∀ r J, J < 256 →
      105 * f r J =
        E256 v J * (256 : Int) ^ r +
        E128 v J * (128 : Int) ^ r +
        E64  v J * (64 : Int) ^ r +
        E32  v J * (32 : Int) ^ r +
        E16  v J * (16 : Int) ^ r := by
  intro r
  induction r with
  | zero =>
    intro J hJ
    rw [h0 J hJ]; simp only [Int.pow_zero, Int.mul_one]
    exact (E_proj_sum v J hJ).symm
  | succ r ih =>
    intro J hJ
    rw [hstep r J hJ]
    have hcongr : P_fast (fun K => 105 * f r K) J =
        P_fast (fun K =>
          E256 v K * (256 : Int) ^ r + E128 v K * (128 : Int) ^ r +
          E64  v K * (64 : Int) ^ r + E32  v K * (32 : Int) ^ r +
          E16  v K * (16 : Int) ^ r) J := by
      unfold P_fast; congr 1; apply sumInt_congr; intro d hd
      split
      · exact ih _ (Nat.and_lt_two_pow (n := 8) J (rmCode_lt d hd))
      · rfl
    have h1 : 105 * P_fast (f r) J = P_fast (fun K => 105 * f r K) J := (P_fast_scale 105 (f r) J).symm
    rw [h1, hcongr, P_fast_add, P_fast_add, P_fast_add, P_fast_add]
    have hs : ∀ (c : Int) (g : Nat → Int), P_fast (fun K => g K * c) J = c * P_fast g J := by
      intro c g
      have hsw : P_fast (fun K => g K * c) J = P_fast (fun K => c * g K) J := by
        unfold P_fast; congr 1; apply sumInt_congr; intro d _
        split
        · exact Int.mul_comm _ _
        · rfl
      rw [hsw, P_fast_scale]
    rw [hs ((256 : Int) ^ r) (E256 v), hs ((128 : Int) ^ r) (E128 v),
        hs ((64 : Int) ^ r) (E64 v), hs ((32 : Int) ^ r) (E32 v), hs ((16 : Int) ^ r) (E16 v),
        P_fast_E256 v J hJ, P_fast_E128 v J hJ, P_fast_E64 v J hJ,
        P_fast_E32 v J hJ, P_fast_E16 v J hJ]
    simp only [Int.pow_succ]; grind

-- ============================================================================
-- SECTION 3: EXACT `carrySubSum` STEP & GENERAL CARRY-SPECTRUM THEOREM
-- ============================================================================

/-- Carry-out bit of `r`-bit addition `(z % 2^r) + (z / 2^r) + cin ≥ 2^r`. -/
def carryInBit (r cin z : Nat) : Nat :=
  if (z % 2 ^ r) + (z / 2 ^ r) + cin ≥ 2 ^ r then 1 else 0

/-- 3-cube corner `z ⊕ ε_0 h_1 ⊕ ε_1 h_2 ⊕ ε_2 h_3` for `ε ∈ {0..7}`. -/
def cubeCorner (z h1 h2 h3 eps : Nat) : Nat :=
  z ^^^ (if eps % 2 = 1 then h1 else 0)
    ^^^ (if (eps / 2) % 2 = 1 then h2 else 0)
    ^^^ (if (eps / 4) % 2 = 1 then h3 else 0)

/-- Product of `(-1)^{carryInBit r (bit eps C) (corner eps)}` over all `eps ∈ J`. -/
def carryCubeSign (r J C z h1 h2 h3 : Nat) : Int :=
  let s0 := if bit 0 J = 1 then signBit (carryInBit r (bit 0 C) (cubeCorner z h1 h2 h3 0)) else 1
  let s1 := if bit 1 J = 1 then signBit (carryInBit r (bit 1 C) (cubeCorner z h1 h2 h3 1)) else 1
  let s2 := if bit 2 J = 1 then signBit (carryInBit r (bit 2 C) (cubeCorner z h1 h2 h3 2)) else 1
  let s3 := if bit 3 J = 1 then signBit (carryInBit r (bit 3 C) (cubeCorner z h1 h2 h3 3)) else 1
  let s4 := if bit 4 J = 1 then signBit (carryInBit r (bit 4 C) (cubeCorner z h1 h2 h3 4)) else 1
  let s5 := if bit 5 J = 1 then signBit (carryInBit r (bit 5 C) (cubeCorner z h1 h2 h3 5)) else 1
  let s6 := if bit 6 J = 1 then signBit (carryInBit r (bit 6 C) (cubeCorner z h1 h2 h3 6)) else 1
  let s7 := if bit 7 J = 1 then signBit (carryInBit r (bit 7 C) (cubeCorner z h1 h2 h3 7)) else 1
  s0 * s1 * s2 * s3 * s4 * s5 * s6 * s7

/-- Sum of `carryCubeSign r J C` over all 3-cubes `(z, h1, h2, h3) ∈ [0, 2^(2r))^4`. -/
def carrySubSum (r J C : Nat) : Int :=
  sumInt (2 ^ (2 * r)) (fun z =>
    sumInt (2 ^ (2 * r)) (fun h1 =>
      sumInt (2 ^ (2 * r)) (fun h2 =>
        sumInt (2 ^ (2 * r)) (fun h3 =>
          carryCubeSign r J C z h1 h2 h3))))

private theorem signBit_prod8_eq_signPar8 (x : Nat) :
    signBit (bit 0 x) * signBit (bit 1 x) * signBit (bit 2 x) * signBit (bit 3 x) *
    signBit (bit 4 x) * signBit (bit 5 x) * signBit (bit 6 x) * signBit (bit 7 x) =
    signPar8 x := by
  have hmod : ∀ n, n < 8 → bit n (x % 256) = bit n x := fun n hn => bit_mod_two_pow_local (p := 8) hn
  have hpmod : signPar8 (x % 256) = signPar8 x := by
    unfold signPar8 pop8
    have h1 : x % 256 % 16 = x % 16 := Nat.mod_mod_of_dvd x (by decide : 16 ∣ 256)
    have h2 : x % 256 / 16 % 16 = x / 16 % 16 := by omega
    rw [h1, h2]
  rw [← hpmod]
  have hlt : x % 256 < 256 := Nat.mod_lt x (by decide)
  have hb : signBit (bit 0 (x % 256)) * signBit (bit 1 (x % 256)) *
      signBit (bit 2 (x % 256)) * signBit (bit 3 (x % 256)) *
      signBit (bit 4 (x % 256)) * signBit (bit 5 (x % 256)) *
      signBit (bit 6 (x % 256)) * signBit (bit 7 (x % 256)) =
      signPar8 (x % 256) :=
    of_decide_eq_true (of_all256 (p := fun z => decide (
      signBit (bit 0 z) * signBit (bit 1 z) * signBit (bit 2 z) * signBit (bit 3 z) *
      signBit (bit 4 z) * signBit (bit 5 z) * signBit (bit 6 z) * signBit (bit 7 z) =
      signPar8 z)) (by decide) (x % 256) hlt)
  rw [hmod 0 (by decide), hmod 1 (by decide), hmod 2 (by decide), hmod 3 (by decide),
      hmod 4 (by decide), hmod 5 (by decide), hmod 6 (by decide), hmod 7 (by decide)] at hb
  exact hb

private theorem carrySubSum_zero (J C : Nat) :
    carrySubSum 0 J C = signPar8 (J &&& C) := by
  have hc0 : ∀ cin, carryInBit 0 cin 0 = if cin ≥ 1 then 1 else 0 := fun cin => by
    unfold carryInBit; simp
  have hs : ∀ e, (if bit e J = 1 then signBit (carryInBit 0 (bit e C) 0) else 1) =
      signBit (bit e (J &&& C)) := by
    intro e
    rw [hc0, bit_eq_div_mod, bit_eq_div_mod, bit_eq_div_mod]
    have hand : (J &&& C) / 2 ^ e % 2 = (J / 2 ^ e % 2) * (C / 2 ^ e % 2) := by
      have htb := Nat.testBit_and J C e
      simp only [Nat.testBit_eq_decide_div_mod_eq] at htb
      have h1 := Nat.mod_lt (J / 2 ^ e) (by decide : 0 < 2)
      have h2 := Nat.mod_lt (C / 2 ^ e) (by decide : 0 < 2)
      have h3 := Nat.mod_lt ((J &&& C) / 2 ^ e) (by decide : 0 < 2)
      rcases lt2 h1 with ha | ha <;> rcases lt2 h2 with hb | hb <;> rcases lt2 h3 with hc | hc <;> simp_all
    rw [hand]
    rcases lt2 (Nat.mod_lt (J / 2 ^ e) (by decide : 0 < 2)) with h1 | h1 <;>
    rcases lt2 (Nat.mod_lt (C / 2 ^ e) (by decide : 0 < 2)) with h2 | h2 <;> simp [h1, h2, signBit]
  unfold carrySubSum carryCubeSign cubeCorner
  simp only [Nat.mul_zero, Nat.pow_zero, sumInt, Int.zero_add, ite_self, Nat.xor_zero]
  rw [hs 0, hs 1, hs 2, hs 3, hs 4, hs 5, hs 6, hs 7]
  exact signBit_prod8_eq_signPar8 (J &&& C)

private theorem carryInBit_succ_unpackMSB (r cin lo q : Nat)
    (hcin : cin < 2) (hlo : lo < 2 ^ (2 * r)) (hq : q < 4) :
    carryInBit (r + 1) cin (unpackMSB r (lo + 2 ^ (2 * r) * q)) =
      if q = 0 then 0 else if q = 3 then 1 else carryInBit r cin lo := by
  have hpow2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hpowr : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [Nat.pow_succ]
  have hmod : (lo + 2 ^ (2 * r) * q) % 2 ^ (2 * r) = lo := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hdiv : (lo + 2 ^ (2 * r) * q) / 2 ^ (2 * r) = q := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.add_zero]
  let u := lo % 2 ^ r; let v := lo / 2 ^ r
  have hu : u < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv : v < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpow2r]; exact hlo)
  have hq0 : q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hu_lt : u + 2 ^ r * (q % 2) < 2 ^ (r + 1) := by
    rw [hpowr]; rcases lt2 hq0 with h | h <;> rw [h] <;> omega
  have hunp : unpackMSB r (lo + 2 ^ (2 * r) * q) = (u + 2 ^ r * (q % 2)) + 2 ^ (r + 1) * (v + 2 ^ r * (q / 2)) := by
    unfold unpackMSB; simp only [hmod, hdiv]; rfl
  have hm_u : ((u + 2 ^ r * (q % 2)) + 2 ^ (r + 1) * (v + 2 ^ r * (q / 2))) % 2 ^ (r + 1) = u + 2 ^ r * (q % 2) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
  have hd_u : ((u + 2 ^ r * (q % 2)) + 2 ^ (r + 1) * (v + 2 ^ r * (q / 2))) / 2 ^ (r + 1) = v + 2 ^ r * (q / 2) := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt, Nat.add_zero]
  unfold carryInBit; rw [hunp, hm_u, hd_u]
  change (if (u + 2 ^ r * (q % 2)) + (v + 2 ^ r * (q / 2)) + cin ≥ 2 ^ (r + 1) then 1 else 0) =
    if q = 0 then 0 else if q = 3 then 1 else (if u + v + cin ≥ 2 ^ r then 1 else 0)
  rw [hpowr]
  rcases lt4 hq with rfl | rfl | rfl | rfl <;> simp
  · omega
  · have hiff : 2 ^ r * 2 ≤ u + 2 ^ r + v + cin ↔ 2 ^ r ≤ u + v + cin := by omega
    by_cases h : 2 ^ r ≤ u + v + cin
    · simp [h, hiff.mpr h]
    · have h' : ¬ (2 ^ r * 2 ≤ u + 2 ^ r + v + cin) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · have hiff : 2 ^ r * 2 ≤ u + (v + 2 ^ r) + cin ↔ 2 ^ r ≤ u + v + cin := by omega
    by_cases h : 2 ^ r ≤ u + v + cin
    · simp [h, hiff.mpr h]
    · have h' : ¬ (2 ^ r * 2 ≤ u + (v + 2 ^ r) + cin) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · have h1 : 2 ^ r * 2 = 2 ^ r + 2 ^ r := Nat.mul_two (2 ^ r)
    have h2 : 2 ^ r + 2 ^ r ≤ (u + 2 ^ r) + (v + 2 ^ r) :=
      Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_of_eq h1) (Nat.le_trans h2 (Nat.le_add_right _ _))

private def qFromXD (x d idx : Nat) : Nat :=
  let xi := bit idx x; let di := bit idx d
  xi + 2 * (xi ^^^ di)

private def xFromQs (q0 q1 q2 q3 : Nat) : Nat :=
  (q0 % 2) + 2 * (q1 % 2) + 4 * (q2 % 2) + 8 * (q3 % 2)

private def dFromQs (q0 q1 q2 q3 : Nat) : Nat :=
  ((q0 % 2) ^^^ (q0 / 2)) + 2 * ((q1 % 2) ^^^ (q1 / 2)) +
  4 * ((q2 % 2) ^^^ (q2 / 2)) + 8 * ((q3 % 2) ^^^ (q3 / 2))

private theorem qXD_inv (x d : Nat) (hx : x < 16) (hd : d < 16) :
    let q0 := qFromXD x d 0; let q1 := qFromXD x d 1
    let q2 := qFromXD x d 2; let q3 := qFromXD x d 3
    q0 < 4 ∧ q1 < 4 ∧ q2 < 4 ∧ q3 < 4 ∧
    xFromQs q0 q1 q2 q3 = x ∧ dFromQs q0 q1 q2 q3 = d :=
  of_decide_eq_true (of_all16 (of_all16 (p := fun a => all16 (fun b => decide (
    let q0 := qFromXD a b 0; let q1 := qFromXD a b 1
    let q2 := qFromXD a b 2; let q3 := qFromXD a b 3
    q0 < 4 ∧ q1 < 4 ∧ q2 < 4 ∧ q3 < 4 ∧
    xFromQs q0 q1 q2 q3 = a ∧ dFromQs q0 q1 q2 q3 = b))) (by decide) x hx) d hd)

private theorem qXD_corner_eq (x d eps : Nat) (hx : x < 16) (hd : d < 16) (heps : eps < 8) :
    let q := cubeCorner (qFromXD x d 0) (qFromXD x d 1) (qFromXD x d 2) (qFromXD x d 3) eps
    (q = 3 ↔ bit eps (rmCode x &&& (255 ^^^ rmCode d)) = 1) ∧
    ((q = 1 ∨ q = 2) ↔ bit eps (rmCode d) = 1) ∧
    q < 4 :=
  of_decide_eq_true (of_all8 (of_all16 (of_all16 (p := fun a => all16 (fun b => all8 (fun e => decide (
    let q := cubeCorner (qFromXD a b 0) (qFromXD a b 1) (qFromXD a b 2) (qFromXD a b 3) e
    (q = 3 ↔ bit e (rmCode a &&& (255 ^^^ rmCode b)) = 1) ∧
    ((q = 1 ∨ q = 2) ↔ bit e (rmCode b) = 1) ∧
    q < 4)))) (by decide) x hx) d hd) eps heps)

private theorem sumInt_mul_four (N : Nat) (f : Nat → Int) :
    sumInt (N * 4) f = sumInt 4 (fun q => sumInt N (fun lo => f (lo + N * q))) := by
  have hsplit : ∀ k, sumInt (N * k) f = sumInt k (fun q => sumInt N (fun lo => f (lo + N * q))) := by
    intro k; induction k with
    | zero => simp [sumInt]
    | succ k ih =>
      rw [Nat.mul_succ, sumInt_add_split, ih, sumInt_succ]
      congr 1; apply sumInt_congr; intro lo _; rw [Nat.add_comm]
  exact hsplit 4

private theorem testBit_add_mul_pow2 {a b p i : Nat} (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < p
  · simp only [hi, ↓reduceIte]
    have := bit_add_mul_two_pow_lt (b := b) ha hi; simp only [bit_eq_div_mod] at this; rw [this]
  · simp only [hi, ↓reduceIte]
    have := bit_add_mul_two_pow_ge (b := b) ha (by omega : p ≤ i); simp only [bit_eq_div_mod] at this; rw [this]

private theorem cubeCorner_add_mul (r lo0 lo1 lo2 lo3 q0 q1 q2 q3 eps : Nat)
    (h0 : lo0 < 2 ^ (2 * r)) (h1 : lo1 < 2 ^ (2 * r))
    (h2 : lo2 < 2 ^ (2 * r)) (h3 : lo3 < 2 ^ (2 * r)) :
    cubeCorner (lo0 + 2 ^ (2 * r) * q0) (lo1 + 2 ^ (2 * r) * q1)
               (lo2 + 2 ^ (2 * r) * q2) (lo3 + 2 ^ (2 * r) * q3) eps =
    cubeCorner lo0 lo1 lo2 lo3 eps + 2 ^ (2 * r) * cubeCorner q0 q1 q2 q3 eps := by
  have hxor : ∀ a1 a2 b1 b2, a1 < 2 ^ (2 * r) → a2 < 2 ^ (2 * r) →
      (a1 + 2 ^ (2 * r) * b1) ^^^ (a2 + 2 ^ (2 * r) * b2) =
      (a1 ^^^ a2) + 2 ^ (2 * r) * (b1 ^^^ b2) := by
    intro a1 a2 b1 b2 ha1 ha2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_add_mul_pow2 ha1, testBit_add_mul_pow2 ha2,
        testBit_add_mul_pow2 (Nat.xor_lt_two_pow ha1 ha2)]
    by_cases hi : i < 2 * r <;> simp [hi, Nat.testBit_xor]
  unfold cubeCorner
  have ht1 : (if eps % 2 = 1 then lo1 + 2 ^ (2 * r) * q1 else 0) =
      (if eps % 2 = 1 then lo1 else 0) + 2 ^ (2 * r) * (if eps % 2 = 1 then q1 else 0) := by split <;> simp
  have ht2 : (if (eps / 2) % 2 = 1 then lo2 + 2 ^ (2 * r) * q2 else 0) =
      (if (eps / 2) % 2 = 1 then lo2 else 0) + 2 ^ (2 * r) * (if (eps / 2) % 2 = 1 then q2 else 0) := by split <;> simp
  have ht3 : (if (eps / 4) % 2 = 1 then lo3 + 2 ^ (2 * r) * q3 else 0) =
      (if (eps / 4) % 2 = 1 then lo3 else 0) + 2 ^ (2 * r) * (if (eps / 4) % 2 = 1 then q3 else 0) := by split <;> simp
  have hl1 : (if eps % 2 = 1 then lo1 else 0) < 2 ^ (2 * r) := by split; exact h1; exact Nat.two_pow_pos _
  have hl2 : (if (eps / 2) % 2 = 1 then lo2 else 0) < 2 ^ (2 * r) := by split; exact h2; exact Nat.two_pow_pos _
  have hl3 : (if (eps / 4) % 2 = 1 then lo3 else 0) < 2 ^ (2 * r) := by split; exact h3; exact Nat.two_pow_pos _
  rw [ht1, ht2, ht3, hxor _ _ _ _ h0 hl1, hxor _ _ _ _ (Nat.xor_lt_two_pow h0 hl1) hl2,
      hxor _ _ _ _ (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h0 hl1) hl2) hl3]

private theorem cubeCorner_lt_two_pow {n z h1 h2 h3 eps : Nat}
    (hz : z < 2 ^ n) (h1' : h1 < 2 ^ n) (h2' : h2 < 2 ^ n) (h3' : h3 < 2 ^ n) :
    cubeCorner z h1 h2 h3 eps < 2 ^ n := by
  unfold cubeCorner
  have a1 : (if eps % 2 = 1 then h1 else 0) < 2 ^ n := by split; exact h1'; exact Nat.two_pow_pos _
  have a2 : (if (eps / 2) % 2 = 1 then h2 else 0) < 2 ^ n := by split; exact h2'; exact Nat.two_pow_pos _
  have a3 : (if (eps / 4) % 2 = 1 then h3 else 0) < 2 ^ n := by split; exact h3'; exact Nat.two_pow_pos _
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hz a1) a2) a3

private theorem carryCubeSign_succ_factor (r J C lo0 lo1 lo2 lo3 x d : Nat)
    (hlo0 : lo0 < 2 ^ (2 * r)) (hlo1 : lo1 < 2 ^ (2 * r))
    (hlo2 : lo2 < 2 ^ (2 * r)) (hlo3 : lo3 < 2 ^ (2 * r))
    (hx : x < 16) (hd : d < 16) :
    let q0 := qFromXD x d 0; let q1 := qFromXD x d 1
    let q2 := qFromXD x d 2; let q3 := qFromXD x d 3
    carryCubeSign (r + 1) J C
      (unpackMSB r (lo0 + 2 ^ (2 * r) * q0))
      (unpackMSB r (lo1 + 2 ^ (2 * r) * q1))
      (unpackMSB r (lo2 + 2 ^ (2 * r) * q2))
      (unpackMSB r (lo3 + 2 ^ (2 * r) * q3)) =
    signPar8 ((J &&& (255 ^^^ rmCode d)) &&& rmCode x) *
      carryCubeSign r (J &&& rmCode d) C lo0 lo1 lo2 lo3 := by
  intro q0 q1 q2 q3
  have hp := packMSB_props r
  have hinv := qXD_inv x d hx hd
  have hpow4 : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
    have : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [this, Nat.pow_add]
  have hwlt : ∀ lo q, lo < 2 ^ (2 * r) → q < 4 → lo + 2 ^ (2 * r) * q < 2 ^ (2 * (r + 1)) := by
    intro lo q hlo hq; rw [hpow4]; rcases lt4 hq with rfl | rfl | rfl | rfl <;> omega
  have hw0 := hwlt lo0 q0 hlo0 hinv.1
  have hw1 := hwlt lo1 q1 hlo1 hinv.2.1
  have hw2 := hwlt lo2 q2 hlo2 hinv.2.2.1
  have hw3 := hwlt lo3 q3 hlo3 hinv.2.2.2.1
  have hfactor : ∀ eps : Nat, eps < 8 →
      (if bit eps J = 1 then
        signBit (carryInBit (r + 1) (bit eps C)
          (cubeCorner (unpackMSB r (lo0 + 2 ^ (2 * r) * q0))
                      (unpackMSB r (lo1 + 2 ^ (2 * r) * q1))
                      (unpackMSB r (lo2 + 2 ^ (2 * r) * q2))
                      (unpackMSB r (lo3 + 2 ^ (2 * r) * q3)) eps))
       else 1) =
      signBit (bit eps ((J &&& (255 ^^^ rmCode d)) &&& rmCode x)) *
      (if bit eps (J &&& rmCode d) = 1 then
        signBit (carryInBit r (bit eps C) (cubeCorner lo0 lo1 lo2 lo3 eps))
       else 1) := by
    intro eps heps
    have hlin : cubeCorner (unpackMSB r (lo0 + 2 ^ (2 * r) * q0))
                           (unpackMSB r (lo1 + 2 ^ (2 * r) * q1))
                           (unpackMSB r (lo2 + 2 ^ (2 * r) * q2))
                           (unpackMSB r (lo3 + 2 ^ (2 * r) * q3)) eps =
        unpackMSB r (cubeCorner lo0 lo1 lo2 lo3 eps + 2 ^ (2 * r) * cubeCorner q0 q1 q2 q3 eps) := by
      have h0u : unpackMSB r 0 = 0 := by unfold unpackMSB; simp
      have ha1 : (if eps % 2 = 1 then unpackMSB r (lo1 + 2 ^ (2 * r) * q1) else 0) =
          unpackMSB r (if eps % 2 = 1 then lo1 + 2 ^ (2 * r) * q1 else 0) := by split; rfl; exact h0u.symm
      have ha2 : (if (eps / 2) % 2 = 1 then unpackMSB r (lo2 + 2 ^ (2 * r) * q2) else 0) =
          unpackMSB r (if (eps / 2) % 2 = 1 then lo2 + 2 ^ (2 * r) * q2 else 0) := by split; rfl; exact h0u.symm
      have ha3 : (if (eps / 4) % 2 = 1 then unpackMSB r (lo3 + 2 ^ (2 * r) * q3) else 0) =
          unpackMSB r (if (eps / 4) % 2 = 1 then lo3 + 2 ^ (2 * r) * q3 else 0) := by split; rfl; exact h0u.symm
      have hl1 : (if eps % 2 = 1 then lo1 + 2 ^ (2 * r) * q1 else 0) < 2 ^ (2 * (r + 1)) := by
        split; exact hw1; exact Nat.two_pow_pos _
      have hl2 : (if (eps / 2) % 2 = 1 then lo2 + 2 ^ (2 * r) * q2 else 0) < 2 ^ (2 * (r + 1)) := by
        split; exact hw2; exact Nat.two_pow_pos _
      have hl3 : (if (eps / 4) % 2 = 1 then lo3 + 2 ^ (2 * r) * q3 else 0) < 2 ^ (2 * (r + 1)) := by
        split; exact hw3; exact Nat.two_pow_pos _
      unfold cubeCorner
      rw [ha1, ha2, ha3, ← hp.2.2.2.2 _ _ hw0 hl1,
          ← hp.2.2.2.2 _ _ (Nat.xor_lt_two_pow hw0 hl1) hl2,
          ← hp.2.2.2.2 _ _ (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hw0 hl1) hl2) hl3]
      congr 1; exact cubeCorner_add_mul r lo0 lo1 lo2 lo3 q0 q1 q2 q3 eps hlo0 hlo1 hlo2 hlo3
    rw [hlin]
    have hcin : bit eps C < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
    have hlo_c : cubeCorner lo0 lo1 lo2 lo3 eps < 2 ^ (2 * r) := cubeCorner_lt_two_pow hlo0 hlo1 hlo2 hlo3
    have hqc := qXD_corner_eq x d eps hx hd heps
    rw [carryInBit_succ_unpackMSB r (bit eps C) _ _ hcin hlo_c hqc.2.2]
    have hbit_and : ∀ a b, bit eps (a &&& b) = bit eps a * bit eps b := fun a b => by
      simp only [bit_eq_div_mod]
      have htb := Nat.testBit_and a b eps
      simp only [Nat.testBit_eq_decide_div_mod_eq] at htb
      have h1 := Nat.mod_lt (a / 2 ^ eps) (by decide : 0 < 2)
      have h2 := Nat.mod_lt (b / 2 ^ eps) (by decide : 0 < 2)
      have h3 := Nat.mod_lt ((a &&& b) / 2 ^ eps) (by decide : 0 < 2)
      rcases lt2 h1 with ha | ha <;> rcases lt2 h2 with hb | hb <;> rcases lt2 h3 with hc | hc <;> simp_all
    rw [hbit_and, hbit_and, hbit_and]
    have hbJ : bit eps J < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
    have h_assoc : bit eps J * bit eps (255 ^^^ rmCode d) * bit eps (rmCode x) =
        bit eps J * bit eps (rmCode x &&& (255 ^^^ rmCode d)) := by rw [hbit_and]; grind
    rw [h_assoc]
    rcases lt2 hbJ with hJ0 | hJ1
    · simp [hJ0, signBit]
    · simp only [hJ1, Nat.one_mul, ↓reduceIte]
      have hq4 := hqc.2.2
      rcases lt4 hq4 with hq | hq | hq | hq
      · have h1 : bit eps (rmCode x &&& (255 ^^^ rmCode d)) = 0 := by
          have hb : bit eps (rmCode x &&& (255 ^^^ rmCode d)) < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
          have hne : bit eps (rmCode x &&& (255 ^^^ rmCode d)) ≠ 1 := fun hc => by have := hqc.1.mpr hc; omega
          omega
        have h2 : bit eps (rmCode d) = 0 := by
          have hb : bit eps (rmCode d) < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
          have hne : bit eps (rmCode d) ≠ 1 := fun hc => by have := hqc.2.1.mpr hc; omega
          omega
        simp [hq, h1, h2, signBit]
      · have h1 : bit eps (rmCode x &&& (255 ^^^ rmCode d)) = 0 := by
          have hb : bit eps (rmCode x &&& (255 ^^^ rmCode d)) < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
          have hne : bit eps (rmCode x &&& (255 ^^^ rmCode d)) ≠ 1 := fun hc => by have := hqc.1.mpr hc; omega
          omega
        have h2 : bit eps (rmCode d) = 1 := hqc.2.1.mp (Or.inl hq)
        simp [hq, h1, h2, signBit]
      · have h1 : bit eps (rmCode x &&& (255 ^^^ rmCode d)) = 0 := by
          have hb : bit eps (rmCode x &&& (255 ^^^ rmCode d)) < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
          have hne : bit eps (rmCode x &&& (255 ^^^ rmCode d)) ≠ 1 := fun hc => by have := hqc.1.mpr hc; omega
          omega
        have h2 : bit eps (rmCode d) = 1 := hqc.2.1.mp (Or.inr hq)
        simp [hq, h1, h2, signBit]
      · have h1 : bit eps (rmCode x &&& (255 ^^^ rmCode d)) = 1 := hqc.1.mp hq
        have h2 : bit eps (rmCode d) = 0 := by
          have hb : bit eps (rmCode d) < 2 := by rw [bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
          have hne : bit eps (rmCode d) ≠ 1 := fun hc => by have := hqc.2.1.mpr hc; omega
          omega
        simp [hq, h1, h2, signBit]
  unfold carryCubeSign
  rw [hfactor 0 (by decide), hfactor 1 (by decide), hfactor 2 (by decide), hfactor 3 (by decide),
      hfactor 4 (by decide), hfactor 5 (by decide), hfactor 6 (by decide), hfactor 7 (by decide),
      ← signBit_prod8_eq_signPar8 ((J &&& (255 ^^^ rmCode d)) &&& rmCode x)]
  grind

private def fwdXD (s : Nat) : Nat :=
  let x := s % 16; let d := s / 16
  qFromXD x d 3 + 4 * qFromXD x d 2 + 16 * qFromXD x d 1 + 64 * qFromXD x d 0

private def invXD (t : Nat) : Nat :=
  let q0 := (t / 64) % 4; let q1 := (t / 16) % 4; let q2 := (t / 4) % 4; let q3 := t % 4
  xFromQs q0 q1 q2 q3 + 16 * dFromQs q0 q1 q2 q3

private theorem sumInt_q4_to_xd (g : Nat → Nat → Nat → Nat → Int) :
    sumInt 4 (fun q0 => sumInt 4 (fun q1 => sumInt 4 (fun q2 => sumInt 4 (fun q3 => g q0 q1 q2 q3)))) =
    sumInt 16 (fun d => sumInt 16 (fun x =>
      g (qFromXD x d 0) (qFromXD x d 1) (qFromXD x d 2) (qFromXD x d 3))) := by
  have flat_q : sumInt 4 (fun q0 => sumInt 4 (fun q1 => sumInt 4 (fun q2 => sumInt 4 (fun q3 => g q0 q1 q2 q3)))) =
      sumInt 256 (fun t => g ((t / 64) % 4) ((t / 16) % 4) ((t / 4) % 4) (t % 4)) := by
    rw [show (256 : Nat) = 64 * 4 by rfl, sumInt_mul_four 64]
    apply sumInt_congr; intro q0 hq0
    rw [show (64 : Nat) = 16 * 4 by rfl, sumInt_mul_four 16]
    apply sumInt_congr; intro q1 hq1
    rw [show (16 : Nat) = 4 * 4 by rfl, sumInt_mul_four 4]
    apply sumInt_congr; intro q2 hq2
    apply sumInt_congr; intro q3 hq3
    have e0 : (q3 + 4 * q2 + 16 * q1 + 64 * q0) / 64 % 4 = q0 := by omega
    have e1 : (q3 + 4 * q2 + 16 * q1 + 64 * q0) / 16 % 4 = q1 := by omega
    have e2 : (q3 + 4 * q2 + 16 * q1 + 64 * q0) / 4 % 4 = q2 := by omega
    have e3 : (q3 + 4 * q2 + 16 * q1 + 64 * q0) % 4 = q3 := by omega
    rw [e0, e1, e2, e3]
  have flat_xd : sumInt 16 (fun d => sumInt 16 (fun x =>
      g (qFromXD x d 0) (qFromXD x d 1) (qFromXD x d 2) (qFromXD x d 3))) =
      sumInt 256 (fun s =>
        g (qFromXD (s % 16) (s / 16) 0) (qFromXD (s % 16) (s / 16) 1)
          (qFromXD (s % 16) (s / 16) 2) (qFromXD (s % 16) (s / 16) 3)) := by
    have hmul : ∀ k, sumInt (16 * k) (fun s =>
        g (qFromXD (s % 16) (s / 16) 0) (qFromXD (s % 16) (s / 16) 1)
          (qFromXD (s % 16) (s / 16) 2) (qFromXD (s % 16) (s / 16) 3)) =
      sumInt k (fun d => sumInt 16 (fun x =>
        g (qFromXD ((x + 16 * d) % 16) ((x + 16 * d) / 16) 0)
          (qFromXD ((x + 16 * d) % 16) ((x + 16 * d) / 16) 1)
          (qFromXD ((x + 16 * d) % 16) ((x + 16 * d) / 16) 2)
          (qFromXD ((x + 16 * d) % 16) ((x + 16 * d) / 16) 3))) := by
      intro k; induction k with
      | zero => simp [sumInt]
      | succ k ih =>
        rw [Nat.mul_succ, sumInt_add_split, ih]
        conv => rhs; rw [sumInt_succ]
        congr 1; apply sumInt_congr; intro x _; rw [Nat.add_comm]
    rw [show (256 : Nat) = 16 * 16 by rfl, hmul 16]
    apply sumInt_congr; intro d hd; apply sumInt_congr; intro x hx
    have h1 : (x + 16 * d) % 16 = x := by omega
    have h2 : (x + 16 * d) / 16 = d := by omega
    rw [h1, h2]
  rw [flat_q, flat_xd]
  have hfwd_lt : ∀ s, s < 256 → fwdXD s < 256 := fun s hs =>
    of_decide_eq_true (of_all256 (p := fun u => decide (fwdXD u < 256)) (by decide) s hs)
  have hinv_lt : ∀ t, t < 256 → invXD t < 256 := fun t ht =>
    of_decide_eq_true (of_all256 (p := fun u => decide (invXD u < 256)) (by decide) t ht)
  have hli : ∀ s, s < 256 → invXD (fwdXD s) = s := fun s hs =>
    of_decide_eq_true (of_all256 (p := fun u => decide (invXD (fwdXD u) = u)) (by decide) s hs)
  have hri : ∀ t, t < 256 → fwdXD (invXD t) = t := fun t ht =>
    of_decide_eq_true (of_all256 (p := fun u => decide (fwdXD (invXD u) = u)) (by decide) t ht)
  rw [← sumInt_bij 256 fwdXD invXD hfwd_lt hinv_lt hli hri]
  apply sumInt_congr; intro s hs
  have hv : (fwdXD s / 64) % 4 = qFromXD (s % 16) (s / 16) 0 ∧
      (fwdXD s / 16) % 4 = qFromXD (s % 16) (s / 16) 1 ∧
      (fwdXD s / 4) % 4 = qFromXD (s % 16) (s / 16) 2 ∧
      fwdXD s % 4 = qFromXD (s % 16) (s / 16) 3 :=
    of_decide_eq_true (of_all256 (p := fun u => decide (
      (fwdXD u / 64) % 4 = qFromXD (u % 16) (u / 16) 0 ∧
      (fwdXD u / 16) % 4 = qFromXD (u % 16) (u / 16) 1 ∧
      (fwdXD u / 4) % 4 = qFromXD (u % 16) (u / 16) 2 ∧
      fwdXD u % 4 = qFromXD (u % 16) (u / 16) 3)) (by decide) s hs)
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-- **EXACT MSB TRANSFER STEP**: `carrySubSum (r + 1) J C = P_fast (fun J' => carrySubSum r J' C) J`. -/
theorem carrySubSum_step (r J C : Nat) (_hJ : J < 256) :
    carrySubSum (r + 1) J C = P_fast (fun J' => carrySubSum r J' C) J := by
  have hp := packMSB_props r
  have hpow4 : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
    have : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [this, Nat.pow_add]
  unfold carrySubSum
  rw [← sumInt_bij (2 ^ (2 * (r + 1))) (unpackMSB r) (packMSB r) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1]
  conv => lhs; arg 2; ext w0; rw [← sumInt_bij (2 ^ (2 * (r + 1))) (unpackMSB r) (packMSB r) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1]
  conv => lhs; arg 2; ext w0; arg 2; ext w1; rw [← sumInt_bij (2 ^ (2 * (r + 1))) (unpackMSB r) (packMSB r) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1]
  conv => lhs; arg 2; ext w0; arg 2; ext w1; arg 2; ext w2; rw [← sumInt_bij (2 ^ (2 * (r + 1))) (unpackMSB r) (packMSB r) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1]
  simp only [hpow4]
  rw [sumInt_mul_four]
  conv => lhs; arg 2; ext q0; arg 2; ext lo0; rw [sumInt_mul_four]
  conv => lhs; arg 2; ext q0; arg 2; ext lo0; arg 2; ext q1; arg 2; ext lo1; rw [sumInt_mul_four]
  conv => lhs; arg 2; ext q0; arg 2; ext lo0; arg 2; ext q1; arg 2; ext lo1; arg 2; ext q2; arg 2; ext lo2; rw [sumInt_mul_four]
  conv => lhs; arg 2; ext q0; rw [sumInt_swap]
  conv => lhs; arg 2; ext q0; arg 2; ext q1; arg 2; ext lo0; rw [sumInt_swap]
  conv => lhs; arg 2; ext q0; arg 2; ext q1; rw [sumInt_swap]
  conv => lhs; arg 2; ext q0; arg 2; ext q1; arg 2; ext q2; arg 2; ext lo0; arg 2; ext lo1; rw [sumInt_swap]
  conv => lhs; arg 2; ext q0; arg 2; ext q1; arg 2; ext q2; arg 2; ext lo0; rw [sumInt_swap]
  conv => lhs; arg 2; ext q0; arg 2; ext q1; arg 2; ext q2; rw [sumInt_swap]
  rw [sumInt_q4_to_xd]
  unfold P_fast
  rw [← sumInt_scale_left]
  apply sumInt_congr; intro d hd
  have hinner : sumInt 16 (fun x =>
      sumInt (2 ^ (2 * r)) (fun lo0 => sumInt (2 ^ (2 * r)) (fun lo1 =>
        sumInt (2 ^ (2 * r)) (fun lo2 => sumInt (2 ^ (2 * r)) (fun lo3 =>
          carryCubeSign (r + 1) J C
            (unpackMSB r (lo0 + 2 ^ (2 * r) * qFromXD x d 0))
            (unpackMSB r (lo1 + 2 ^ (2 * r) * qFromXD x d 1))
            (unpackMSB r (lo2 + 2 ^ (2 * r) * qFromXD x d 2))
            (unpackMSB r (lo3 + 2 ^ (2 * r) * qFromXD x d 3))))))) =
      sumInt 16 (fun x => signPar8 ((J &&& (255 ^^^ rmCode d)) &&& rmCode x)) *
      carrySubSum r (J &&& rmCode d) C := by
    have h1 : sumInt 16 (fun x => signPar8 ((J &&& (255 ^^^ rmCode d)) &&& rmCode x)) *
        carrySubSum r (J &&& rmCode d) C =
        sumInt 16 (fun x => signPar8 ((J &&& (255 ^^^ rmCode d)) &&& rmCode x) *
          carrySubSum r (J &&& rmCode d) C) := by
      rw [Int.mul_comm, ← sumInt_scale_left]; apply sumInt_congr; intro x _; exact Int.mul_comm _ _
    rw [h1]; apply sumInt_congr; intro x hx
    unfold carrySubSum
    rw [← sumInt_scale_left]; apply sumInt_congr; intro lo0 hlo0
    rw [← sumInt_scale_left]; apply sumInt_congr; intro lo1 hlo1
    rw [← sumInt_scale_left]; apply sumInt_congr; intro lo2 hlo2
    rw [← sumInt_scale_left]; apply sumInt_congr; intro lo3 hlo3
    exact carryCubeSign_succ_factor r J C lo0 lo1 lo2 lo3 x d hlo0 hlo1 hlo2 hlo3 hx hd
  rw [hinner]
  have hKlt : J &&& (255 ^^^ rmCode d) < 256 := by
    have h255 : 255 ^^^ rmCode d < 256 := Nat.xor_lt_two_pow (n := 8) (by decide) (rmCode_lt d hd)
    exact Nat.and_lt_two_pow (n := 8) J h255
  rw [rmCode_self_dual _ hKlt]
  split
  · rfl
  · simp

/-- **GENERAL REED-MULLER `RM(1, 3)` CARRY-SPECTRUM THEOREM (`ALL r, J < 256, C`)**:
    `105 * carrySubSum r J C = E256 v_C J * 256^r + E128 v_C J * 128^r + E64 v_C J * 64^r + E32 v_C J * 32^r + E16 v_C J * 16^r`. -/
theorem carrySubSum_spectral (r J C : Nat) (hJ : J < 256) :
    105 * carrySubSum r J C =
      E256 (fun K => signPar8 (K &&& C)) J * (256 : Int) ^ r +
      E128 (fun K => signPar8 (K &&& C)) J * (128 : Int) ^ r +
      E64  (fun K => signPar8 (K &&& C)) J * (64 : Int) ^ r +
      E32  (fun K => signPar8 (K &&& C)) J * (32 : Int) ^ r +
      E16  (fun K => signPar8 (K &&& C)) J * (16 : Int) ^ r :=
  P_fast_iter_spectral (fun K => signPar8 (K &&& C)) (fun r' J' => carrySubSum r' J' C)
    (fun J' _ => carrySubSum_zero J' C)
    (fun r' J' hJ' => carrySubSum_step r' J' C hJ')
    r J hJ

-- ============================================================================
-- SECTION 4: CONNECTING `transRedFn (r + 1)` TO `carrySubSum r` & CLOSED FORM
-- ============================================================================

def unpackBot3 (r w : Nat) : Nat :=
  let bot := w % 8
  let hi := w / 8
  let S := bot % 2
  let u0 := (bot / 2) % 2
  let v0 := (bot / 4) % 2
  let u_hi := hi % 2 ^ r
  let v_hi := hi / 2 ^ r
  (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S

def packBot3 (r z : Nat) : Nat :=
  let z_lo := z % 2 ^ (2 * (r + 1))
  let S := z / 2 ^ (2 * (r + 1))
  let u := z_lo % 2 ^ (r + 1)
  let v := z_lo / 2 ^ (r + 1)
  let bot := S + 2 * (u % 2) + 4 * (v % 2)
  let hi := (u / 2) + 2 ^ r * (v / 2)
  bot + 8 * hi

private theorem testBit_unpackBot3 (r w i : Nat) (hw : w < 2 ^ (2 * r + 3)) :
    (unpackBot3 r w).testBit i =
      if i = 0 then w.testBit 1
      else if i < r + 1 then w.testBit (i + 2)
      else if i = r + 1 then w.testBit 2
      else if i < 2 * (r + 1) then w.testBit (i + 1)
      else if i = 2 * (r + 1) then w.testBit 0
      else false := by
  have hpow2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hpow8 : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by
    rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
  have hpowr : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2r2 : 2 ^ (2 * (r + 1)) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← Nat.pow_add]; congr 1; omega
  unfold unpackBot3; dsimp only
  let bot := w % 8; let hi := w / 8
  have hbot : bot < 8 := Nat.mod_lt _ (by decide)
  have hhi : hi < 2 ^ (2 * r) := Nat.div_lt_of_lt_mul (by rw [← hpow8]; exact hw)
  let S := bot % 2; let u0 := (bot / 2) % 2; let v0 := (bot / 4) % 2
  let u_hi := hi % 2 ^ r; let v_hi := hi / 2 ^ r
  have hS : S < 2 := Nat.mod_lt _ (by decide)
  have hu0 : u0 < 2 := Nat.mod_lt _ (by decide)
  have hv0 : v0 < 2 := Nat.mod_lt _ (by decide)
  have hu_hi : u_hi < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv_hi : v_hi < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpow2r]; exact hhi)
  have hu_lt : u0 + 2 * u_hi < 2 ^ (r + 1) := by rw [hpowr]; omega
  have hv_lt : v0 + 2 * v_hi < 2 ^ (r + 1) := by rw [hpowr]; omega
  have hlo_lt : (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) < 2 ^ (2 * (r + 1)) := by
    rw [hpow2r2]
    have h1 : v0 + 2 * v_hi + 1 ≤ 2 ^ (r + 1) := hv_lt
    have h2 := Nat.mul_le_mul_left (2 ^ (r + 1)) h1
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hw_eq : w = bot + 2 ^ 3 * hi := by
    dsimp only [bot, hi]; have := Nat.div_add_mod w 8; omega
  have hhi_eq : hi = u_hi + 2 ^ r * v_hi := by
    dsimp only [u_hi, v_hi]; have := Nat.div_add_mod hi (2 ^ r); omega
  change (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) + 2 ^ (2 * (r + 1)) * S).testBit i = _
  rw [testBit_add_mul_pow2 hlo_lt]
  by_cases hlt2 : i < 2 * (r + 1)
  · simp only [hlt2, ↓reduceIte]
    rw [testBit_add_mul_pow2 hu_lt]
    by_cases hlt1 : i < r + 1
    · simp only [hlt1, ↓reduceIte]
      rw [show (2 : Nat) * u_hi = 2 ^ 1 * u_hi by simp, testBit_add_mul_pow2 (p := 1) (by omega : u0 < 2 ^ 1)]
      by_cases hi0 : i = 0
      · subst hi0; simp only [Nat.zero_lt_one, ↓reduceIte, hw_eq, testBit_add_mul_pow2 (p := 3) hbot,
                               show (1 : Nat) < 3 by decide]
        rcases lt8 hbot with h | h | h | h | h | h | h | h <;> simp only [u0, h] <;> decide
      · have hge1 : ¬ (i < 1) := by omega
        simp only [hi0, hge1, ↓reduceIte, hw_eq, testBit_add_mul_pow2 (p := 3) hbot,
                   show ¬ (i + 2 < 3) by omega, hhi_eq, testBit_add_mul_pow2 hu_hi,
                   show i + 2 - 3 = i - 1 by omega, show i - 1 < r by omega]
    · simp only [hlt1, ↓reduceIte]
      rw [show (2 : Nat) * v_hi = 2 ^ 1 * v_hi by simp, testBit_add_mul_pow2 (p := 1) (by omega : v0 < 2 ^ 1)]
      by_cases hi1 : i = r + 1
      · subst hi1; have hne0 : r + 1 ≠ 0 := by omega
        simp only [hne0, Nat.sub_self, Nat.zero_lt_one, ↓reduceIte,
                   hw_eq, testBit_add_mul_pow2 (p := 3) hbot, show (2 : Nat) < 3 by decide]
        rcases lt8 hbot with h | h | h | h | h | h | h | h <;> simp only [v0, h] <;> decide
      · have hne0 : i ≠ 0 := by omega
        have hge1 : ¬ (i - (r + 1) < 1) := by omega
        simp only [hne0, hi1, hge1, ↓reduceIte, hw_eq, testBit_add_mul_pow2 (p := 3) hbot,
                   show ¬ (i + 1 < 3) by omega, hhi_eq, testBit_add_mul_pow2 hu_hi,
                   show ¬ (i + 1 - 3 < r) by omega, show i + 1 - 3 - r = i - (r + 1) - 1 by omega]
  · have hne0 : i ≠ 0 := by omega
    have hge1 : ¬ (i < r + 1) := by omega
    have hne1 : i ≠ r + 1 := by omega
    simp only [hne0, hge1, hne1, hlt2, ↓reduceIte]
    by_cases hi2 : i = 2 * (r + 1)
    · subst hi2
      simp only [Nat.sub_self, ↓reduceIte, hw_eq, testBit_add_mul_pow2 (p := 3) hbot, show (0 : Nat) < 3 by decide]
      rcases lt8 hbot with h | h | h | h | h | h | h | h <;> simp only [S, h] <;> decide
    · simp only [hi2, ↓reduceIte]
      have hge1 : 1 ≤ i - 2 * (r + 1) := by
        have hgt : 2 * (r + 1) < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt2) (Ne.symm hi2)
        exact Nat.sub_pos_of_lt hgt
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (n := 2) (by decide) hge1))

private theorem unpackBot3_props (r : Nat) :
    (∀ w, w < 2 ^ (2 * r + 3) → unpackBot3 r w < 2 ^ (2 * r + 3)) ∧
    (∀ z, z < 2 ^ (2 * r + 3) → packBot3 r z < 2 ^ (2 * r + 3)) ∧
    (∀ w, w < 2 ^ (2 * r + 3) → packBot3 r (unpackBot3 r w) = w) ∧
    (∀ z, z < 2 ^ (2 * r + 3) → unpackBot3 r (packBot3 r z) = z) ∧
    (∀ w1 w2, w1 < 2 ^ (2 * r + 3) → w2 < 2 ^ (2 * r + 3) →
      unpackBot3 r (w1 ^^^ w2) = unpackBot3 r w1 ^^^ unpackBot3 r w2) := by
  have hpow2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hpow8 : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by
    rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
  have hpowr : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2r2 : 2 ^ (2 * (r + 1)) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2r3 : 2 ^ (2 * r + 3) = 2 ^ (2 * (r + 1)) * 2 := by
    have : 2 * r + 3 = 2 * (r + 1) + 1 := by omega
    rw [this, Nat.pow_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; unfold unpackBot3; dsimp only
    have hhi : w / 8 < 2 ^ (2 * r) := Nat.div_lt_of_lt_mul (by rw [← hpow8]; exact hw)
    have hu_hi : w / 8 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv_hi : w / 8 / 2 ^ r < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpow2r]; exact hhi)
    have hu_lt : w % 8 / 2 % 2 + 2 * (w / 8 % 2 ^ r) < 2 ^ (r + 1) := by rw [hpowr]; omega
    have hv_lt : w % 8 / 4 % 2 + 2 * (w / 8 / 2 ^ r) < 2 ^ (r + 1) := by rw [hpowr]; omega
    have hlo_lt : (w % 8 / 2 % 2 + 2 * (w / 8 % 2 ^ r)) + 2 ^ (r + 1) * (w % 8 / 4 % 2 + 2 * (w / 8 / 2 ^ r)) < 2 ^ (2 * (r + 1)) := by
      rw [hpow2r2]
      have h1 : w % 8 / 4 % 2 + 2 * (w / 8 / 2 ^ r) + 1 ≤ 2 ^ (r + 1) := hv_lt
      have h2 := Nat.mul_le_mul_left (2 ^ (r + 1)) h1
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hS : w % 8 % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hpow2r3]; rcases lt2 hS with h | h <;> rw [h] <;> omega
  · intro z hz; unfold packBot3; dsimp only
    have hz_lo : z % 2 ^ (2 * (r + 1)) < 2 ^ (2 * (r + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hS : z / 2 ^ (2 * (r + 1)) < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow2r3]; exact hz)
    have hu : z % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv : z % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.div_lt_of_lt_mul (by rw [← hpow2r2]; exact hz_lo)
    have hu2 : z % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpowr]; exact hu)
    have hv2 : z % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpowr]; exact hv)
    have hhi : z % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) / 2 + 2 ^ r * (z % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) / 2) < 2 ^ (2 * r) := by
      rw [hpow2r]
      have h1 : z % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) / 2 + 1 ≤ 2 ^ r := hv2
      have h2 := Nat.mul_le_mul_left (2 ^ r) h1
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    rw [hpow8]; omega
  · intro w hw; unfold packBot3 unpackBot3; dsimp only
    let bot := w % 8; let hi := w / 8
    have hbot : bot < 8 := Nat.mod_lt _ (by decide)
    have hhi : hi < 2 ^ (2 * r) := Nat.div_lt_of_lt_mul (by rw [← hpow8]; exact hw)
    let S := bot % 2; let u0 := (bot / 2) % 2; let v0 := (bot / 4) % 2
    let u_hi := hi % 2 ^ r; let v_hi := hi / 2 ^ r
    have hu_hi : u_hi < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv_hi : v_hi < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpow2r]; exact hhi)
    have hu_lt : u0 + 2 * u_hi < 2 ^ (r + 1) := by rw [hpowr]; dsimp only [u0]; omega
    have hv_lt : v0 + 2 * v_hi < 2 ^ (r + 1) := by rw [hpowr]; dsimp only [v0]; omega
    have hlo_lt : (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) < 2 ^ (2 * (r + 1)) := by
      rw [hpow2r2]
      have h1 : v0 + 2 * v_hi + 1 ≤ 2 ^ (r + 1) := hv_lt
      have h2 := Nat.mul_le_mul_left (2 ^ (r + 1)) h1
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hmod1 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) =
        (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hdiv1 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) / 2 ^ (2 * (r + 1)) = S := by
      rw [Nat.add_comm _ (2 ^ (2 * (r + 1)) * S), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
    have hmod2 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) % 2 ^ (r + 1) = u0 + 2 * u_hi := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
    have hdiv2 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) / 2 ^ (r + 1) = v0 + 2 * v_hi := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt, Nat.add_zero]
    change ((((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) / 2 ^ (2 * (r + 1))) +
        2 * (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) % 2) +
        4 * (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) % 2)) +
        8 * (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) / 2 +
          2 ^ r * (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) / 2)) = w
    rw [hmod1, hdiv1, hmod2, hdiv2]
    have hm_u : (u0 + 2 * u_hi) % 2 = u0 := by dsimp only [u0]; omega
    have hd_u : (u0 + 2 * u_hi) / 2 = u_hi := by dsimp only [u0]; omega
    have hm_v : (v0 + 2 * v_hi) % 2 = v0 := by dsimp only [v0]; omega
    have hd_v : (v0 + 2 * v_hi) / 2 = v_hi := by dsimp only [v0]; omega
    rw [hm_u, hd_u, hm_v, hd_v]
    have hbot_eq : S + 2 * u0 + 4 * v0 = bot := by dsimp only [S, u0, v0]; omega
    have hhi_eq : u_hi + 2 ^ r * v_hi = hi := by dsimp only [u_hi, v_hi]; have := Nat.div_add_mod hi (2 ^ r); omega
    rw [hbot_eq, hhi_eq]; dsimp only [bot, hi]; omega
  · intro z hz; unfold unpackBot3 packBot3; dsimp only
    let z_lo := z % 2 ^ (2 * (r + 1)); let S := z / 2 ^ (2 * (r + 1))
    have hz_lo : z_lo < 2 ^ (2 * (r + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hS : S < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow2r3]; exact hz)
    let u := z_lo % 2 ^ (r + 1); let v := z_lo / 2 ^ (r + 1)
    have hu : u < 2 ^ (r + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv : v < 2 ^ (r + 1) := Nat.div_lt_of_lt_mul (by rw [← hpow2r2]; exact hz_lo)
    have hu2 : u / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpowr]; exact hu)
    have hv2 : v / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpowr]; exact hv)
    let bot := S + 2 * (u % 2) + 4 * (v % 2)
    let hi := u / 2 + 2 ^ r * (v / 2)
    have hbot : bot < 8 := by dsimp only [bot]; omega
    have hmod8 : (bot + 8 * hi) % 8 = bot := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbot]
    have hdiv8 : (bot + 8 * hi) / 8 = hi := by
      rw [Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hbot, Nat.add_zero]
    have hmod_r : hi % 2 ^ r = u / 2 := by dsimp only [hi]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu2]
    have hdiv_r : hi / 2 ^ r = v / 2 := by
      dsimp only [hi]; rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu2, Nat.add_zero]
    change (((bot + 8 * hi) % 8 / 2 % 2 + 2 * ((bot + 8 * hi) / 8 % 2 ^ r)) +
        2 ^ (r + 1) * ((bot + 8 * hi) % 8 / 4 % 2 + 2 * ((bot + 8 * hi) / 8 / 2 ^ r)) +
        2 ^ (2 * (r + 1)) * ((bot + 8 * hi) % 8 % 2)) = z
    rw [hmod8, hdiv8, hmod_r, hdiv_r]
    have hu0 : u % 2 < 2 := Nat.mod_lt _ (by decide)
    have hv0 : v % 2 < 2 := Nat.mod_lt _ (by decide)
    have hbS : bot % 2 = S := by
      rcases lt2 hS with hs | hs <;> rcases lt2 hu0 with hu' | hu' <;> rcases lt2 hv0 with hv' | hv' <;> simp [bot, hs, hu', hv']
    have hbu : bot / 2 % 2 = u % 2 := by
      rcases lt2 hS with hs | hs <;> rcases lt2 hu0 with hu' | hu' <;> rcases lt2 hv0 with hv' | hv' <;> simp [bot, hs, hu', hv']
    have hbv : bot / 4 % 2 = v % 2 := by
      rcases lt2 hS with hs | hs <;> rcases lt2 hu0 with hu' | hu' <;> rcases lt2 hv0 with hv' | hv' <;> simp [bot, hs, hu', hv']
    rw [hbS, hbu, hbv]
    have hu_eq : u % 2 + 2 * (u / 2) = u := by omega
    have hv_eq : v % 2 + 2 * (v / 2) = v := by omega
    have hz1 : u + 2 ^ (r + 1) * v = z_lo := by dsimp only [u, v]; have := Nat.div_add_mod z_lo (2 ^ (r + 1)); omega
    have hz2 : z_lo + 2 ^ (2 * (r + 1)) * S = z := by dsimp only [z_lo, S]; have := Nat.div_add_mod z (2 ^ (2 * (r + 1))); omega
    rw [hu_eq, hv_eq, hz1, hz2]
  · intro w1 w2 hw1 hw2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_unpackBot3 r (w1 ^^^ w2) i (Nat.xor_lt_two_pow hw1 hw2),
        testBit_unpackBot3 r w1 i hw1, testBit_unpackBot3 r w2 i hw2]
    by_cases h0 : i = 0
    · simp [h0, Nat.testBit_xor]
    · by_cases h1 : i < r + 1
      · simp [h0, h1, Nat.testBit_xor]
      · by_cases h2 : i = r + 1
        · subst h2; simp [Nat.lt_irrefl, Nat.testBit_xor]
        · by_cases h3 : i < 2 * (r + 1)
          · simp [h0, h1, h2, h3, Nat.testBit_xor]
          · by_cases h4 : i = 2 * (r + 1)
            · subst h4
              have hn0 : 2 * (r + 1) ≠ 0 := by omega
              have hn1 : ¬ (2 * (r + 1) < r + 1) := by omega
              have hn2 : 2 * (r + 1) ≠ r + 1 := by omega
              simp only [hn0, hn1, hn2, Nat.lt_irrefl, ↓reduceIte, Nat.testBit_xor]
            · simp [h0, h1, h2, h3, h4]

private def botSign (b0 b1 b2 b3 : Nat) : Int :=
  let f := fun eps =>
    let x := cubeCorner b0 b1 b2 b3 eps
    (x % 2) * ((x / 2) % 2) * ((x / 4) % 2)
  signBit (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7)

private def botIMask (b0 b1 b2 b3 : Nat) : Nat :=
  let g := fun eps =>
    let x := cubeCorner b0 b1 b2 b3 eps
    ((x % 2) + ((x / 2) % 2) * ((x / 4) % 2)) % 2
  g 0 + 2 * g 1 + 4 * g 2 + 8 * g 3 + 16 * g 4 + 32 * g 5 + 64 * g 6 + 128 * g 7

private def botCMask (b0 b1 b2 b3 : Nat) : Nat :=
  let g := fun eps =>
    let x := cubeCorner b0 b1 b2 b3 eps
    ((x / 2) % 2) * ((x / 4) % 2)
  g 0 + 2 * g 1 + 4 * g 2 + 8 * g 3 + 16 * g 4 + 32 * g 5 + 64 * g 6 + 128 * g 7

private theorem botIMask_lt (b0 b1 b2 b3 : Nat) : botIMask b0 b1 b2 b3 < 256 := by
  unfold botIMask; dsimp only; omega

private theorem signBit_transRedFn_unpackBot3 (r b hi : Nat) (hb : b < 8) (hhi : hi < 2 ^ (2 * r)) :
    let S := b % 2; let u0 := (b / 2) % 2; let v0 := (b / 4) % 2
    signBit (transRedFn (r + 1) (unpackBot3 r (b + 8 * hi))) =
    signBit (S * u0 * v0) *
    (if (S + u0 * v0) % 2 = 1 then signBit (carryInBit r (u0 * v0) hi) else 1) := by
  intro S u0 v0
  have hpow2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hpowr : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2r2 : 2 ^ (2 * (r + 1)) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hmod8 : (b + 8 * hi) % 8 = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hdiv8 : (b + 8 * hi) / 8 = hi := by
    rw [Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
  let u_hi := hi % 2 ^ r; let v_hi := hi / 2 ^ r
  have hu_hi : u_hi < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv_hi : v_hi < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [← hpow2r]; exact hhi)
  have hu_lt : u0 + 2 * u_hi < 2 ^ (r + 1) := by rw [hpowr]; dsimp only [u0]; omega
  have hv_lt : v0 + 2 * v_hi < 2 ^ (r + 1) := by rw [hpowr]; dsimp only [v0]; omega
  have hlo_lt : (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) < 2 ^ (2 * (r + 1)) := by
    rw [hpow2r2]
    have h1 : v0 + 2 * v_hi + 1 ≤ 2 ^ (r + 1) := hv_lt
    have h2 := Nat.mul_le_mul_left (2 ^ (r + 1)) h1
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hmod1 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) =
      (u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
  have hdiv1 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) / 2 ^ (2 * (r + 1)) = S := by
    rw [Nat.add_comm _ (2 ^ (2 * (r + 1)) * S), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
  have hmod2 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) % 2 ^ (r + 1) = u0 + 2 * u_hi := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
  have hdiv2 : ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) / 2 ^ (r + 1) = v0 + 2 * v_hi := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt, Nat.add_zero]
  have hc_eq : addCarryFn (r + 1) ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi)) = carryInBit r (u0 * v0) hi := by
    unfold addCarryFn carryInBit; rw [hmod2, hdiv2, hpowr]
    change (if (u0 + 2 * u_hi) + (v0 + 2 * v_hi) ≥ 2 * 2 ^ r then 1 else 0) =
           (if u_hi + v_hi + u0 * v0 ≥ 2 ^ r then 1 else 0)
    have hiff : 2 * 2 ^ r ≤ u0 + 2 * u_hi + (v0 + 2 * v_hi) ↔ 2 ^ r ≤ u_hi + v_hi + u0 * v0 := by
      rcases lt2 (Nat.mod_lt (b / 2) (by decide)) with h1 | h1 <;>
      rcases lt2 (Nat.mod_lt (b / 4) (by decide)) with h2 | h2 <;>
      simp only [u0, v0, h1, h2] <;> omega
    by_cases h : 2 ^ r ≤ u_hi + v_hi + u0 * v0
    · simp [h, hiff.mpr h]
    · have h' : ¬ (2 * 2 ^ r ≤ u0 + 2 * u_hi + (v0 + 2 * v_hi)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  unfold transRedFn unpackBot3
  simp only [hmod8, hdiv8]
  change signBit ((
      ((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) / 2 ^ (2 * (r + 1)) *
      ((((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) % 2) *
       (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) % 2) +
       addCarryFn (r + 1) (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)))) +
      (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) % 2 ^ (r + 1) % 2) *
      (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)) / 2 ^ (r + 1) % 2) *
      addCarryFn (r + 1) (((u0 + 2 * u_hi) + 2 ^ (r + 1) * (v0 + 2 * v_hi) + 2 ^ (2 * (r + 1)) * S) % 2 ^ (2 * (r + 1)))) % 2) = _
  rw [hmod1, hdiv1, hmod2, hdiv2, hc_eq]
  have hm_u : (u0 + 2 * u_hi) % 2 = u0 := by dsimp only [u0]; omega
  have hm_v : (v0 + 2 * v_hi) % 2 = v0 := by dsimp only [v0]; omega
  rw [hm_u, hm_v]
  rcases lt2 (Nat.mod_lt b (by decide)) with hS | hS <;>
  rcases lt2 (Nat.mod_lt (b / 2) (by decide)) with hu | hu <;>
  rcases lt2 (Nat.mod_lt (b / 4) (by decide)) with hv | hv <;>
  simp [S, u0, v0, hS, hu, hv, signBit] <;> omega

private theorem sumInt_mul_eight (M : Nat) (f : Nat → Int) :
    sumInt (8 * M) f = sumInt 8 (fun b => sumInt M (fun hi => f (b + 8 * hi))) := by
  have h1 : ∀ k, sumInt (8 * k) f = sumInt k (fun hi => sumInt 8 (fun b => f (b + 8 * hi))) := by
    intro k; induction k with
    | zero => simp [sumInt]
    | succ k ih =>
      rw [Nat.mul_succ, sumInt_add_split, ih]
      conv => rhs; rw [sumInt_succ]
      congr 1; apply sumInt_congr; intro b _; rw [Nat.add_comm]
  rw [h1 M, sumInt_swap]

private theorem cubeCorner_add_eight (b0 b1 b2 b3 h0 h1 h2 h3 eps : Nat)
    (hb0 : b0 < 8) (hb1 : b1 < 8) (hb2 : b2 < 8) (hb3 : b3 < 8) :
    cubeCorner (b0 + 8 * h0) (b1 + 8 * h1) (b2 + 8 * h2) (b3 + 8 * h3) eps =
    cubeCorner b0 b1 b2 b3 eps + 8 * cubeCorner h0 h1 h2 h3 eps := by
  have hxor : ∀ a1 a2 c1 c2, a1 < 8 → a2 < 8 →
      (a1 + 8 * c1) ^^^ (a2 + 8 * c2) = (a1 ^^^ a2) + 8 * (c1 ^^^ c2) := by
    intro a1 a2 c1 c2 ha1 ha2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    have hlt : a1 ^^^ a2 < 8 := Nat.xor_lt_two_pow (n := 3) ha1 ha2
    rw [show (8 : Nat) = 2 ^ 3 by decide, testBit_add_mul_pow2 ha1,
        testBit_add_mul_pow2 ha2, testBit_add_mul_pow2 hlt]
    by_cases hi : i < 3 <;> simp [hi, Nat.testBit_xor]
  unfold cubeCorner
  have ht1 : (if eps % 2 = 1 then b1 + 8 * h1 else 0) = (if eps % 2 = 1 then b1 else 0) + 8 * (if eps % 2 = 1 then h1 else 0) := by split <;> simp
  have ht2 : (if (eps / 2) % 2 = 1 then b2 + 8 * h2 else 0) = (if (eps / 2) % 2 = 1 then b2 else 0) + 8 * (if (eps / 2) % 2 = 1 then h2 else 0) := by split <;> simp
  have ht3 : (if (eps / 4) % 2 = 1 then b3 + 8 * h3 else 0) = (if (eps / 4) % 2 = 1 then b3 else 0) + 8 * (if (eps / 4) % 2 = 1 then h3 else 0) := by split <;> simp
  have hl1 : (if eps % 2 = 1 then b1 else 0) < 8 := by split; exact hb1; decide
  have hl2 : (if (eps / 2) % 2 = 1 then b2 else 0) < 8 := by split; exact hb2; decide
  have hl3 : (if (eps / 4) % 2 = 1 then b3 else 0) < 8 := by split; exact hb3; decide
  rw [ht1, ht2, ht3, hxor _ _ _ _ hb0 hl1, hxor _ _ _ _ (Nat.xor_lt_two_pow (n := 3) hb0 hl1) hl2,
      hxor _ _ _ _ (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) hb0 hl1) hl2) hl3]

/-- Exact bridge from `gowers3Sum (2 * (r + 1) + 1) (transRedFn (r + 1))` to `carrySubSum r`. -/
theorem gowers3Sum_transRedFn_eq_botSum (r : Nat) :
    gowers3Sum (2 * (r + 1) + 1) (transRedFn (r + 1)) =
    sumInt 8 (fun b0 => sumInt 8 (fun b1 => sumInt 8 (fun b2 => sumInt 8 (fun b3 =>
      botSign b0 b1 b2 b3 * carrySubSum r (botIMask b0 b1 b2 b3) (botCMask b0 b1 b2 b3))))) := by
  have h2r3 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
  rw [h2r3]
  have hp := unpackBot3_props r
  have hpow8 : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by
    rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
  unfold gowers3Sum
  rw [← sumInt_bij (2 ^ (2 * r + 3)) (unpackBot3 r) (packBot3 r) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1]
  conv => lhs; arg 2; ext w0; rw [← sumInt_bij (2 ^ (2 * r + 3)) (unpackBot3 r) (packBot3 r) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1]
  conv => lhs; arg 2; ext w0; arg 2; ext w1; rw [← sumInt_bij (2 ^ (2 * r + 3)) (unpackBot3 r) (packBot3 r) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1]
  conv => lhs; arg 2; ext w0; arg 2; ext w1; arg 2; ext w2; rw [← sumInt_bij (2 ^ (2 * r + 3)) (unpackBot3 r) (packBot3 r) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1]
  simp only [hpow8]
  rw [sumInt_mul_eight]
  conv => lhs; arg 2; ext b0; arg 2; ext h0; rw [sumInt_mul_eight]
  conv => lhs; arg 2; ext b0; arg 2; ext h0; arg 2; ext b1; arg 2; ext h1; rw [sumInt_mul_eight]
  conv => lhs; arg 2; ext b0; arg 2; ext h0; arg 2; ext b1; arg 2; ext h1; arg 2; ext b2; arg 2; ext h2; rw [sumInt_mul_eight]
  conv => lhs; arg 2; ext b0; rw [sumInt_swap]
  conv => lhs; arg 2; ext b0; arg 2; ext b1; arg 2; ext h0; rw [sumInt_swap]
  conv => lhs; arg 2; ext b0; arg 2; ext b1; rw [sumInt_swap]
  conv => lhs; arg 2; ext b0; arg 2; ext b1; arg 2; ext b2; arg 2; ext h0; arg 2; ext h1; rw [sumInt_swap]
  conv => lhs; arg 2; ext b0; arg 2; ext b1; arg 2; ext b2; arg 2; ext h0; rw [sumInt_swap]
  conv => lhs; arg 2; ext b0; arg 2; ext b1; arg 2; ext b2; rw [sumInt_swap]
  apply sumInt_congr; intro b0 hb0
  apply sumInt_congr; intro b1 hb1
  apply sumInt_congr; intro b2 hb2
  apply sumInt_congr; intro b3 hb3
  unfold carrySubSum
  rw [← sumInt_scale_left]; apply sumInt_congr; intro h0 hh0
  rw [← sumInt_scale_left]; apply sumInt_congr; intro h1 hh1
  rw [← sumInt_scale_left]; apply sumInt_congr; intro h2 hh2
  rw [← sumInt_scale_left]; apply sumInt_congr; intro h3 hh3
  have hwlt : ∀ b hi, b < 8 → hi < 2 ^ (2 * r) → b + 8 * hi < 2 ^ (2 * r + 3) := by
    intro b hi hb hhi; rw [hpow8]; omega
  have hw0 := hwlt b0 h0 hb0 hh0; have hw1 := hwlt b1 h1 hb1 hh1
  have hw2 := hwlt b2 h2 hb2 hh2; have hw3 := hwlt b3 h3 hb3 hh3
  have hlin : ∀ eps,
      cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                 (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) eps =
      unpackBot3 r (cubeCorner b0 b1 b2 b3 eps + 8 * cubeCorner h0 h1 h2 h3 eps) := by
    intro eps
    have h0u : unpackBot3 r 0 = 0 := by unfold unpackBot3; simp
    have ha1 : (if eps % 2 = 1 then unpackBot3 r (b1 + 8 * h1) else 0) =
        unpackBot3 r (if eps % 2 = 1 then b1 + 8 * h1 else 0) := by split; rfl; exact h0u.symm
    have ha2 : (if (eps / 2) % 2 = 1 then unpackBot3 r (b2 + 8 * h2) else 0) =
        unpackBot3 r (if (eps / 2) % 2 = 1 then b2 + 8 * h2 else 0) := by split; rfl; exact h0u.symm
    have ha3 : (if (eps / 4) % 2 = 1 then unpackBot3 r (b3 + 8 * h3) else 0) =
        unpackBot3 r (if (eps / 4) % 2 = 1 then b3 + 8 * h3 else 0) := by split; rfl; exact h0u.symm
    have hl1 : (if eps % 2 = 1 then b1 + 8 * h1 else 0) < 2 ^ (2 * r + 3) := by split; exact hw1; exact Nat.two_pow_pos _
    have hl2 : (if (eps / 2) % 2 = 1 then b2 + 8 * h2 else 0) < 2 ^ (2 * r + 3) := by split; exact hw2; exact Nat.two_pow_pos _
    have hl3 : (if (eps / 4) % 2 = 1 then b3 + 8 * h3 else 0) < 2 ^ (2 * r + 3) := by split; exact hw3; exact Nat.two_pow_pos _
    unfold cubeCorner
    rw [ha1, ha2, ha3, ← hp.2.2.2.2 _ _ hw0 hl1,
        ← hp.2.2.2.2 _ _ (Nat.xor_lt_two_pow hw0 hl1) hl2,
        ← hp.2.2.2.2 _ _ (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hw0 hl1) hl2) hl3]
    congr 1; exact cubeCorner_add_eight b0 b1 b2 b3 h0 h1 h2 h3 eps hb0 hb1 hb2 hb3
  have hderiv :
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b1 + 8 * h1))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b2 + 8 * h2))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b1 + 8 * h1) ^^^ unpackBot3 r (b2 + 8 * h2))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b3 + 8 * h3))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b1 + 8 * h1) ^^^ unpackBot3 r (b3 + 8 * h3))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b2 + 8 * h2) ^^^ unpackBot3 r (b3 + 8 * h3))) *
      signBit (transRedFn (r + 1) (unpackBot3 r (b0 + 8 * h0) ^^^ unpackBot3 r (b1 + 8 * h1) ^^^ unpackBot3 r (b2 + 8 * h2) ^^^ unpackBot3 r (b3 + 8 * h3))) =
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 0)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 1)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 2)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 3)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 4)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 5)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 6)) *
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) 7)) := by
    unfold cubeCorner; simp
  rw [hderiv]
  have hterm : ∀ eps : Nat, eps < 8 →
      let bc := cubeCorner b0 b1 b2 b3 eps
      let hc := cubeCorner h0 h1 h2 h3 eps
      signBit (transRedFn (r + 1) (cubeCorner (unpackBot3 r (b0 + 8 * h0)) (unpackBot3 r (b1 + 8 * h1))
                                              (unpackBot3 r (b2 + 8 * h2)) (unpackBot3 r (b3 + 8 * h3)) eps)) =
      signBit ((bc % 2) * ((bc / 2) % 2) * ((bc / 4) % 2)) *
      (if bit eps (botIMask b0 b1 b2 b3) = 1 then
        signBit (carryInBit r (bit eps (botCMask b0 b1 b2 b3)) hc)
       else 1) := by
    intro eps heps
    rw [hlin eps]
    have hbc : cubeCorner b0 b1 b2 b3 eps < 8 := cubeCorner_lt_two_pow (n := 3) hb0 hb1 hb2 hb3
    have hhc : cubeCorner h0 h1 h2 h3 eps < 2 ^ (2 * r) := cubeCorner_lt_two_pow hh0 hh1 hh2 hh3
    rw [signBit_transRedFn_unpackBot3 r _ _ hbc hhc]
    have hbit8 : ∀ g0 g1 g2 g3 g4 g5 g6 g7 : Nat, g0 < 2 → g1 < 2 → g2 < 2 → g3 < 2 → g4 < 2 → g5 < 2 → g6 < 2 → g7 < 2 →
        bit eps (g0 + 2 * g1 + 4 * g2 + 8 * g3 + 16 * g4 + 32 * g5 + 64 * g6 + 128 * g7) =
        if eps = 0 then g0 else if eps = 1 then g1 else if eps = 2 then g2 else if eps = 3 then g3
        else if eps = 4 then g4 else if eps = 5 then g5 else if eps = 6 then g6 else g7 := by
      intro g0 g1 g2 g3 g4 g5 g6 g7 h0 h1 h2 h3 h4 h5 h6 h7
      rcases lt8 heps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [bit_eq_div_mod] <;> omega
    have hbitI : bit eps (botIMask b0 b1 b2 b3) =
        ((cubeCorner b0 b1 b2 b3 eps % 2) + ((cubeCorner b0 b1 b2 b3 eps / 2) % 2) * ((cubeCorner b0 b1 b2 b3 eps / 4) % 2)) % 2 := by
      unfold botIMask
      rw [hbit8 _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      rcases lt8 heps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hbitC : bit eps (botCMask b0 b1 b2 b3) =
        ((cubeCorner b0 b1 b2 b3 eps / 2) % 2) * ((cubeCorner b0 b1 b2 b3 eps / 4) % 2) := by
      have hlt2 : ∀ x : Nat, ((x / 2) % 2) * ((x / 4) % 2) < 2 := fun x => by
        rcases lt2 (Nat.mod_lt (x / 2) (by decide)) with h1 | h1 <;>
        rcases lt2 (Nat.mod_lt (x / 4) (by decide)) with h2 | h2 <;> simp [h1, h2]
      unfold botCMask
      rw [hbit8 _ _ _ _ _ _ _ _ (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _) (hlt2 _)]
      rcases lt8 heps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hbitI, hbitC]
  rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
      hterm 4 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide)]
  unfold botSign carryCubeSign; simp only [signBit_add]; grind

private def sumBot4 (F : Nat → Nat → Nat → Nat → Int) : Int :=
  sumInt 8 (fun b0 => sumInt 8 (fun b1 => sumInt 8 (fun b2 => sumInt 8 (fun b3 => F b0 b1 b2 b3))))

private theorem sumBot4_add (F G : Nat → Nat → Nat → Nat → Int) :
    sumBot4 (fun b0 b1 b2 b3 => F b0 b1 b2 b3 + G b0 b1 b2 b3) = sumBot4 F + sumBot4 G := by
  unfold sumBot4; simp only [sumInt_add_fn]

private theorem sumBot4_scale_right (c : Int) (F : Nat → Nat → Nat → Nat → Int) :
    sumBot4 (fun b0 b1 b2 b3 => F b0 b1 b2 b3 * c) = sumBot4 F * c := by
  unfold sumBot4
  have h : ∀ N (f : Nat → Int), sumInt N (fun i => f i * c) = sumInt N f * c := by
    intro N f; rw [Int.mul_comm, ← sumInt_scale_left]; apply sumInt_congr; intro i _; exact Int.mul_comm _ _
  simp only [h]

private def coeff256 : Int :=
  sumBot4 (fun b0 b1 b2 b3 => botSign b0 b1 b2 b3 * E256 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3))

private def coeff128 : Int :=
  sumBot4 (fun b0 b1 b2 b3 => botSign b0 b1 b2 b3 * E128 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3))

private def coeff64 : Int :=
  sumBot4 (fun b0 b1 b2 b3 => botSign b0 b1 b2 b3 * E64 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3))

private def coeff32 : Int :=
  sumBot4 (fun b0 b1 b2 b3 => botSign b0 b1 b2 b3 * E32 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3))

private def coeff16 : Int :=
  sumBot4 (fun b0 b1 b2 b3 => botSign b0 b1 b2 b3 * E16 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3))

private theorem botIMask_pop8_even (b0 b1 b2 b3 : Nat) (h0 : b0 < 8) (h1 : b1 < 8) (h2 : b2 < 8) (h3 : b3 < 8) :
    pop8 (botIMask b0 b1 b2 b3) % 2 = 0 :=
  of_decide_eq_true (of_all8 (of_all8 (of_all8 (of_all8 (p := fun a0 => all8 (fun a1 => all8 (fun a2 => all8 (fun a3 =>
    decide (pop8 (botIMask a0 a1 a2 a3) % 2 = 0))))) (by decide) b0 h0) b1 h1) b2 h2) b3 h3)

private theorem coeff256_val : coeff256 = 29568 := by decide

private theorem coeff128_val : coeff128 = 0 := by
  unfold coeff128 sumBot4
  have hz : sumInt 8 (fun _ => sumInt 8 (fun _ => sumInt 8 (fun _ => sumInt 8 (fun _ => (0 : Int))))) = 0 := by decide
  rw [← hz]
  apply sumInt_congr; intro b0 h0; apply sumInt_congr; intro b1 h1
  apply sumInt_congr; intro b2 h2; apply sumInt_congr; intro b3 h3
  have hev := botIMask_pop8_even b0 b1 b2 b3 h0 h1 h2 h3
  have hne1 : pop8 (botIMask b0 b1 b2 b3) ≠ 1 := by omega
  have hne5 : pop8 (botIMask b0 b1 b2 b3) ≠ 5 := by omega
  unfold E128; simp [hne1, hne5]

private theorem coeff64_val  : coeff64  = 141120 := by decide
private theorem coeff32_val  : coeff32  = 221760 := by decide

private theorem coeff16_val  : coeff16  = 37632 := by
  have hsum : coeff256 + coeff128 + coeff64 + coeff32 + coeff16 =
      105 * sumBot4 (fun b0 b1 b2 b3 =>
        botSign b0 b1 b2 b3 * signPar8 (botIMask b0 b1 b2 b3 &&& botCMask b0 b1 b2 b3)) := by
    unfold coeff256 coeff128 coeff64 coeff32 coeff16
    rw [← sumBot4_add, ← sumBot4_add, ← sumBot4_add, ← sumBot4_add]
    unfold sumBot4
    simp only [← sumInt_scale_left]
    apply sumInt_congr; intro b0 _; apply sumInt_congr; intro b1 _
    apply sumInt_congr; intro b2 _; apply sumInt_congr; intro b3 _
    have hp := E_proj_sum (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3))
      (botIMask b0 b1 b2 b3) (botIMask_lt b0 b1 b2 b3)
    grind
  have hbase : sumBot4 (fun b0 b1 b2 b3 =>
      botSign b0 b1 b2 b3 * signPar8 (botIMask b0 b1 b2 b3 &&& botCMask b0 b1 b2 b3)) = 4096 := by decide
  rw [coeff256_val, coeff128_val, coeff64_val, coeff32_val, hbase] at hsum
  omega

-- ============================================================================
-- SECTION 5: HEADLINE CLOSED-FORM THEOREMS FOR THE TRANSITION COLUMN `T_m`
-- ============================================================================

/-- **EXACT `gowers3Sum` FOR THE REDUCED TRANSITION COLUMN (`ALL m ≥ 1`)**:
    `5 * gowers3Sum (2 * m + 1) (transRedFn m) = (11 * 2^(4*m) + 210 * 2^(2*m) + 660 * 2^m + 224) * 2^(4*m - 1)`. -/
theorem transition_column_U3_exact (m : Nat) (hm : m ≥ 1) :
    5 * gowers3Sum (2 * m + 1) (transRedFn m) =
      (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
       660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (4 * m - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have h105 : 105 * gowers3Sum (2 * (r + 1) + 1) (transRedFn (r + 1)) =
      coeff256 * (256 : Int) ^ r + coeff128 * (128 : Int) ^ r +
      coeff64  * (64 : Int) ^ r + coeff32  * (32 : Int) ^ r +
      coeff16  * (16 : Int) ^ r := by
    rw [gowers3Sum_transRedFn_eq_botSum r]
    change 105 * sumBot4 (fun b0 b1 b2 b3 =>
      botSign b0 b1 b2 b3 * carrySubSum r (botIMask b0 b1 b2 b3) (botCMask b0 b1 b2 b3)) = _
    have hmul : 105 * sumBot4 (fun b0 b1 b2 b3 =>
        botSign b0 b1 b2 b3 * carrySubSum r (botIMask b0 b1 b2 b3) (botCMask b0 b1 b2 b3)) =
        sumBot4 (fun b0 b1 b2 b3 =>
          botSign b0 b1 b2 b3 * (105 * carrySubSum r (botIMask b0 b1 b2 b3) (botCMask b0 b1 b2 b3))) := by
      unfold sumBot4
      simp only [← sumInt_scale_left]
      apply sumInt_congr; intro b0 _; apply sumInt_congr; intro b1 _
      apply sumInt_congr; intro b2 _; apply sumInt_congr; intro b3 _; grind
    rw [hmul]
    have hspec : sumBot4 (fun b0 b1 b2 b3 =>
        botSign b0 b1 b2 b3 * (105 * carrySubSum r (botIMask b0 b1 b2 b3) (botCMask b0 b1 b2 b3))) =
        sumBot4 (fun b0 b1 b2 b3 =>
          botSign b0 b1 b2 b3 * E256 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3) * (256 : Int) ^ r +
          botSign b0 b1 b2 b3 * E128 (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3) * (128 : Int) ^ r +
          botSign b0 b1 b2 b3 * E64  (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3) * (64 : Int) ^ r +
          botSign b0 b1 b2 b3 * E32  (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3) * (32 : Int) ^ r +
          botSign b0 b1 b2 b3 * E16  (fun K => signPar8 (K &&& botCMask b0 b1 b2 b3)) (botIMask b0 b1 b2 b3) * (16 : Int) ^ r) := by
      unfold sumBot4
      apply sumInt_congr; intro b0 _; apply sumInt_congr; intro b1 _
      apply sumInt_congr; intro b2 _; apply sumInt_congr; intro b3 _
      dsimp only
      rw [carrySubSum_spectral r _ _ (botIMask_lt b0 b1 b2 b3)]
      grind
    rw [hspec, sumBot4_add, sumBot4_add, sumBot4_add, sumBot4_add,
        sumBot4_scale_right, sumBot4_scale_right, sumBot4_scale_right,
        sumBot4_scale_right, sumBot4_scale_right]
    rfl
  rw [coeff256_val, coeff128_val, coeff64_val, coeff32_val, coeff16_val] at h105
  have p256 : (256 : Int) ^ r = (2 : Int) ^ (8 * r) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, ← Int.pow_mul]
  have p64 : (64 : Int) ^ r = (2 : Int) ^ (6 * r) := by
    rw [show (64 : Int) = (2 : Int) ^ 6 by rfl, ← Int.pow_mul]
  have p32 : (32 : Int) ^ r = (2 : Int) ^ (5 * r) := by
    rw [show (32 : Int) = (2 : Int) ^ 5 by rfl, ← Int.pow_mul]
  have p16 : (16 : Int) ^ r = (2 : Int) ^ (4 * r) := by
    rw [show (16 : Int) = (2 : Int) ^ 4 by rfl, ← Int.pow_mul]
  have h4m : (2 : Int) ^ (4 * (r + 1)) * (2 : Int) ^ (4 * (r + 1) - 1) = 128 * (2 : Int) ^ (8 * r) := by
    rw [← Int.pow_add, show 4 * (r + 1) + (4 * (r + 1) - 1) = 7 + 8 * r by omega, Int.pow_add]; rfl
  have h2m : (2 : Int) ^ (2 * (r + 1)) * (2 : Int) ^ (4 * (r + 1) - 1) = 32 * (2 : Int) ^ (6 * r) := by
    rw [← Int.pow_add, show 2 * (r + 1) + (4 * (r + 1) - 1) = 5 + 6 * r by omega, Int.pow_add]; rfl
  have h1m : (2 : Int) ^ (r + 1) * (2 : Int) ^ (4 * (r + 1) - 1) = 16 * (2 : Int) ^ (5 * r) := by
    rw [← Int.pow_add, show (r + 1) + (4 * (r + 1) - 1) = 4 + 5 * r by omega, Int.pow_add]; rfl
  have h0m : (2 : Int) ^ (4 * (r + 1) - 1) = 8 * (2 : Int) ^ (4 * r) := by
    rw [show 4 * (r + 1) - 1 = 3 + 4 * r by omega, Int.pow_add]; rfl
  rw [p256, p64, p32, p16] at h105
  have hrhs : (11 * (2 : Int) ^ (4 * (r + 1)) + 210 * (2 : Int) ^ (2 * (r + 1)) +
      660 * (2 : Int) ^ (r + 1) + 224) * (2 : Int) ^ (4 * (r + 1) - 1) =
      1408 * (2 : Int) ^ (8 * r) + 6720 * (2 : Int) ^ (6 * r) +
      10560 * (2 : Int) ^ (5 * r) + 1792 * (2 : Int) ^ (4 * r) := by
    calc (11 * (2 : Int) ^ (4 * (r + 1)) + 210 * (2 : Int) ^ (2 * (r + 1)) +
            660 * (2 : Int) ^ (r + 1) + 224) * (2 : Int) ^ (4 * (r + 1) - 1)
        = 11 * ((2 : Int) ^ (4 * (r + 1)) * (2 : Int) ^ (4 * (r + 1) - 1)) +
          210 * ((2 : Int) ^ (2 * (r + 1)) * (2 : Int) ^ (4 * (r + 1) - 1)) +
          660 * ((2 : Int) ^ (r + 1) * (2 : Int) ^ (4 * (r + 1) - 1)) +
          224 * (2 : Int) ^ (4 * (r + 1) - 1) := by grind
      _ = 1408 * (2 : Int) ^ (8 * r) + 6720 * (2 : Int) ^ (6 * r) +
          10560 * (2 : Int) ^ (5 * r) + 1792 * (2 : Int) ^ (4 * r) := by
            rw [h4m, h2m, h1m, h0m]; grind
  rw [hrhs]; omega

/-- **THEOREM 2A — EXACT CLOSED-FORM `pauli4Sum` FOR THE REDUCED TRANSITION COLUMN (`ALL m ≥ 1`)**:
    `5 * pauli4Sum (2 * m + 1) (transRedFn m) = (11 * 2^(4*m) + 210 * 2^(2*m) + 660 * 2^m + 224) * 2^(6*m)`,
    i.e., `2^{-M_2(T_m)} = 11/160 + (21/16)*4^{-m} + (33/8)*8^{-m} + (7/5)*16^{-m}` and
    `lim_{m → ∞} M_2(T_m) = log_2(160/11) = M_2(CCZ) + log_2 5`. -/
theorem transition_column_pauli4_exact (m : Nat) (hm : m ≥ 1) :
    5 * pauli4Sum (2 * m + 1) (transRedFn m) =
      (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
       660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (6 * m) := by
  rw [pauli4Sum_eq_two_pow_mul_gowers3]
  have h := transition_column_U3_exact m hm
  have h1 : 5 * ((2 : Int) ^ (2 * m + 1) * gowers3Sum (2 * m + 1) (transRedFn m)) =
      (2 : Int) ^ (2 * m + 1) * (5 * gowers3Sum (2 * m + 1) (transRedFn m)) := by grind
  rw [h1, h]
  have hp : (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (4 * m - 1) = (2 : Int) ^ (6 * m) := by
    rw [← Int.pow_add]; congr 1; omega
  calc (2 : Int) ^ (2 * m + 1) * ((11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (4 * m - 1))
      = (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * ((2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (4 * m - 1)) := by grind
    _ = (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (6 * m) := by rw [hp]

/-- **THEOREM 2B — EXACT CLOSED-FORM FOR `transCoreFn m` (`bit_{2m+1}((2^m x + 1)(2^m y + 1))`, ALL `m ≥ 2`)**:
    `5 * pauli4Sum (2 * (m + 1)) (transCoreFn m) = (11 * 2^(4*m) + 210 * 2^(2*m) + 660 * 2^m + 224) * 2^(6*m + 5)`. -/
theorem transition_core_pauli4_exact (m : Nat) (hm : m ≥ 2) :
    5 * pauli4Sum (2 * (m + 1)) (transCoreFn m) =
      (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
       660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (6 * m + 5) := by
  rw [pauli4Sum_transCoreFn_eq_32_transRedFn m hm]
  have h := transition_column_pauli4_exact m (by omega)
  have h1 : 5 * (32 * pauli4Sum (2 * m + 1) (transRedFn m)) =
      32 * (5 * pauli4Sum (2 * m + 1) (transRedFn m)) := by grind
  rw [h1, h, show (32 : Int) = (2 : Int) ^ 5 by rfl]
  have hp : (2 : Int) ^ 5 * (2 : Int) ^ (6 * m) = (2 : Int) ^ (6 * m + 5) := by
    rw [← Int.pow_add]; congr 1; omega
  calc (2 : Int) ^ 5 * ((11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (6 * m))
      = (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * ((2 : Int) ^ 5 * (2 : Int) ^ (6 * m)) := by grind
    _ = (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
          660 * (2 : Int) ^ m + 224) * (2 : Int) ^ (6 * m + 5) := by rw [hp]

/-- **EXACT EXPLANATION OF THE `m = 3` (`1 mod 8`, `k = 7`) OUTLIER `2^{M_2} = 256 / 25`**. -/
theorem transition_column_m3_256_25 :
    pauli4Sum 7 (transRedFn 3) = 25 * (2 : Int) ^ 27 ∧
    pauli4Sum 8 (transCoreFn 3) = 25 * (2 : Int) ^ 32 := by
  have h1 : 5 * pauli4Sum 7 (transRedFn 3) = 64000 * (2 : Int) ^ 18 :=
    transition_column_pauli4_exact 3 (by decide)
  have h2 : 5 * pauli4Sum 8 (transCoreFn 3) = 64000 * (2 : Int) ^ 23 :=
    transition_core_pauli4_exact 3 (by decide)
  constructor <;> omega

/-- **EXACT ODD DENOMINATOR & 2-ADIC VALUATION OF `T_m` (`ALL m ≥ 4`)**:
    `pauli4Sum (2 * m + 1) (transRedFn m) = D_m * 2^(6*m + 5)` with `D_m` odd,
    and `N_odd (2 * m + 1) (transRedFn m) = 2^(4*m + 3) * q_odd` with `q_odd` odd. -/
theorem transition_column_D_odd (m : Nat) (hm : m ≥ 4) :
    ∃ D : Int, D % 2 = 1 ∧
      5 * D = 11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
              165 * (2 : Int) ^ (m - 3) + 7 ∧
      pauli4Sum (2 * m + 1) (transRedFn m) = D * (2 : Int) ^ (6 * m + 5) ∧
      ∃ q_odd : Int, q_odd % 2 = 1 ∧
        N_odd (2 * m + 1) (transRedFn m) = (2 : Int) ^ (4 * m + 3) * q_odd := by
  have h := transition_column_pauli4_exact m (by omega)
  have hdiv32 : (11 * (2 : Int) ^ (4 * m) + 210 * (2 : Int) ^ (2 * m) +
      660 * (2 : Int) ^ m + 224) =
      32 * (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
            165 * (2 : Int) ^ (m - 3) + 7) := by
    have p1 : (2 : Int) ^ (4 * m) = 32 * (2 : Int) ^ (4 * m - 5) := by
      rw [show (32 : Int) = (2 : Int) ^ 5 by rfl, ← Int.pow_add]; congr 1; omega
    have p2 : (2 : Int) ^ (2 * m) = 16 * (2 : Int) ^ (2 * m - 4) := by
      rw [show (16 : Int) = (2 : Int) ^ 4 by rfl, ← Int.pow_add]; congr 1; omega
    have p3 : (2 : Int) ^ m = 8 * (2 : Int) ^ (m - 3) := by
      rw [show (8 : Int) = (2 : Int) ^ 3 by rfl, ← Int.pow_add]; congr 1; omega
    rw [p1, p2, p3]; grind
  have hP32 : 5 * pauli4Sum (2 * m + 1) (transRedFn m) =
      (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
       165 * (2 : Int) ^ (m - 3) + 7) * (2 : Int) ^ (6 * m + 5) := by
    rw [h, hdiv32, show (32 : Int) = (2 : Int) ^ 5 by rfl]
    have hp : (2 : Int) ^ 5 * (2 : Int) ^ (6 * m) = (2 : Int) ^ (6 * m + 5) := by
      rw [← Int.pow_add]; congr 1; omega
    calc (2 : Int) ^ 5 * (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
            165 * (2 : Int) ^ (m - 3) + 7) * (2 : Int) ^ (6 * m)
        = (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
            165 * (2 : Int) ^ (m - 3) + 7) * ((2 : Int) ^ 5 * (2 : Int) ^ (6 * m)) := by grind
      _ = _ := by rw [hp]
  have hmod5 : (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
      165 * (2 : Int) ^ (m - 3) + 7) % 5 = 0 := by
    have hpow5 : ∀ t : Nat, ((2 : Int) ^ (4 * t)) % 5 = 1 := by
      intro t; induction t with
      | zero => decide
      | succ t ih =>
        rw [show 4 * (t + 1) = 4 * t + 4 by omega, Int.pow_add, Int.mul_emod, ih]; decide
    have h1 : (2 : Int) ^ (4 * m - 5) = (2 : Int) ^ (4 * (m - 2)) * 8 := by
      rw [show (8 : Int) = (2 : Int) ^ 3 by rfl, ← Int.pow_add]; congr 1; omega
    have hm1 : ((2 : Int) ^ (4 * m - 5)) % 5 = 3 := by
      rw [h1, Int.mul_emod, hpow5 (m - 2)]; decide
    omega
  let D : Int := (11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
      165 * (2 : Int) ^ (m - 3) + 7) / 5
  have h5D : 5 * D = 11 * (2 : Int) ^ (4 * m - 5) + 105 * (2 : Int) ^ (2 * m - 4) +
      165 * (2 : Int) ^ (m - 3) + 7 := by dsimp only [D]; omega
  have hD_odd : D % 2 = 1 := by
    have he1 : (2 : Int) ^ (4 * m - 5) % 2 = 0 := by
      rw [show 4 * m - 5 = (4 * m - 6) + 1 by omega, Int.pow_succ]; omega
    have he2 : (2 : Int) ^ (2 * m - 4) % 2 = 0 := by
      rw [show 2 * m - 4 = (2 * m - 5) + 1 by omega, Int.pow_succ]; omega
    have he3 : (2 : Int) ^ (m - 3) % 2 = 0 := by
      rw [show m - 3 = (m - 4) + 1 by omega, Int.pow_succ]; omega
    have h5D_odd : (5 * D) % 2 = 1 := by rw [h5D]; omega
    omega
  have hP : pauli4Sum (2 * m + 1) (transRedFn m) = D * (2 : Int) ^ (6 * m + 5) := by
    rw [← h5D] at hP32; grind
  refine ⟨D, hD_odd, h5D, hP, ?_⟩
  have hN := pauli4Sum_eq_N_odd (2 * m + 1) (transRedFn m)
  rw [hP] at hN
  have hpow_ne : ∀ n : Nat, (2 : Int) ^ n ≠ 0 := by
    intro n; induction n with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; omega
  have hpow_split : (2 : Int) ^ (6 * m + 5) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (4 * m + 4) := by
    rw [← Int.pow_add]; congr 1; omega
  have hpow_top : (2 : Int) ^ (4 * (2 * m + 1)) = (2 : Int) ^ (4 * m + 4) * (2 : Int) ^ (4 * m) := by
    rw [← Int.pow_add]; congr 1; omega
  have h2N : 2 * N_odd (2 * m + 1) (transRedFn m) =
      (2 : Int) ^ (4 * m + 4) * ((2 : Int) ^ (4 * m) - D) := by
    rw [hpow_split] at hN
    have hcancel : (2 : Int) ^ (2 * m + 1) * (D * (2 : Int) ^ (4 * m + 4)) =
        (2 : Int) ^ (2 * m + 1) * ((2 : Int) ^ (4 * (2 * m + 1)) - 2 * N_odd (2 * m + 1) (transRedFn m)) := by
      grind
    have hsub := Int.eq_of_mul_eq_mul_left (hpow_ne (2 * m + 1)) hcancel
    rw [hpow_top] at hsub; grind
  refine ⟨(2 : Int) ^ (4 * m) - D, ?_, ?_⟩
  · have hev : (2 : Int) ^ (4 * m) % 2 = 0 := by
      rw [show 4 * m = (4 * m - 1) + 1 by omega, Int.pow_succ]; omega
    omega
  · have h2p : (2 : Int) ^ (4 * m + 4) = 2 * (2 : Int) ^ (4 * m + 3) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [h2p, Int.mul_assoc] at h2N; omega

end MultiplicationMagic
