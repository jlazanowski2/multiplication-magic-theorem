/-
  MultiplicationMagic/IrreducibleReduction.lean
  1. UNIVERSAL 3-QUBIT IRREDUCIBLE REDUCTION (`ALL k ≥ 4`):
     - Negation-symmetry 2-qubit reduction (`ALL k ≥ 2`):
         `M_k(u, v) = bit_k((4u' + 1)(4v' + 1))`  (`pauli4Sum` scales by `2^10 = 1024`)
     - Top-bit simultaneous-flip 3rd-qubit reduction (`ALL k ≥ 4`):
         `core_k(u, v) = h_k(S, u_lo, v_lo) ^ U ^ U*S`  (`pauli4Sum` scales by `2^5 = 32`)
     - Combined 3-qubit reduction (`ALL k ≥ 4`):
         `pauli4Sum (2*(k-1)) (multColFn k k) = 32768 * pauli4Sum (2*k - 5) (hFn k)`
  2. CLEAN HEADLINE COROLLARIES (`ALL k ≥ 7`):
     - `universal_irreducible_hFn_law`:
         `∃ D_k, D_k % 2 = 1 ∧ pauli4Sum (2*k - 5) (hFn k) = D_k * 2^(2*k + 8)`
         (equivalently `2^(8k-33) * pauli4Sum (2k-5) (hFn k) = D_k * 2^(10k-25)` and `v_2(N_odd(h_k)) = 12`!)
     - `universal_multiplication_magic_law_b_indep`:
         `∃ D_k, D_k % 2 = 1 ∧ ∀ b ≥ k, 2^(8k-33) * pauli4Sum (2*(b-1)) (multColFn k b) = D_k * 2^(10*(b-1))`
  3. EXACT LOW-COLUMN ADDITION-TO-MULTIPLICATION BRIDGES (`k = 4` AND `k = 5`):
     - `core4_eq_addCarry2_mod_cz` & `h4_eq_g2_mod_cz` (`h_4` is 3-qubit CCZ / `g_2` up to 1 CZ!)
     - `core5_equiv_addCarry3` & `h5_pauli4_eq_g3` (explicit `GL_6(F_2)` affine bijection + quadratic `Q_5`,
       proving `pauli4Sum 5 (hFn 5) = pauli4Sum 5 (gFn 3) = 113 * 2^16` and `2^{M_2(M_5)} = 512/113` in Lean 4!)

  Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import MultiplicationMagic.UniversalLaw
import MultiplicationMagic.AdditionCarry

namespace MultiplicationMagic

/-- The `(2k - 4)`-qubit `(1 mod 4)` core `bit_k((4u + 1)(4v + 1))` (`k ≥ 2`, `u, v < 2^(k-2)`). -/
@[inline] def coreFn (k z : Nat) : Nat :=
  bit k ((4 * (z % 2 ^ (k - 2)) + 1) * (4 * (z / 2 ^ (k - 2)) + 1))

/-- The `(2k - 5)`-qubit irreducible multiplication core (`dim K = 0`):
    `h_k(S, u_lo, v_lo) = bit_k((4u_lo + 1)(4v_lo + 1) + S * 2^(k-1))` (`k ≥ 3`, `u_lo, v_lo < 2^(k-3)`). -/
@[inline] def hFn (k z : Nat) : Nat :=
  let z_lo := z % 2 ^ (2 * (k - 3))
  let S := z / 2 ^ (2 * (k - 3))
  let u := z_lo % 2 ^ (k - 3)
  let v := z_lo / 2 ^ (k - 3)
  bit k ((4 * u + 1) * (4 * v + 1) + S * 2 ^ (k - 1))

private theorem natCast_two_pow_ir (m : Nat) : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl

-- ============================================================================
-- SECTION 1: UNIVERSAL 2-QUBIT NEGATION-SYMMETRY REDUCTION (`ALL k ≥ 2`)
-- ============================================================================

/-- Unpack `(u', v', u0, v0)` (`u', v' < 2^m`, `u0, v0 < 2`) to `(u, v)` (`u, v < 2^(m+1)`) via
    `u = 2 * (u' ^^^ (if u0=1 then 2^m - 1 else 0)) + u0`, and likewise for `v`. -/
def negUnpack (m w : Nat) : Nat :=
  let z_lo := w % 2 ^ (2 * m)
  let t := w / 2 ^ (2 * m)
  let u' := z_lo % 2 ^ m
  let v' := z_lo / 2 ^ m
  let u0 := t % 2
  let v0 := t / 2
  let mask := 2 ^ m - 1
  let u := 2 * (u' ^^^ (if u0 = 1 then mask else 0)) + u0
  let v := 2 * (v' ^^^ (if v0 = 1 then mask else 0)) + v0
  u + 2 ^ (m + 1) * v

/-- Inverse of `negUnpack m`. -/
def negPack (m z : Nat) : Nat :=
  let u := z % 2 ^ (m + 1)
  let v := z / 2 ^ (m + 1)
  let u0 := u % 2
  let v0 := v % 2
  let mask := 2 ^ m - 1
  let u' := (u / 2) ^^^ (if u0 = 1 then mask else 0)
  let v' := (v / 2) ^^^ (if v0 = 1 then mask else 0)
  (u' + 2 ^ m * v') + 2 ^ (2 * m) * (u0 + 2 * v0)

private theorem testBit_mask_eq (m i : Nat) :
    (2 ^ m - 1).testBit i = decide (i < m) := by
  have h1 : ∀ n, (2 ^ n - 1).testBit i = decide (i < n) := by
    intro n
    induction n generalizing i with
    | zero => simp
    | succ s ih =>
      have hval : 2 ^ (s + 1) - 1 = 1 + 2 * (2 ^ s - 1) := by
        have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
        omega
      rw [hval]
      cases i with
      | zero =>
        simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
        have : (1 + 2 * (2 ^ s - 1)) % 2 = 1 := by omega
        simp [this]
      | succ j =>
        have hdiv : (1 + 2 * (2 ^ s - 1)) / 2 ^ (j + 1) = (2 ^ s - 1) / 2 ^ j := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
          have h2 : (1 + 2 * (2 ^ s - 1)) / 2 = 2 ^ s - 1 := by omega
          rw [h2]
        simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
        have ihj := ih j
        simp only [Nat.testBit_eq_decide_div_mod_eq] at ihj
        rw [ihj]
        by_cases hjs : j < s <;> simp [hjs, show j + 1 < s + 1 ↔ j < s by omega]
  exact h1 m

private theorem xor_mask_eq_sub {m a : Nat} (ha : a < 2 ^ m) :
    a ^^^ (2 ^ m - 1) = 2 ^ m - 1 - a := by
  have hlt : a ^^^ (2 ^ m - 1) < 2 ^ m := Nat.xor_lt_two_pow ha (by have := Nat.two_pow_pos m; omega)
  have hdisj : (a &&& (a ^^^ (2 ^ m - 1))) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_mask_eq]
    by_cases hi : i < m
    · simp only [hi, decide_true, Nat.zero_testBit]; cases a.testBit i <;> rfl
    · have haf : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [haf]
  have hsum : a + (a ^^^ (2 ^ m - 1)) = 2 ^ m - 1 := by
    -- Bitwise sum without carries equals bitwise OR!
    have hor : (a ||| (a ^^^ (2 ^ m - 1))) = 2 ^ m - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_xor, testBit_mask_eq]
      by_cases hi : i < m
      · simp only [hi, decide_true]; cases a.testBit i <;> rfl
      · have haf : a.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi, haf]
    have hadd_eq : ∀ x y : Nat, (x &&& y) = 0 → x + y = (x ||| y) := by
      intro x y
      induction x using Nat.strongRecOn generalizing y with
      | _ x ih =>
        intro hand
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hx2 : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
          have hbit0 : (x % 2) * (y % 2) = 0 := by
            have h0 := congrArg (fun n => n.testBit 0) hand
            rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
            have hx1 : x % 2 < 2 := Nat.mod_lt _ (by decide)
            have hy1 : y % 2 < 2 := Nat.mod_lt _ (by decide)
            rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx' | hx' <;>
            rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy' | hy' <;>
            simp [hx', hy'] at h0 ⊢
          have hand2 : ((x / 2) &&& (y / 2)) = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            have h1 := congrArg (fun n => n.testBit (i + 1)) hand
            simp only [Nat.testBit_and, Nat.zero_testBit] at h1 ⊢
            have hd : ∀ n, (n / 2).testBit i = n.testBit (i + 1) := fun n => by
              simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
            rw [hd x, hd y]; exact h1
          have ih2 := ih (x / 2) hx2 (y / 2) hand2
          have hor_split : (x ||| y) = 2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2) := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_or]
            cases i with
            | zero =>
              simp only [Nat.testBit_zero]
              have : (2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2)) % 2 = (x % 2 + y % 2) % 2 := by omega
              rw [this]
              rcases (by have := Nat.mod_lt x (by decide : 0 < 2); omega : x % 2 = 0 ∨ x % 2 = 1) with hx' | hx' <;>
              rcases (by have := Nat.mod_lt y (by decide : 0 < 2); omega : y % 2 = 0 ∨ y % 2 = 1) with hy' | hy' <;>
              simp [hx', hy'] at hbit0 ⊢
            | succ j =>
              have hd : ∀ n, n.testBit (j + 1) = (n / 2).testBit j := fun n => by
                simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
              rw [hd x, hd y, hd]
              have hlt2 : x % 2 + y % 2 < 2 := by
                rcases (by have := Nat.mod_lt x (by decide : 0 < 2); omega : x % 2 = 0 ∨ x % 2 = 1) with hx' | hx' <;>
                rcases (by have := Nat.mod_lt y (by decide : 0 < 2); omega : y % 2 = 0 ∨ y % 2 = 1) with hy' | hy' <;>
                simp [hx', hy'] at hbit0 ⊢
              have hdiv2 : (2 * ((x / 2) ||| (y / 2)) + (x % 2 + y % 2)) / 2 = ((x / 2) ||| (y / 2)) := by omega
              rw [hdiv2, Nat.testBit_or]
          rw [hor_split, ← ih2]; omega
    rw [hadd_eq a _ hdisj, hor]
  omega

private theorem testBit_two_mul_add_bit (x b i : Nat) (hb : b < 2) :
    (2 * x + b).testBit i = if i = 0 then (b == 1) else x.testBit (i - 1) := by
  have h1 : 2 * x + b = b + 2 ^ 1 * x := by omega
  rw [h1, testBit_add_mul_two_pow (by omega : b < 2 ^ 1)]
  cases i with
  | zero =>
    simp only [Nat.zero_lt_one, ↓reduceIte, Nat.testBit_zero]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  | succ j =>
    have hge : ¬ (j + 1 < 1) := by omega
    simp [hge]

private theorem lt2 {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega
private theorem lt4 {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega

private theorem testBit_negUnpack_eq (m w i : Nat) (hw : w < 2 ^ (2 * (m + 1))) :
    (negUnpack m w).testBit i =
      if i = 0 then w.testBit (2 * m)
      else if i < m + 1 then (w.testBit (i - 1) != w.testBit (2 * m))
      else if i = m + 1 then w.testBit (2 * m + 1)
      else if i < 2 * (m + 1) then (w.testBit (i - 2) != w.testBit (2 * m + 1))
      else false := by
  have hpow2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hpow4 : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, Nat.pow_add]
  have hpowm : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold negUnpack; dsimp only
  let z_lo := w % 2 ^ (2 * m)
  let t := w / 2 ^ (2 * m)
  have hz_lo : z_lo < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ht : t < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
  let u' := z_lo % 2 ^ m
  let v' := z_lo / 2 ^ m
  have hu' : u' < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hv' : v' < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpow2m]; exact hz_lo)
  let u0 := t % 2
  let v0 := t / 2
  have hu0 : u0 < 2 := Nat.mod_lt _ (by decide)
  have hv0 : v0 < 2 := by omega
  have hmask : 2 ^ m - 1 < 2 ^ m := by have := Nat.two_pow_pos m; omega
  have hu_lt : 2 * (u' ^^^ (if u0 = 1 then 2 ^ m - 1 else 0)) + u0 < 2 ^ (m + 1) := by
    have hxu : u' ^^^ (if u0 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
      Nat.xor_lt_two_pow hu' (by split; exact hmask; exact Nat.two_pow_pos m)
    rw [hpowm]; omega
  have hv_lt : 2 * (v' ^^^ (if v0 = 1 then 2 ^ m - 1 else 0)) + v0 < 2 ^ (m + 1) := by
    have hxv : v' ^^^ (if v0 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
      Nat.xor_lt_two_pow hv' (by split; exact hmask; exact Nat.two_pow_pos m)
    rw [hpowm]; omega
  have hw_eq : w = z_lo + 2 ^ (2 * m) * t := by dsimp only [z_lo, t]; have := Nat.div_add_mod w (2 ^ (2 * m)); omega
  have hz_eq : z_lo = u' + 2 ^ m * v' := by dsimp only [u', v']; have := Nat.div_add_mod z_lo (2 ^ m); omega
  have hw_u0 : w.testBit (2 * m) = (u0 == 1) := by
    rw [hw_eq, testBit_add_mul_two_pow hz_lo]
    simp only [Nat.lt_irrefl, Nat.sub_self, ↓reduceIte, Nat.testBit_zero]
    rcases lt4 ht with h | h | h | h <;> simp only [u0, h] <;> decide
  have hw_v0 : w.testBit (2 * m + 1) = (v0 == 1) := by
    rw [hw_eq, testBit_add_mul_two_pow hz_lo]
    have hge : ¬ (2 * m + 1 < 2 * m) := by omega
    have hsub : 2 * m + 1 - 2 * m = 1 := by omega
    simp only [hge, hsub, ↓reduceIte]
    rcases lt4 ht with h | h | h | h <;> simp only [v0, h] <;> decide
  change ((2 * (u' ^^^ (if u0 = 1 then 2 ^ m - 1 else 0)) + u0) +
      2 ^ (m + 1) * (2 * (v' ^^^ (if v0 = 1 then 2 ^ m - 1 else 0)) + v0)).testBit i = _
  rw [testBit_add_mul_two_pow hu_lt]
  by_cases hi0 : i = 0
  · subst hi0
    have h0lt : 0 < m + 1 := by omega
    simp only [h0lt, ↓reduceIte, testBit_two_mul_add_bit _ _ 0 hu0, hw_u0]
  · by_cases hi1 : i < m + 1
    · simp only [hi0, hi1, ↓reduceIte, testBit_two_mul_add_bit _ _ i hu0, Nat.testBit_xor, hw_u0]
      have hw_lo : w.testBit (i - 1) = u'.testBit (i - 1) := by
        rw [hw_eq, testBit_add_mul_two_pow hz_lo]
        have h1 : i - 1 < 2 * m := by omega
        have h2 : i - 1 < m := by omega
        simp only [h1, ↓reduceIte, hz_eq, testBit_add_mul_two_pow hu', h2]
      rw [hw_lo]
      rcases lt2 hu0 with h | h
      · simp [h]
      · simp only [h, ↓reduceIte, testBit_mask_eq, show i - 1 < m by omega, decide_true, beq_self_eq_true]
    · by_cases hi2 : i = m + 1
      · subst hi2
        simp only [hi0, hi1, ↓reduceIte, Nat.sub_self, testBit_two_mul_add_bit _ _ 0 hv0, hw_v0]
      · by_cases hi3 : i < 2 * (m + 1)
        · simp only [hi0, hi1, hi2, hi3, ↓reduceIte, testBit_two_mul_add_bit _ _ (i - (m + 1)) hv0]
          have hne0 : i - (m + 1) ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Nat.testBit_xor, hw_v0]
          have hsub : i - (m + 1) - 1 = i - m - 2 := by omega
          have hw_hi : w.testBit (i - 2) = v'.testBit (i - (m + 1) - 1) := by
            rw [hw_eq, testBit_add_mul_two_pow hz_lo]
            have h1 : i - 2 < 2 * m := by omega
            have h2 : ¬ (i - 2 < m) := by omega
            simp only [h1, ↓reduceIte, hz_eq, testBit_add_mul_two_pow hu', h2]
            congr 1; omega
          rw [hw_hi]
          rcases lt2 hv0 with h | h
          · simp [h]
          · simp only [h, ↓reduceIte, testBit_mask_eq, show i - (m + 1) - 1 < m by omega, decide_true, beq_self_eq_true]
        · simp only [hi0, hi1, hi2, hi3, ↓reduceIte]
          have hge : m + 1 ≤ i - (m + 1) := by omega
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by omega) hge))

private theorem negUnpack_props (m : Nat) :
    (∀ w, w < 2 ^ (2 * (m + 1)) → negUnpack m w < 2 ^ (2 * (m + 1))) ∧
    (∀ z, z < 2 ^ (2 * (m + 1)) → negPack m z < 2 ^ (2 * (m + 1))) ∧
    (∀ w, w < 2 ^ (2 * (m + 1)) → negPack m (negUnpack m w) = w) ∧
    (∀ z, z < 2 ^ (2 * (m + 1)) → negUnpack m (negPack m z) = z) ∧
    (∀ w1 w2, w1 < 2 ^ (2 * (m + 1)) → w2 < 2 ^ (2 * (m + 1)) →
      negUnpack m (w1 ^^^ w2) = negUnpack m w1 ^^^ negUnpack m w2) := by
  have hpow2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hpow4 : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, Nat.pow_add]
  have hpowm : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (2 * (m + 1)) = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hmask : 2 ^ m - 1 < 2 ^ m := by have := Nat.two_pow_pos m; omega
  have hltU : ∀ w, w < 2 ^ (2 * (m + 1)) → negUnpack m w < 2 ^ (2 * (m + 1)) := by
    intro w hw; unfold negUnpack; dsimp only
    let z_lo := w % 2 ^ (2 * m); let t := w / 2 ^ (2 * m)
    have hz_lo : z_lo < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have ht : t < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hu' : z_lo % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv' : z_lo / 2 ^ m < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpow2m]; exact hz_lo)
    have hu0 : t % 2 < 2 := Nat.mod_lt _ (by decide)
    have hv0 : t / 2 < 2 := by omega
    have hu : 2 * (z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0)) + t % 2 < 2 ^ (m + 1) := by
      have hxu : z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
        Nat.xor_lt_two_pow hu' (by split; exact hmask; exact Nat.two_pow_pos m)
      rw [hpowm]; omega
    have hv : 2 * (z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0)) + t / 2 < 2 ^ (m + 1) := by
      have hxv : z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
        Nat.xor_lt_two_pow hv' (by split; exact hmask; exact Nat.two_pow_pos m)
      rw [hpowm]; omega
    change (2 * (z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0)) + t % 2) +
        2 ^ (m + 1) * (2 * (z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0)) + t / 2) < _
    rw [hpow2]
    have : 2 * (z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0)) + t / 2 + 1 ≤ 2 ^ (m + 1) := hv
    have hm := Nat.mul_le_mul_left (2 ^ (m + 1)) this
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have hltP : ∀ z, z < 2 ^ (2 * (m + 1)) → negPack m z < 2 ^ (2 * (m + 1)) := by
    intro z hz; unfold negPack; dsimp only
    let u := z % 2 ^ (m + 1); let v := z / 2 ^ (m + 1)
    have hu : u < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv : v < 2 ^ (m + 1) := Nat.div_lt_of_lt_mul (by rw [← hpow2]; exact hz)
    have hu2 : u / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpowm]; exact hu)
    have hv2 : v / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpowm]; exact hv)
    have hu' : u / 2 ^^^ (if u % 2 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
      Nat.xor_lt_two_pow hu2 (by split; exact hmask; exact Nat.two_pow_pos m)
    have hv' : v / 2 ^^^ (if v % 2 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
      Nat.xor_lt_two_pow hv2 (by split; exact hmask; exact Nat.two_pow_pos m)
    have hlo : (u / 2 ^^^ (if u % 2 = 1 then 2 ^ m - 1 else 0)) +
        2 ^ m * (v / 2 ^^^ (if v % 2 = 1 then 2 ^ m - 1 else 0)) < 2 ^ (2 * m) := by
      rw [hpow2m]
      have : (v / 2 ^^^ (if v % 2 = 1 then 2 ^ m - 1 else 0)) + 1 ≤ 2 ^ m := hv'
      have hm := Nat.mul_le_mul_left (2 ^ m) this
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hmul : 2 ^ (2 * m) * (u % 2 + 2 * (v % 2)) ≤ 2 ^ (2 * m) * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    change ((u / 2 ^^^ (if u % 2 = 1 then 2 ^ m - 1 else 0)) +
        2 ^ m * (v / 2 ^^^ (if v % 2 = 1 then 2 ^ m - 1 else 0))) +
        2 ^ (2 * m) * (u % 2 + 2 * (v % 2)) < _
    rw [hpow4]; omega
  refine ⟨hltU, hltP, ?_, ?_, ?_⟩
  · intro w hw
    unfold negPack negUnpack; dsimp only
    let z_lo := w % 2 ^ (2 * m); let t := w / 2 ^ (2 * m)
    have hz_lo : z_lo < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have ht : t < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hu' : z_lo % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv' : z_lo / 2 ^ m < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpow2m]; exact hz_lo)
    have hu0 : t % 2 < 2 := Nat.mod_lt _ (by decide)
    have hv0 : t / 2 < 2 := by omega
    let U := 2 * (z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0)) + t % 2
    let V := 2 * (z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0)) + t / 2
    have hU : U < 2 ^ (m + 1) := by
      have hxu : z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
        Nat.xor_lt_two_pow hu' (by split; exact hmask; exact Nat.two_pow_pos m)
      rw [hpowm]; omega
    have hmod : (U + 2 ^ (m + 1) * V) % 2 ^ (m + 1) = U := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hU]
    have hdiv : (U + 2 ^ (m + 1) * V) / 2 ^ (m + 1) = V := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hU, Nat.add_zero]
    change (((U + 2 ^ (m + 1) * V) % 2 ^ (m + 1) / 2 ^^^
        (if (U + 2 ^ (m + 1) * V) % 2 ^ (m + 1) % 2 = 1 then 2 ^ m - 1 else 0)) +
        2 ^ m * ((U + 2 ^ (m + 1) * V) / 2 ^ (m + 1) / 2 ^^^
          (if (U + 2 ^ (m + 1) * V) / 2 ^ (m + 1) % 2 = 1 then 2 ^ m - 1 else 0))) +
        2 ^ (2 * m) * ((U + 2 ^ (m + 1) * V) % 2 ^ (m + 1) % 2 + 2 * ((U + 2 ^ (m + 1) * V) / 2 ^ (m + 1) % 2)) = w
    rw [hmod, hdiv]
    have ht2 : t / 2 < 2 := by have : t < 4 := ht; omega
    have hU_mod : U % 2 = t % 2 := by
      dsimp only [U]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt t (by decide))]
    have hV_mod : V % 2 = t / 2 := by
      dsimp only [V]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht2]
    have hU_div : U / 2 = z_lo % 2 ^ m ^^^ (if t % 2 = 1 then 2 ^ m - 1 else 0) := by
      dsimp only [U]; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt t (by decide)), Nat.add_zero]
    have hV_div : V / 2 = z_lo / 2 ^ m ^^^ (if t / 2 = 1 then 2 ^ m - 1 else 0) := by
      dsimp only [V]; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht2, Nat.add_zero]
    rw [hU_mod, hV_mod, hU_div, hV_div, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have h1 := Nat.div_add_mod z_lo (2 ^ m)
    have h2 := Nat.div_add_mod w (2 ^ (2 * m))
    have h3 : t % 2 + 2 * (t / 2) = t := by omega
    rw [h3]; dsimp only [z_lo, t] at h1 ⊢; omega
  · intro z hz
    unfold negUnpack negPack; dsimp only
    let u := z % 2 ^ (m + 1); let v := z / 2 ^ (m + 1)
    have hu : u < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv : v < 2 ^ (m + 1) := Nat.div_lt_of_lt_mul (by rw [← hpow2]; exact hz)
    have hu2 : u / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpowm]; exact hu)
    have hv2 : v / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpowm]; exact hv)
    let u' := u / 2 ^^^ (if u % 2 = 1 then 2 ^ m - 1 else 0)
    let v' := v / 2 ^^^ (if v % 2 = 1 then 2 ^ m - 1 else 0)
    have hu' : u' < 2 ^ m := Nat.xor_lt_two_pow hu2 (by split; exact hmask; exact Nat.two_pow_pos m)
    have hv' : v' < 2 ^ m := Nat.xor_lt_two_pow hv2 (by split; exact hmask; exact Nat.two_pow_pos m)
    have hlo : u' + 2 ^ m * v' < 2 ^ (2 * m) := by
      rw [hpow2m]; have : v' + 1 ≤ 2 ^ m := hv'; have hm := Nat.mul_le_mul_left (2 ^ m) this
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hmod1 : ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) % 2 ^ (2 * m) = u' + 2 ^ m * v' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    have hdiv1 : ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) / 2 ^ (2 * m) = u % 2 + 2 * (v % 2) := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.add_zero]
    have hmod2 : (u' + 2 ^ m * v') % 2 ^ m = u' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
    have hdiv2 : (u' + 2 ^ m * v') / 2 ^ m = v' := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu', Nat.add_zero]
    change (2 * ((((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) % 2 ^ (2 * m) % 2 ^ m) ^^^
        (if ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) / 2 ^ (2 * m) % 2 = 1 then 2 ^ m - 1 else 0)) +
        ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) / 2 ^ (2 * m) % 2) +
        2 ^ (m + 1) * (2 * ((((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) % 2 ^ (2 * m) / 2 ^ m) ^^^
          (if ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) / 2 ^ (2 * m) / 2 = 1 then 2 ^ m - 1 else 0)) +
          ((u' + 2 ^ m * v') + 2 ^ (2 * m) * (u % 2 + 2 * (v % 2))) / 2 ^ (2 * m) / 2) = z
    rw [hmod1, hdiv1, hmod2, hdiv2]
    have ht1 : (u % 2 + 2 * (v % 2)) % 2 = u % 2 := by omega
    have ht2 : (u % 2 + 2 * (v % 2)) / 2 = v % 2 := by omega
    rw [ht1, ht2]
    dsimp only [u', v']
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have h1 : 2 * (u / 2) + u % 2 = u := by omega
    have h2 : 2 * (v / 2) + v % 2 = v := by omega
    have h3 := Nat.div_add_mod z (2 ^ (m + 1))
    rw [h1, h2]; dsimp only [u, v]; omega
  · intro w1 w2 hw1 hw2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_negUnpack_eq m (w1 ^^^ w2) i (Nat.xor_lt_two_pow hw1 hw2),
        testBit_negUnpack_eq m w1 i hw1, testBit_negUnpack_eq m w2 i hw2]
    by_cases h0 : i = 0
    · simp [h0, Nat.testBit_xor]
    · by_cases h1 : i < m + 1
      · simp only [h0, h1, ↓reduceIte, Nat.testBit_xor]
        cases w1.testBit (i - 1) <;> cases w2.testBit (i - 1) <;>
        cases w1.testBit (2 * m) <;> cases w2.testBit (2 * m) <;> rfl
      · by_cases h2 : i = m + 1
        · subst h2
          simp only [Nat.succ_ne_zero, Nat.lt_irrefl, ↓reduceIte, Nat.testBit_xor]
        · by_cases h3 : i < 2 * (m + 1)
          · simp only [h0, h1, h2, h3, ↓reduceIte, Nat.testBit_xor]
            cases w1.testBit (i - 2) <;> cases w2.testBit (i - 2) <;>
            cases w1.testBit (2 * m + 1) <;> cases w2.testBit (2 * m + 1) <;> rfl
          · simp [h0, h1, h2, h3]

/-- Core odd-negation bit invariance: for odd `A, B < 2^k` (`k ≥ 2`),
    `bit k ((2^k - A) * B) = bit k (A * B)` and `bit k ((2^k - A) * (2^k - B)) = bit k (A * B)`. -/
private theorem bit_neg_odd_mul (k A B : Nat) (hk : k ≥ 2) (hA_lt : A < 2 ^ k) (hB_lt : B < 2 ^ k)
    (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1) :
    bit k ((2 ^ k - A) * B) = bit k (A * B) ∧
    bit k ((2 ^ k - A) * (2 ^ k - B)) = bit k (A * B) := by
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hAB_odd : (A * B) % 2 = 1 := by rw [Nat.mul_mod, hA_odd, hB_odd]
  constructor
  · -- Case `(2^k - A) * B`:
    let r := (A * B) % 2 ^ (k + 1)
    let q := (A * B) / 2 ^ (k + 1)
    have hr_lt : r < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr_odd : r % 2 = 1 := by
      have h2d : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, h2k1⟩
      have : r % 2 = (A * B) % 2 := Nat.mod_mod_of_dvd (A * B) h2d
      omega
    have hAB_eq : A * B = 2 ^ (k + 1) * q + r := by
      dsimp only [q, r]; have := Nat.div_add_mod (A * B) (2 ^ (k + 1)); omega
    have hB_eq : B = 2 * (B / 2) + 1 := by omega
    have hsub : (2 ^ k - A) * B + A * B = 2 ^ k * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2kB : 2 ^ k * B = 2 ^ (k + 1) * (B / 2) + 2 ^ k := by
      conv => lhs; rw [hB_eq]
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2, ← h2k1]
    have hq_le : q ≤ B / 2 := by
      have hlt : A * B < 2 ^ k * B := Nat.mul_lt_mul_of_pos_right hA_lt (by omega)
      have h1 : 2 ^ (k + 1) * q ≤ 2 ^ (k + 1) * (B / 2) + 2 ^ k := by omega
      have h2 : 2 ^ (k + 1) * q < 2 ^ (k + 1) * (B / 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.le_of_not_lt (fun hc => by
        have hge : B / 2 + 1 ≤ q := hc
        have := Nat.mul_le_mul_left (2 ^ (k + 1)) hge; omega)
    have hbit_r : bit k (A * B) = bit k r := (bit_mod_two_pow (j := k) (p := k + 1) (by omega)).symm
    rw [hbit_r, ← bit_mod_two_pow (j := k) (p := k + 1) (by omega)]
    by_cases hrc : r < 2 ^ k
    · have hval : (2 ^ k - A) * B = 2 ^ (k + 1) * (B / 2 - q) + (2 ^ k - r) := by
        have hmul : 2 ^ (k + 1) * (B / 2 - q) + 2 ^ (k + 1) * q = 2 ^ (k + 1) * (B / 2) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
        omega
      have hmod : ((2 ^ k - A) * B) % 2 ^ (k + 1) = 2 ^ k - r := by
        rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, bit_eq_div_mod, bit_eq_div_mod, Nat.div_eq_of_lt hrc, Nat.div_eq_of_lt (by omega)]
    · have hq_lt : q < B / 2 := by
        have hlt : A * B < 2 ^ k * B := Nat.mul_lt_mul_of_pos_right hA_lt (by omega)
        have h1 : 2 ^ (k + 1) * q + 2 ^ k ≤ A * B := by omega
        have h2 : 2 ^ (k + 1) * q < 2 ^ (k + 1) * (B / 2) := by omega
        exact Nat.lt_of_not_le (fun hc => by
          have := Nat.mul_le_mul_left (2 ^ (k + 1)) hc; omega)
      have hval : (2 ^ k - A) * B = 2 ^ (k + 1) * (B / 2 - q - 1) + (2 ^ (k + 1) + 2 ^ k - r) := by
        have hmul : 2 ^ (k + 1) * (B / 2 - q - 1) + 2 ^ (k + 1) + 2 ^ (k + 1) * q = 2 ^ (k + 1) * (B / 2) := by
          have : (B / 2 - q - 1) + 1 + q = B / 2 := by omega
          calc 2 ^ (k + 1) * (B / 2 - q - 1) + 2 ^ (k + 1) + 2 ^ (k + 1) * q
              = 2 ^ (k + 1) * ((B / 2 - q - 1) + 1 + q) := by grind
            _ = 2 ^ (k + 1) * (B / 2) := by rw [this]
        omega
      have hr_gt : 2 ^ k < r := by
        have hev : 2 ^ k % 2 = 0 := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        omega
      have hmod : ((2 ^ k - A) * B) % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ k - r := by
        rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, bit_eq_div_mod, bit_eq_div_mod]
      have hd1 : r / 2 ^ k = 1 := by
        have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
        have hlt2 : r / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hd2 : (2 ^ (k + 1) + 2 ^ k - r) / 2 ^ k = 1 := by
        have hge1 : 1 ≤ (2 ^ (k + 1) + 2 ^ k - r) / 2 ^ k :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
        have hlt2 : (2 ^ (k + 1) + 2 ^ k - r) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hd1, hd2]
  · -- Case `(2^k - A) * (2^k - B)`: congruent to `A * B` mod `2^(k+1)`!
    rw [← bit_mod_two_pow (j := k) (p := k + 1) (by omega)]
    conv => rhs; rw [← bit_mod_two_pow (j := k) (p := k + 1) (by omega)]
    congr 1
    have hAB_ev : (A + B) % 2 = 0 := by omega
    have hsum_eq : (2 ^ k - A) * (2 ^ k - B) + 2 ^ k * (A + B) = 2 ^ k * 2 ^ k + A * B := by
      have h1 : (2 ^ k - A) * (2 ^ k - B) + A * (2 ^ k - B) = 2 ^ k * (2 ^ k - B) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : A * (2 ^ k - B) + A * B = A * 2 ^ k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : 2 ^ k * (2 ^ k - B) + 2 ^ k * B = 2 ^ k * 2 ^ k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      grind
    have hd1 : 2 ^ (k + 1) ∣ 2 ^ k * 2 ^ k := by
      refine ⟨2 ^ (k - 1), ?_⟩
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hd2 : 2 ^ (k + 1) ∣ 2 ^ k * (A + B) := by
      refine ⟨(A + B) / 2, ?_⟩
      have h2e : 2 * ((A + B) / 2) = A + B := by omega
      rw [h2k1, Nat.mul_comm 2 (2 ^ k), Nat.mul_assoc, h2e]
    rcases hd1 with ⟨q1, hq1⟩
    rcases hd2 with ⟨q2, hq2⟩
    have hmod_lhs : ((2 ^ k - A) * (2 ^ k - B) + 2 ^ (k + 1) * q2) % 2 ^ (k + 1) =
        ((2 ^ k - A) * (2 ^ k - B)) % 2 ^ (k + 1) := Nat.add_mul_mod_self_left _ _ _
    have hmod_rhs : (2 ^ (k + 1) * q1 + A * B) % 2 ^ (k + 1) = (A * B) % 2 ^ (k + 1) :=
      Nat.mul_add_mod _ _ _
    rw [← hmod_lhs, ← hmod_rhs, ← hq1, ← hq2, hsum_eq]

/-- **UNIVERSAL 2-QUBIT NEGATION-SYMMETRY REDUCTION (`ALL k ≥ 2`)**:
    `pauli4Sum (2 * (k - 1)) (multColFn k k) = 1024 * pauli4Sum (2 * (k - 2)) (coreFn k)`. -/
theorem pauli4Sum_multColFn_eq_1024_coreFn (k : Nat) (hk : k ≥ 2) :
    pauli4Sum (2 * (k - 1)) (multColFn k k) = 1024 * pauli4Sum (2 * (k - 2)) (coreFn k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  have hn := negUnpack_props m
  rw [← pauli4Sum_affine_bij (2 * (m + 1)) (negUnpack m) (negPack m) 0 (Nat.two_pow_pos _)
        hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2]
  simp only [Nat.xor_zero]
  have hpow2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hpow4 : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, Nat.pow_add]
  have hpowm : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpowm2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; grind
  have hmask : 2 ^ m - 1 < 2 ^ m := by have := Nat.two_pow_pos m; omega
  have hpt : ∀ w, w < 2 ^ (2 * (m + 1)) →
      multColFn (m + 2) (m + 2) (negUnpack m w) % 2 = coreFn (m + 2) (w % 2 ^ (2 * m)) % 2 := by
    intro w hw
    let z_lo := w % 2 ^ (2 * m)
    let t := w / 2 ^ (2 * m)
    have hz_lo : z_lo < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have ht : t < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    let u' := z_lo % 2 ^ m
    let v' := z_lo / 2 ^ m
    have hu' : u' < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv' : v' < 2 ^ m := Nat.div_lt_of_lt_mul (by rw [← hpow2m]; exact hz_lo)
    let u0 := t % 2
    let v0 := t / 2
    have hu0 : u0 < 2 := Nat.mod_lt _ (by decide)
    have hv0 : v0 < 2 := by dsimp only [v0]; omega
    let U := 2 * (u' ^^^ (if u0 = 1 then 2 ^ m - 1 else 0)) + u0
    let V := 2 * (v' ^^^ (if v0 = 1 then 2 ^ m - 1 else 0)) + v0
    have hU : U < 2 ^ (m + 1) := by
      have : u' ^^^ (if u0 = 1 then 2 ^ m - 1 else 0) < 2 ^ m :=
        Nat.xor_lt_two_pow hu' (by split; exact hmask; exact Nat.two_pow_pos m)
      rw [hpowm]; omega
    have hUnp : negUnpack m w = U + 2 ^ (m + 1) * V := rfl
    have hmod : (U + 2 ^ (m + 1) * V) % 2 ^ (m + 1) = U := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hU]
    have hdiv : (U + 2 ^ (m + 1) * V) / 2 ^ (m + 1) = V := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hU, Nat.add_zero]
    unfold multColFn multBit coreFn
    simp only [h1, h2, hUnp, hmod, hdiv]
    congr 1
    have hA_lt : 4 * u' + 1 < 2 ^ (m + 2) := by rw [hpowm2]; omega
    have hB_lt : 4 * v' + 1 < 2 ^ (m + 2) := by rw [hpowm2]; omega
    have h2U : 2 * U + 1 = if u0 = 0 then 4 * u' + 1 else 2 ^ (m + 2) - (4 * u' + 1) := by
      dsimp only [U]
      rcases lt2 hu0 with h | h
      · simp [h]; omega
      · simp only [h, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte, xor_mask_eq_sub hu']
        rw [hpowm2]; omega
    have h2V : 2 * V + 1 = if v0 = 0 then 4 * v' + 1 else 2 ^ (m + 2) - (4 * v' + 1) := by
      dsimp only [V]
      rcases lt2 hv0 with h | h
      · simp [h]; omega
      · simp only [h, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte, xor_mask_eq_sub hv']
        rw [hpowm2]; omega
    rw [h2U, h2V]
    have hbn := bit_neg_odd_mul (m + 2) (4 * u' + 1) (4 * v' + 1) (by omega) hA_lt hB_lt (by omega) (by omega)
    have hbn_sym := bit_neg_odd_mul (m + 2) (4 * v' + 1) (4 * u' + 1) (by omega) hB_lt hA_lt (by omega) (by omega)
    rcases lt2 hu0 with hu0' | hu0' <;>
    rcases lt2 hv0 with hv0' | hv0' <;>
    simp only [hu0', hv0', show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
    · rfl
    · rw [Nat.mul_comm, hbn_sym.1, Nat.mul_comm]
    · exact hbn.1
    · exact hbn.2
  rw [pauli4Sum_congr hpt]
  have hd1 : pauli4Sum (2 * (m + 1)) (fun w => coreFn (m + 2) (w % 2 ^ (2 * m))) =
      pauli4Sum ((2 * m + 1) + 1) (fun w => (fun z => coreFn (m + 2) (z % 2 ^ (2 * m))) (w % 2 ^ (2 * m + 1))) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq]
    apply pauli4Sum_congr; intro w _; dsimp only
    have hp2 : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [Nat.pow_succ]
    rw [hp2, Nat.mod_mul_right_mod]
  rw [hd1, pauli4Sum_add_dummy (2 * m + 1) (fun z => coreFn (m + 2) (z % 2 ^ (2 * m))),
      pauli4Sum_add_dummy (2 * m) (coreFn (m + 2))]
  grind

-- ============================================================================
-- SECTION 2: UNIVERSAL 3RD-QUBIT TOP-BIT REDUCTION (`coreFn k → hFn k`, ALL `k ≥ 4`)
-- ============================================================================

/-- **UNIVERSAL 3RD-QUBIT TOP-BIT REDUCTION (`ALL k ≥ 4`)**:
    `pauli4Sum (2 * (k - 2)) (coreFn k) = 32 * pauli4Sum (2 * k - 5) (hFn k)`. -/
theorem pauli4Sum_coreFn_eq_32_hFn (k : Nat) (hk : k ≥ 4) :
    pauli4Sum (2 * (k - 2)) (coreFn k) = 32 * pauli4Sum (2 * k - 5) (hFn k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  have hk2 : n + 4 - 2 = (n + 1) + 1 := by omega
  have hk3 : n + 4 - 3 = n + 1 := by omega
  have hk5 : 2 * (n + 4) - 5 = 2 * (n + 1) + 1 := by omega
  rw [hk2, hk5]
  let m := n + 1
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
      coreFn (n + 4) (unpackMSB m (cnotSU m w)) % 2 =
      (hFn (n + 4) (w % 2 ^ (2 * m + 1)) + (bit (2 * m + 1) w + bit (2 * m) w * bit (2 * m + 1) w)) % 2 := by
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
    have hX : X < 2 := by dsimp only [X, U]; omega
    have hY : Y < 2 := by rcases lt4 hq with h | h | h | h <;> simp [Y, U, S, h]
    have hS_bit : bit (2 * m) w = S := by rw [bit_eq_div_mod]
    have hU_bit : bit (2 * m + 1) w = U := by
      rw [bit_eq_div_mod, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod2m1 : w % 2 ^ (2 * m + 1) = z_lo + 2 ^ (2 * m) * S := by
      have hw_eq : w = z_lo + 2 ^ (2 * m) * q := by dsimp only [z_lo, q]; have := Nat.div_add_mod w (2 ^ (2 * m)); omega
      have h2m1 : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [Nat.pow_succ]
      have hlt : z_lo + 2 ^ (2 * m) * S < 2 ^ (2 * m + 1) := by
        rw [h2m1]; rcases (by omega : S = 0 ∨ S = 1) with h | h <;> rw [h] <;> omega
      have hw2 : w = 2 ^ (2 * m + 1) * U + (z_lo + 2 ^ (2 * m) * S) := by
        rw [h2m1]; have : q = 2 * U + S := by omega
        calc w = z_lo + 2 ^ (2 * m) * (2 * U + S) := by rw [← this, hw_eq]
          _ = 2 ^ (2 * m) * 2 * U + (z_lo + 2 ^ (2 * m) * S) := by grind
      rw [hw2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hh_eq : hFn (n + 4) (w % 2 ^ (2 * m + 1)) =
        bit (n + 4) ((4 * u_lo + 1) * (4 * v_lo + 1) + S * 2 ^ (n + 3)) := by
      unfold hFn; simp only [hk3, hmod2m1]
      have hd : (z_lo + 2 ^ (2 * m) * S) / 2 ^ (2 * m) = S := by
        rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz_lo, Nat.add_zero]
      have hm : (z_lo + 2 ^ (2 * m) * S) % 2 ^ (2 * m) = z_lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz_lo]
      change bit (n + 4) ((4 * ((z_lo + 2 ^ (2 * m) * S) % 2 ^ (2 * m) % 2 ^ m) + 1) *
          (4 * ((z_lo + 2 ^ (2 * m) * S) % 2 ^ (2 * m) / 2 ^ m) + 1) +
          (z_lo + 2 ^ (2 * m) * S) / 2 ^ (2 * m) * 2 ^ (n + 3)) = _
      rw [hd, hm]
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
      rw [hpowm]; rcases (by omega : X = 0 ∨ X = 1) with h | h <;> rw [h] <;> omega
    have hc_eq : coreFn (n + 4) (unpackMSB m (cnotSU m w)) =
        bit (n + 4) ((4 * (u_lo + 2 ^ m * X) + 1) * (4 * (v_lo + 2 ^ m * Y) + 1)) := by
      unfold coreFn; simp only [hk2, hunp_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt,
          Nat.add_comm (u_lo + 2 ^ m * X), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hu_lt]
      simp only [Nat.add_zero]
    rw [hc_eq, hh_eq, hS_bit, hU_bit]
    -- Expand `(4*(u_lo + 2^m X) + 1)(4*(v_lo + 2^m Y) + 1)` mod `2^(n+5)`!
    -- Since `4 * 2^m = 2^(m+2) = 2^(n+3)`:
    have h4m : 4 * 2 ^ m = 2 ^ (n + 3) := by
      dsimp only [m]; have h4 : (4 : Nat) = 2 ^ 2 := rfl; rw [h4, ← Nat.pow_add]; congr 1; omega
    have h16m : 16 * 2 ^ m = 2 ^ (n + 5) := by
      dsimp only [m]; have h16 : (16 : Nat) = 2 ^ 4 := rfl; rw [h16, ← Nat.pow_add]; congr 1; omega
    have h16m2 : 16 * (2 ^ m * 2 ^ m) = 2 ^ (n + 5) * 2 ^ (n + 1) := by
      dsimp only [m]; have h16 : (16 : Nat) = 2 ^ 4 := rfl
      rw [h16, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hexp : (4 * (u_lo + 2 ^ m * X) + 1) * (4 * (v_lo + 2 ^ m * Y) + 1) =
        ((4 * u_lo + 1) * (4 * v_lo + 1) + 2 ^ (n + 3) * (X + Y)) +
        2 ^ (n + 5) * (X * v_lo + Y * u_lo + 2 ^ (n + 1) * (X * Y)) := by
      calc (4 * (u_lo + 2 ^ m * X) + 1) * (4 * (v_lo + 2 ^ m * Y) + 1)
          = (4 * u_lo + 1) * (4 * v_lo + 1) + (4 * 2 ^ m) * (X + Y) +
            (16 * 2 ^ m) * (X * v_lo + Y * u_lo) + (16 * (2 ^ m * 2 ^ m)) * (X * Y) := by grind
        _ = ((4 * u_lo + 1) * (4 * v_lo + 1) + 2 ^ (n + 3) * (X + Y)) +
            2 ^ (n + 5) * (X * v_lo + Y * u_lo + 2 ^ (n + 1) * (X * Y)) := by rw [h4m, h16m, h16m2]; grind
    -- Note `X + Y = S + 2 * ((U + U * S) % 2)`!
    have hXY_eq : X + Y = S + 2 * ((U + U * S) % 2) := by
      rcases lt4 hq with h | h | h | h <;> simp [X, Y, U, S, h]
    have h2n4 : 2 ^ (n + 3) * 2 = 2 ^ (n + 4) := (Nat.pow_succ 2 (n + 3)).symm
    have hbit_mod : bit (n + 4) ((4 * (u_lo + 2 ^ m * X) + 1) * (4 * (v_lo + 2 ^ m * Y) + 1)) =
        bit (n + 4) ((4 * u_lo + 1) * (4 * v_lo + 1) + S * 2 ^ (n + 3) + 2 ^ (n + 4) * ((U + U * S) % 2)) := by
      rw [← bit_mod_two_pow (j := n + 4) (p := n + 5) (by omega)]
      conv => rhs; rw [← bit_mod_two_pow (j := n + 4) (p := n + 5) (by omega)]
      rw [hexp, Nat.add_mul_mod_self_left, hXY_eq]
      congr 2
      calc (4 * u_lo + 1) * (4 * v_lo + 1) + 2 ^ (n + 3) * (S + 2 * ((U + U * S) % 2))
          = (4 * u_lo + 1) * (4 * v_lo + 1) + S * 2 ^ (n + 3) + (2 ^ (n + 3) * 2) * ((U + U * S) % 2) := by grind
        _ = (4 * u_lo + 1) * (4 * v_lo + 1) + S * 2 ^ (n + 3) + 2 ^ (n + 4) * ((U + U * S) % 2) := by rw [h2n4]
    rw [hbit_mod, bit_eq_div_mod, bit_eq_div_mod, Nat.add_comm _ (2 ^ (n + 4) * _),
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_comm S U]
    omega
  rw [pauli4Sum_congr hpt]
  have hq : IsQuadratic (2 * (m + 1)) (fun w => bit (2 * m + 1) w + bit (2 * m) w * bit (2 * m + 1) w) :=
    isQuadratic_add (2 * (m + 1)) _ _
      (isQuadratic_bit (2 * (m + 1)) (2 * m + 1) (by omega))
      (isQuadratic_bit_mul (2 * (m + 1)) (2 * m) (2 * m + 1) (by omega) (by omega))
  rw [pauli4Sum_add_quadratic (2 * (m + 1)) _ _ hq]
  have hm2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [hm2, pauli4Sum_add_dummy (2 * m + 1) (hFn (n + 4))]

/-- **COMBINED 3-QUBIT IRREDUCIBLE REDUCTION (`ALL k ≥ 4`)**:
    `pauli4Sum (2 * (k - 1)) (multColFn k k) = 32768 * pauli4Sum (2 * k - 5) (hFn k)`. -/
theorem pauli4Sum_multColFn_eq_32768_hFn (k : Nat) (hk : k ≥ 4) :
    pauli4Sum (2 * (k - 1)) (multColFn k k) = 32768 * pauli4Sum (2 * k - 5) (hFn k) := by
  rw [pauli4Sum_multColFn_eq_1024_coreFn k (by omega), pauli4Sum_coreFn_eq_32_hFn k hk]
  grind

-- ============================================================================
-- SECTION 3: CLEAN HEADLINE COROLLARIES ON `hFn k` (`v_2(N_odd) = 12`) & `b`-INDEPENDENCE
-- ============================================================================

/-- **HEADLINE COROLLARY A — UNIVERSAL IRREDUCIBLE MULTIPLICATION LAW (`ALL k ≥ 7`)**:
    On the `dim K = 0` irreducible `(2k - 5)`-qubit core `hFn k`:
      1. `pauli4Sum (2*k - 5) (hFn k) = D_k * 2^(2*k + 8)` (`D_k` odd),
      2. `2^(8*k - 33) * pauli4Sum (2*k - 5) (hFn k) = D_k * 2^(10*k - 25)` (`2^{M_2(h_k)} = 2^{8k-33}/D_k`),
      3. `N_odd (2*k - 5) (hFn k) = 2^12 * q_odd` (`q_odd` odd, i.e., `v_2(N_odd(h_k)) = 12` constant for all `k ≥ 7`)! -/
theorem universal_irreducible_hFn_law (k : Nat) (hk : k ≥ 7) :
    ∃ D_k : Nat,
      D_k % 2 = 1 ∧
      pauli4Sum (2 * k - 5) (hFn k) = (D_k : Int) * (2 : Int) ^ (2 * k + 8) ∧
      (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * k - 5) (hFn k) = (D_k : Int) * (2 : Int) ^ (10 * k - 25) ∧
      ∃ q_odd : Nat, q_odd % 2 = 1 ∧ N_odd (2 * k - 5) (hFn k) = 2 ^ 12 * q_odd := by
  rcases T4_total_exact_2adic k hk with ⟨D_k, hodd, hT4⟩
  have hM := pauli4Sum_eq_512_T4_total k (by omega)
  rw [hT4, pauli4Sum_multColFn_eq_32768_hFn k (by omega)] at hM
  have h512 : (512 : Int) = (2 : Int) ^ 9 := rfl
  have h32768 : (32768 : Int) = (2 : Int) ^ 15 := rfl
  have hpow : (2 : Int) ^ 9 * ((2 : Int) ^ (2 * k + 14) * (D_k : Int)) =
      (2 : Int) ^ 15 * ((D_k : Int) * (2 : Int) ^ (2 * k + 8)) := by
    have hp1 : (2 : Int) ^ 9 * (2 : Int) ^ (2 * k + 14) = (2 : Int) ^ 15 * (2 : Int) ^ (2 * k + 8) := by
      rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    grind
  rw [h512, h32768, hpow] at hM
  have hh : pauli4Sum (2 * k - 5) (hFn k) = (D_k : Int) * (2 : Int) ^ (2 * k + 8) := by
    exact Int.eq_of_mul_eq_mul_left (by decide : ((2 : Int) ^ 15) ≠ 0) hM
  have hscale : (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * k - 5) (hFn k) =
      (D_k : Int) * (2 : Int) ^ (10 * k - 25) := by
    rw [hh]
    have hp : (2 : Int) ^ (8 * k - 33) * (2 : Int) ^ (2 * k + 8) = (2 : Int) ^ (10 * k - 25) := by
      rw [← Int.pow_add]; congr 1; omega
    grind
  -- Derive `v_2(N_odd (2*k - 5) (hFn k)) = 12`!
  have hN := pauli4Sum_eq_N_odd (2 * k - 5) (hFn k)
  rw [hh] at hN
  have hpow_split : (2 : Int) ^ (2 * k + 8) = (2 : Int) ^ (2 * k - 5) * (2 : Int) ^ 13 := by
    rw [← Int.pow_add]; congr 1; omega
  rw [hpow_split] at hN
  have hpos : (2 : Int) ^ (2 * k - 5) ≠ 0 := by
    have : (0 : Int) < (2 : Int) ^ (2 * k - 5) := by
      rw [← natCast_two_pow_ir]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
    omega
  have hcancel : (D_k : Int) * (2 : Int) ^ 13 =
      (2 : Int) ^ (4 * (2 * k - 5)) - 2 * (N_odd (2 * k - 5) (hFn k) : Int) := by
    apply Int.eq_of_mul_eq_mul_left hpos; grind
  have h4n : (2 : Int) ^ (4 * (2 * k - 5)) = 2 * (2 : Int) ^ 12 * (2 : Int) ^ (8 * k - 33) := by
    have h2 : (2 : Int) * (2 : Int) ^ 12 * (2 : Int) ^ (8 * k - 33) =
        (2 : Int) ^ 1 * (2 : Int) ^ 12 * (2 : Int) ^ (8 * k - 33) := by simp
    rw [h2, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have h13 : (2 : Int) ^ 13 = 2 * (2 : Int) ^ 12 := rfl
  rw [h4n, h13] at hcancel
  have hN_eq : (N_odd (2 * k - 5) (hFn k) : Int) =
      (2 : Int) ^ 12 * ((2 : Int) ^ (8 * k - 33) - (D_k : Int)) := by grind
  have hD_le : D_k ≤ 2 ^ (8 * k - 33) := by
    have hnn : (0 : Int) ≤ (N_odd (2 * k - 5) (hFn k) : Int) := Int.natCast_nonneg _
    rw [hN_eq] at hnn
    have hge0 : (0 : Int) ≤ (2 : Int) ^ (8 * k - 33) - (D_k : Int) := by omega
    have hcast : ((D_k : Nat) : Int) ≤ ((2 ^ (8 * k - 33) : Nat) : Int) := by
      rw [natCast_two_pow_ir]; omega
    exact Int.ofNat_le.mp hcast
  let q_odd : Nat := 2 ^ (8 * k - 33) - D_k
  have hev : 2 ^ (8 * k - 33) % 2 = 0 := by
    have : 8 * k - 33 = (8 * k - 34) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hq_odd : q_odd % 2 = 1 := by omega
  have hN_nat : N_odd (2 * k - 5) (hFn k) = 2 ^ 12 * q_odd := by
    apply Int.ofNat.inj
    change ((N_odd (2 * k - 5) (hFn k) : Nat) : Int) = ((2 ^ 12 * q_odd : Nat) : Int)
    rw [hN_eq, Int.natCast_mul, natCast_two_pow_ir]
    congr 1; dsimp only [q_odd]; rw [Int.ofNat_sub hD_le, natCast_two_pow_ir]
  exact ⟨D_k, hodd, hh, hscale, q_odd, hq_odd, hN_nat⟩

/-- **HEADLINE COROLLARY B — EXPLICIT `b`-INDEPENDENCE (`∃ D_k` OUTSIDE `∀ b ≥ k`)**:
    Fixes the quantifier order so `D_k` is explicitly independent of bit-width `b` in Lean! -/
theorem universal_multiplication_magic_law_b_indep (k : Nat) (hk : k ≥ 7) :
    ∃ D_k : Nat,
      D_k % 2 = 1 ∧
      ∀ b, b ≥ k →
        (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * (b - 1)) (multColFn k b) =
          (D_k : Int) * (2 : Int) ^ (10 * (b - 1)) := by
  rcases T4_total_exact_2adic k hk with ⟨D_k, hodd, hT4⟩
  refine ⟨D_k, hodd, fun b hb => ?_⟩
  rw [pauli4Sum_multColFn_scale k b (by omega) hb, pauli4Sum_eq_512_T4_total k (by omega), hT4]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  have h512 : (512 : Int) = (2 : Int) ^ 9 := rfl
  rw [h32, h512, ← Int.pow_mul]
  have hreord : (2 : Int) ^ (8 * k - 33) * ((2 : Int) ^ (5 * (2 * (b - k))) * ((2 : Int) ^ 9 * ((2 : Int) ^ (2 * k + 14) * (D_k : Int)))) =
      (D_k : Int) * ((2 : Int) ^ (8 * k - 33) * (2 : Int) ^ (5 * (2 * (b - k))) * (2 : Int) ^ 9 * (2 : Int) ^ (2 * k + 14)) := by
    grind
  rw [hreord, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
  congr 2; omega

-- ============================================================================
-- SECTION 4: EXACT LOW-COLUMN ADDITION-TO-MULTIPLICATION BRIDGES (`k = 4` AND `k = 5`)
-- ============================================================================

/-- **COLUMN 4 = 2-BIT ADDITION CARRY + 1 CZ GATE**:
    `coreFn 4 z = (addCarryFn 2 z + bit 0 z * bit 2 z) % 2` for all `z < 16`, and
    on the 3-qubit irreducible cores `hFn 4 z = (gFn 2 z + bit 0 z * bit 1 z) % 2` for all `z < 8`! -/
theorem col4_bridge_exact :
    (∀ z, z < 16 → coreFn 4 z = (addCarryFn 2 z + bit 0 z * bit 2 z) % 2) ∧
    (∀ z, z < 8 → hFn 4 z = (gFn 2 z + bit 0 z * bit 1 z) % 2) := by
  constructor
  · have h : (List.range 16).all (fun z => decide (coreFn 4 z = (addCarryFn 2 z + bit 0 z * bit 2 z) % 2)) = true := by decide
    intro z hz
    have hmem : z ∈ List.range 16 := List.mem_range.mpr hz
    exact of_decide_eq_true (List.all_eq_true.mp h z hmem)
  · have h : (List.range 8).all (fun z => decide (hFn 4 z = (gFn 2 z + bit 0 z * bit 1 z) % 2)) = true := by decide
    intro z hz
    have hmem : z ∈ List.range 8 := List.mem_range.mpr hz
    exact of_decide_eq_true (List.all_eq_true.mp h z hmem)

theorem h4_pauli4_eq_g2 : pauli4Sum 3 (hFn 4) = pauli4Sum 3 (gFn 2) := by
  have hcon : pauli4Sum 3 (hFn 4) = pauli4Sum 3 (fun z => gFn 2 z + bit 0 z * bit 1 z) :=
    pauli4Sum_congr (fun z hz => by rw [col4_bridge_exact.2 z hz, Nat.mod_mod])
  rw [hcon, pauli4Sum_add_quadratic 3 _ _ (isQuadratic_bit_mul 3 0 1 (by decide) (by decide))]

/-- Explicit `GL_6(F_2)` linear bijection `L5` sending `(u0,u1,u2,v0,v1,v2)` to `(x0,x1,x2,y0,y1,y2)`:
    `x0 = u0 ^ u2 ^ v1 ^ v2`, `x1 = u2 ^ v0 ^ v2`, `x2 = u1 ^ v2`, `y0 = v0`, `y1 = v0 ^ v1`, `y2 = u2`. -/
def L5 (z : Nat) : Nat :=
  let u0 := bit 0 z; let u1 := bit 1 z; let u2 := bit 2 z
  let v0 := bit 3 z; let v1 := bit 4 z; let v2 := bit 5 z
  let x0 := (u0 + u2 + v1 + v2) % 2
  let x1 := (u2 + v0 + v2) % 2
  let x2 := (u1 + v2) % 2
  let y0 := v0
  let y1 := (v0 + v1) % 2
  let y2 := u2
  x0 + 2 * x1 + 4 * x2 + 8 * y0 + 16 * y1 + 32 * y2

/-- Exact upper-triangular inverse of `L5` on `[0, 64)`. -/
def L5inv (w : Nat) : Nat :=
  let x0 := bit 0 w; let x1 := bit 1 w; let x2 := bit 2 w
  let y0 := bit 3 w; let y1 := bit 4 w; let y2 := bit 5 w
  let u2 := y2
  let v0 := y0
  let v1 := (y0 + y1) % 2
  let v2 := (x1 + y2 + y0) % 2
  let u1 := (x2 + v2) % 2
  let u0 := (x0 + u2 + v1 + v2) % 2
  u0 + 2 * u1 + 4 * u2 + 8 * v0 + 16 * v1 + 32 * v2

/-- Explicit degree-2 Clifford phase `Q5` on 6 bits (`u0,u1,u2,v0,v1,v2`). -/
def Q5 (z : Nat) : Nat :=
  let u0 := bit 0 z; let u1 := bit 1 z; let u2 := bit 2 z
  let v0 := bit 3 z; let v1 := bit 4 z; let v2 := bit 5 z
  (u2 + u1 * u2 + v0 + u0 * v0 + u2 * v0 + v1 + u0 * v1 + u1 * v1 + u2 * v1 + v0 * v2 + v1 * v2) % 2

/-- **COLUMN 5 = 3-BIT ADDITION CARRY UP TO `AGL_6(F_2)` + QUADRATIC CLIFFORD PHASE**:
    1. `L5` is an invertible `GL_6(F_2)` linear map on `[0, 64)` with inverse `L5inv`,
    2. `coreFn 5 z = (addCarryFn 3 (L5 z ^^^ 7) + Q5 z) % 2` for all `z < 64`,
    3. `pauli4Sum 6 (coreFn 5) = pauli4Sum 6 (addCarryFn 3)`,
    4. `pauli4Sum 5 (hFn 5) = pauli4Sum 5 (gFn 3) = 113 * 2^16` (and `2^{M_2(M_5)} = 512/113` for ALL `b ≥ 5`!). -/
theorem core5_equiv_addCarry3_exact :
    (∀ z, z < 64 → L5 z < 64) ∧
    (∀ w, w < 64 → L5inv w < 64) ∧
    (∀ z, z < 64 → L5inv (L5 z) = z) ∧
    (∀ w, w < 64 → L5 (L5inv w) = w) ∧
    (∀ x y, x < 64 → y < 64 → L5 (x ^^^ y) = L5 x ^^^ L5 y) ∧
    (∀ z, z < 64 → coreFn 5 z = (addCarryFn 3 (L5 z ^^^ 7) + Q5 z) % 2) := by
  have h1 : (List.range 64).all (fun z => decide (L5 z < 64 ∧ L5inv z < 64 ∧ L5inv (L5 z) = z ∧ L5 (L5inv z) = z ∧
      coreFn 5 z = (addCarryFn 3 (L5 z ^^^ 7) + Q5 z) % 2)) = true := by decide
  have h2 : (List.range 64).all (fun x => (List.range 64).all (fun y => decide (L5 (x ^^^ y) = L5 x ^^^ L5 y))) = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; exact (of_decide_eq_true (List.all_eq_true.mp h1 z (List.mem_range.mpr hz))).1
  · intro w hw; exact (of_decide_eq_true (List.all_eq_true.mp h1 w (List.mem_range.mpr hw))).2.1
  · intro z hz; exact (of_decide_eq_true (List.all_eq_true.mp h1 z (List.mem_range.mpr hz))).2.2.1
  · intro w hw; exact (of_decide_eq_true (List.all_eq_true.mp h1 w (List.mem_range.mpr hw))).2.2.2.1
  · intro x y hx hy
    have hx' := List.all_eq_true.mp h2 x (List.mem_range.mpr hx)
    exact of_decide_eq_true (List.all_eq_true.mp hx' y (List.mem_range.mpr hy))
  · intro z hz; exact (of_decide_eq_true (List.all_eq_true.mp h1 z (List.mem_range.mpr hz))).2.2.2.2

theorem isQuadratic_Q5 : IsQuadratic 6 Q5 := by
  have h1 : IsQuadratic 6 (fun z =>
      bit 2 z + bit 1 z * bit 2 z + bit 3 z + bit 0 z * bit 3 z + bit 2 z * bit 3 z +
      bit 4 z + bit 0 z * bit 4 z + bit 1 z * bit 4 z + bit 2 z * bit 4 z +
      bit 3 z * bit 5 z + bit 4 z * bit 5 z) :=
    isQuadratic_add 6 _ _
      (isQuadratic_add 6 _ _
        (isQuadratic_add 6 _ _
          (isQuadratic_add 6 _ _
            (isQuadratic_add 6 _ _
              (isQuadratic_add 6 _ _
                (isQuadratic_add 6 _ _
                  (isQuadratic_add 6 _ _
                    (isQuadratic_add 6 _ _
                      (isQuadratic_add 6 _ _
                        (isQuadratic_bit 6 2 (by decide))
                        (isQuadratic_bit_mul 6 1 2 (by decide) (by decide)))
                      (isQuadratic_bit 6 3 (by decide)))
                    (isQuadratic_bit_mul 6 0 3 (by decide) (by decide)))
                  (isQuadratic_bit_mul 6 2 3 (by decide) (by decide)))
                (isQuadratic_bit 6 4 (by decide)))
              (isQuadratic_bit_mul 6 0 4 (by decide) (by decide)))
            (isQuadratic_bit_mul 6 1 4 (by decide) (by decide)))
          (isQuadratic_bit_mul 6 2 4 (by decide) (by decide)))
        (isQuadratic_bit_mul 6 3 5 (by decide) (by decide)))
      (isQuadratic_bit_mul 6 4 5 (by decide) (by decide))
  intro a ha
  rcases h1 a ha with ⟨c, w, hw, hqw⟩
  refine ⟨c, w, hw, fun x hx => ?_⟩
  have hqx : Q5 x % 2 = (bit 2 x + bit 1 x * bit 2 x + bit 3 x + bit 0 x * bit 3 x + bit 2 x * bit 3 x +
      bit 4 x + bit 0 x * bit 4 x + bit 1 x * bit 4 x + bit 2 x * bit 4 x +
      bit 3 x * bit 5 x + bit 4 x * bit 5 x) % 2 := by unfold Q5; simp
  have hqa : Q5 (x ^^^ a) % 2 = (bit 2 (x ^^^ a) + bit 1 (x ^^^ a) * bit 2 (x ^^^ a) + bit 3 (x ^^^ a) +
      bit 0 (x ^^^ a) * bit 3 (x ^^^ a) + bit 2 (x ^^^ a) * bit 3 (x ^^^ a) +
      bit 4 (x ^^^ a) + bit 0 (x ^^^ a) * bit 4 (x ^^^ a) + bit 1 (x ^^^ a) * bit 4 (x ^^^ a) +
      bit 2 (x ^^^ a) * bit 4 (x ^^^ a) + bit 3 (x ^^^ a) * bit 5 (x ^^^ a) +
      bit 4 (x ^^^ a) * bit 5 (x ^^^ a)) % 2 := by unfold Q5; simp
  have hsum := hqw x hx
  dsimp only at hsum
  omega

theorem h5_pauli4_eq_g3 :
    pauli4Sum 6 (coreFn 5) = pauli4Sum 6 (addCarryFn 3) ∧
    pauli4Sum 5 (hFn 5) = pauli4Sum 5 (gFn 3) ∧
    pauli4Sum 5 (hFn 5) = 113 * (2 : Int) ^ 16 := by
  have he := core5_equiv_addCarry3_exact
  have hc : pauli4Sum 6 (coreFn 5) = pauli4Sum 6 (addCarryFn 3) := by
    have hcon : pauli4Sum 6 (coreFn 5) = pauli4Sum 6 (fun z => addCarryFn 3 (L5 z ^^^ 7) + Q5 z) :=
      pauli4Sum_congr (fun z hz => by rw [he.2.2.2.2.2 z hz, Nat.mod_mod])
    rw [hcon, pauli4Sum_add_quadratic 6 _ _ isQuadratic_Q5]
    exact pauli4Sum_affine_bij 6 L5 L5inv 7 (by decide) he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 (addCarryFn 3)
  have h5_eq : pauli4Sum 5 (hFn 5) = pauli4Sum 5 (gFn 3) := by
    have h1 := pauli4Sum_coreFn_eq_32_hFn 5 (by decide)
    have h2 := pauli4Sum_addCarryFn_eq_32_gFn 3 (by decide)
    change pauli4Sum 6 (coreFn 5) = 32 * pauli4Sum 5 (hFn 5) at h1
    change pauli4Sum 6 (addCarryFn 3) = 32 * pauli4Sum 5 (gFn 3) at h2
    omega
  have hval : pauli4Sum 5 (hFn 5) = 113 * (2 : Int) ^ 16 := by
    have ha3 : 5 * pauli4Sum 6 (addCarryFn 3) = 565 * (2 : Int) ^ 21 := addition_carry_pauli4_exact 3 (by decide)
    have h2 := pauli4Sum_addCarryFn_eq_32_gFn 3 (by decide)
    change pauli4Sum 6 (addCarryFn 3) = 32 * pauli4Sum 5 (gFn 3) at h2
    rw [h5_eq]; omega
  exact ⟨hc, h5_eq, hval⟩

/-- **COLUMN 5 EXACT `2^{M_2(M_5)} = 512 / 113` FOR ALL BIT-WIDTHS `b ≥ 5 → ∞` IN LEAN 4**:
    `512 * pauli4Sum (2 * (b - 1)) (multColFn 5 b) = 113 * 2 ^ (10 * (b - 1))`! -/
theorem column5_exact_magic_all_b (b : Nat) (hb : b ≥ 5) :
    512 * pauli4Sum (2 * (b - 1)) (multColFn 5 b) = 113 * (2 : Int) ^ (10 * (b - 1)) := by
  rw [pauli4Sum_multColFn_scale 5 b (by decide) hb,
      pauli4Sum_multColFn_eq_32768_hFn 5 (by decide),
      show 2 * 5 - 5 = 5 by decide, h5_pauli4_eq_g3.2.2]
  have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
  have h512 : (512 : Int) = (2 : Int) ^ 9 := rfl
  have h32768 : (32768 : Int) = (2 : Int) ^ 15 := rfl
  rw [h32, h512, h32768, ← Int.pow_mul]
  have hre : (2 : Int) ^ 9 * ((2 : Int) ^ (5 * (2 * (b - 5))) * ((2 : Int) ^ 15 * (113 * (2 : Int) ^ 16))) =
      113 * ((2 : Int) ^ 9 * (2 : Int) ^ (5 * (2 * (b - 5))) * (2 : Int) ^ 15 * (2 : Int) ^ 16) := by grind
  rw [hre, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
  congr 2; omega

end MultiplicationMagic
