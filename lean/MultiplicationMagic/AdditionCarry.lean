/-
  MultiplicationMagic/AdditionCarry.lean
  EXACT CLOSED-FORM GOWERS U^2 AND U^3 (2-RENYI STABILIZER ENTROPY) THEOREMS
  FOR THE k-BIT BINARY ADDITION CARRY FUNCTION `c_k(x, y) = 1[x + y ≥ 2^k]`:

    1. `addition_carry_U2_exact` (ALL `k ≥ 0`):
         `7 * gowers2Sum (2 * k) (addCarryFn k) = (2^(3*k) + 6) * 2^(3*k)`
         i.e. `||(-1)^{c_k}||_{U^2}^4 = 1/7 + (6/7) * 8^{-k} -> 1/7`.
    2. `addition_carry_pauli4_exact` (ALL `k ≥ 1`):
         `5 * pauli4Sum (2 * k) (addCarryFn k) = (2^(4*k - 3) + 15 * 2^(k - 1) - 7) * 2^(6*k + 3)`
         i.e. `2^{-M_2(c_k)} = 1/5 + 3/2^{3k-2} - 7/(5 * 2^{4k-3}) -> 1/5` (`M_2(c_k) -> log_2 5`).
    3. `addition_carry_D_odd` (ALL `k ≥ 2`):
         `∃ D_k, D_k % 2 = 1 ∧ 5 * D_k = 2^(4*k - 3) + 15 * 2^(k - 1) - 7 ∧`
         `pauli4Sum (2 * k) (addCarryFn k) = D_k * 2^(6*k + 3)` (so `v_2(N_odd(c_k)) = 4k + 2`).
    4. `pauli4Sum_addCarryFn_eq_32_gFn` (ALL `k ≥ 1`):
         `pauli4Sum (2 * k) (addCarryFn k) = 32 * pauli4Sum (2 * k - 1) (gFn k)`
         where `g_k(S, x, y) = S * c_{k-1}(x, y)` is the `dim K = 0` irreducible form on `2k - 1` qubits!

  Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import MultiplicationMagic.GowersU3

namespace MultiplicationMagic

/-- Binary addition carry bit `c_k(x, y) = 1[x + y ≥ 2^k]` on `2*k` bits (`x = z % 2^k`, `y = z / 2^k`). -/
@[inline] def addCarryFn (k : Nat) (z : Nat) : Nat :=
  if (z % 2 ^ k) + (z / 2 ^ k) ≥ 2 ^ k then 1 else 0

/-- Irreducible `(2k - 1)`-qubit addition carry `g_k(S, x_lo, y_lo) = S * c_{k-1}(x_lo, y_lo)` (`k ≥ 1`).
    Encoding: `z % 2^(2*(k-1))` packs `(x_lo, y_lo)`, and `z / 2^(2*(k-1))` is `S ∈ {0, 1}`. -/
@[inline] def gFn (k : Nat) (z : Nat) : Nat :=
  (z / 2 ^ (2 * (k - 1))) * addCarryFn (k - 1) (z % 2 ^ (2 * (k - 1)))

private theorem lt2_ac {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega
private theorem lt4_ac {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega

theorem addCarryFn_eq_bit (k z : Nat) (hz : z < 2 ^ (2 * k)) :
    addCarryFn k z = bit k (z % 2 ^ k + z / 2 ^ k) := by
  have hx : z % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hy : z / 2 ^ k < 2 ^ k := by
    have h2 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [h2] at hz; exact Nat.div_lt_of_lt_mul hz
  unfold addCarryFn
  rw [bit_eq_div_mod]
  by_cases h : z % 2 ^ k + z / 2 ^ k ≥ 2 ^ k
  · simp only [h, ↓reduceIte]
    have hlt2 : z % 2 ^ k + z / 2 ^ k < 2 * 2 ^ k := by omega
    have hdiv1 : (z % 2 ^ k + z / 2 ^ k) / 2 ^ k = 1 := by
      have hge1 : 1 ≤ (z % 2 ^ k + z / 2 ^ k) / 2 ^ k :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      have hlt2' : (z % 2 ^ k + z / 2 ^ k) / 2 ^ k < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    rw [hdiv1]
  · simp only [h, ↓reduceIte]
    rw [Nat.div_eq_of_lt (by omega)]

-- ============================================================================
-- SECTION 1: MSB PACKING BIJECTION `(x_lo, X, y_lo, Y) ↔ (x_lo, y_lo, X, Y)`
-- ============================================================================

/-- Pack `2*(k+1)`-bit integer `z = (x_lo + 2^k * X) + 2^(k+1) * (y_lo + 2^k * Y)` into
    `(x_lo + 2^k * y_lo) + 2^(2*k) * (X + 2 * Y)`. -/
def packMSB (k z : Nat) : Nat :=
  let x := z % 2 ^ (k + 1)
  let y := z / 2 ^ (k + 1)
  let x_lo := x % 2 ^ k
  let X := x / 2 ^ k
  let y_lo := y % 2 ^ k
  let Y := y / 2 ^ k
  (x_lo + 2 ^ k * y_lo) + 2 ^ (2 * k) * (X + 2 * Y)

/-- Inverse of `packMSB k`: unpack `(z_lo, m)` (`z_lo < 2^(2*k)`, `m < 4`) back to `(x, y)`. -/
def unpackMSB (k w : Nat) : Nat :=
  let z_lo := w % 2 ^ (2 * k)
  let m := w / 2 ^ (2 * k)
  let x_lo := z_lo % 2 ^ k
  let y_lo := z_lo / 2 ^ k
  let X := m % 2
  let Y := m / 2
  (x_lo + 2 ^ k * X) + 2 ^ (k + 1) * (y_lo + 2 ^ k * Y)

private theorem testBit_packMSB_eq (k z i : Nat) (hz : z < 2 ^ (2 * (k + 1))) :
    (packMSB k z).testBit i =
      if i < k then z.testBit i
      else if i < 2 * k then z.testBit (i + 1)
      else if i = 2 * k then z.testBit k
      else if i = 2 * k + 1 then z.testBit (2 * k + 1)
      else false := by
  have hpow2 : 2 ^ (2 * (k + 1)) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hpowk : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  let x := z % 2 ^ (k + 1)
  let y := z / 2 ^ (k + 1)
  have hx : x < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : y < 2 ^ (k + 1) := by rw [hpow2] at hz; exact Nat.div_lt_of_lt_mul hz
  let x_lo := x % 2 ^ k
  let X := x / 2 ^ k
  let y_lo := y % 2 ^ k
  let Y := y / 2 ^ k
  have hx_lo : x_lo < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy_lo : y_lo < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hX : X < 2 := Nat.div_lt_of_lt_mul (by rw [← hpowk]; exact hx)
  have hY : Y < 2 := Nat.div_lt_of_lt_mul (by rw [← hpowk]; exact hy)
  have hz_eq : z = x + 2 ^ (k + 1) * y := by
    dsimp only [x, y]; have := Nat.div_add_mod z (2 ^ (k + 1)); omega
  have hx_eq : x = x_lo + 2 ^ k * X := by
    dsimp only [x_lo, X]; have := Nat.div_add_mod x (2 ^ k); omega
  have hy_eq : y = y_lo + 2 ^ k * Y := by
    dsimp only [y_lo, Y]; have := Nat.div_add_mod y (2 ^ k); omega
  have hlo_lt : x_lo + 2 ^ k * y_lo < 2 ^ (2 * k) := by
    rw [hpow2k]
    have : y_lo + 1 ≤ 2 ^ k := hy_lo
    have hm := Nat.mul_le_mul_left (2 ^ k) this
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  have hm_lt : X + 2 * Y < 4 := by omega
  change ((x_lo + 2 ^ k * y_lo) + 2 ^ (2 * k) * (X + 2 * Y)).testBit i = _
  rw [testBit_add_mul_two_pow hlo_lt]
  by_cases hi1 : i < k
  · have hi2k : i < 2 * k := by omega
    have hik1 : i < k + 1 := by omega
    simp only [hi2k, hi1, ↓reduceIte]
    rw [testBit_add_mul_two_pow hx_lo, hz_eq, testBit_add_mul_two_pow hx, hx_eq, testBit_add_mul_two_pow hx_lo]
    simp [hi1, hik1]
  · by_cases hi2 : i < 2 * k
    · simp only [hi1, hi2, ↓reduceIte]
      rw [testBit_add_mul_two_pow hx_lo]
      simp only [hi1, ↓reduceIte]
      rw [hz_eq, testBit_add_mul_two_pow hx]
      have hge : ¬ (i + 1 < k + 1) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : i + 1 - (k + 1) = i - k := by omega
      rw [hsub, hy_eq, testBit_add_mul_two_pow hy_lo]
      have hlt : i - k < k := by omega
      simp [hlt]
    · simp only [hi1, hi2, ↓reduceIte]
      by_cases hi3 : i = 2 * k
      · subst hi3
        simp only [Nat.sub_self, ↓reduceIte]
        have hX0 : (X + 2 * Y).testBit 0 = X.testBit 0 := by
          have h1 : 2 ^ 1 = 2 := rfl
          have h2 : X < 2 ^ 1 := by omega
          rw [← h1, testBit_add_mul_two_pow h2]; simp
        rw [hX0, hz_eq, testBit_add_mul_two_pow hx]
        have hklt : k < k + 1 := by omega
        simp only [hklt, ↓reduceIte]
        rw [hx_eq, testBit_add_mul_two_pow hx_lo]
        simp
      · by_cases hi4 : i = 2 * k + 1
        · subst hi4
          simp only [hi3, ↓reduceIte]
          have hsub : 2 * k + 1 - 2 * k = 1 := by omega
          rw [hsub]
          have hY0 : (X + 2 * Y).testBit 1 = Y.testBit 0 := by
            have h1 : 2 ^ 1 = 2 := rfl
            have h2 : X < 2 ^ 1 := by omega
            rw [← h1, testBit_add_mul_two_pow h2]; simp
          rw [hY0, hz_eq, testBit_add_mul_two_pow hx]
          have hge : ¬ (2 * k + 1 < k + 1) := by omega
          simp only [hge, ↓reduceIte]
          have hsub2 : 2 * k + 1 - (k + 1) = k := by omega
          rw [hsub2, hy_eq, testBit_add_mul_two_pow hy_lo]
          simp
        · simp only [hi3, hi4, ↓reduceIte]
          have hge2 : 2 ≤ i - 2 * k := by omega
          have hlt4 : X + 2 * Y < 2 ^ (i - 2 * k) := by
            have : 2 ^ 2 ≤ 2 ^ (i - 2 * k) := Nat.pow_le_pow_right (by omega) hge2
            omega
          exact Nat.testBit_lt_two_pow hlt4

private theorem testBit_unpackMSB_eq (k w i : Nat) (hw : w < 2 ^ (2 * (k + 1))) :
    (unpackMSB k w).testBit i =
      if i < k then w.testBit i
      else if i = k then w.testBit (2 * k)
      else if i < 2 * k + 1 then w.testBit (i - 1)
      else if i = 2 * k + 1 then w.testBit (2 * k + 1)
      else false := by
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpow4 : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
    have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this, Nat.pow_add]
  have hpowk : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  let z_lo := w % 2 ^ (2 * k)
  let m := w / 2 ^ (2 * k)
  have hz_lo : z_lo < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hm : m < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
  let x_lo := z_lo % 2 ^ k
  let y_lo := z_lo / 2 ^ k
  let X := m % 2
  let Y := m / 2
  have hx_lo : x_lo < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy_lo : y_lo < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← hpow2k]; exact hz_lo)
  have hX : X < 2 := Nat.mod_lt _ (by decide)
  have hY : Y < 2 := by omega
  have hw_eq : w = z_lo + 2 ^ (2 * k) * m := by dsimp only [z_lo, m]; have := Nat.div_add_mod w (2 ^ (2 * k)); omega
  have hzlo_eq : z_lo = x_lo + 2 ^ k * y_lo := by dsimp only [x_lo, y_lo]; have := Nat.div_add_mod z_lo (2 ^ k); omega
  have hm_eq : m = X + 2 * Y := by dsimp only [X, Y]; omega
  have hx_lt : x_lo + 2 ^ k * X < 2 ^ (k + 1) := by
    rw [hpowk]; rcases (by omega : X = 0 ∨ X = 1) with h | h <;> rw [h] <;> omega
  have hy_lt : y_lo + 2 ^ k * Y < 2 ^ (k + 1) := by
    rw [hpowk]; rcases (by omega : Y = 0 ∨ Y = 1) with h | h <;> rw [h] <;> omega
  change ((x_lo + 2 ^ k * X) + 2 ^ (k + 1) * (y_lo + 2 ^ k * Y)).testBit i = _
  rw [testBit_add_mul_two_pow hx_lt]
  by_cases hi1 : i < k
  · have hik1 : i < k + 1 := by omega
    have hi2k : i < 2 * k := by omega
    simp only [hi1, hik1, ↓reduceIte]
    rw [testBit_add_mul_two_pow hx_lo, hw_eq, testBit_add_mul_two_pow hz_lo, hzlo_eq, testBit_add_mul_two_pow hx_lo]
    simp [hi1, hi2k]
  · by_cases hi2 : i = k
    · subst hi2
      have hk1 : i < i + 1 := by omega
      simp only [hi1, hk1, ↓reduceIte]
      rw [testBit_add_mul_two_pow hx_lo]
      simp only [hi1, Nat.sub_self, ↓reduceIte]
      rw [hw_eq, testBit_add_mul_two_pow hz_lo]
      simp only [Nat.lt_irrefl, Nat.sub_self, ↓reduceIte, hm_eq]
      have h1 : 2 ^ 1 = 2 := rfl
      have h2 : X < 2 ^ 1 := by omega
      rw [← h1, testBit_add_mul_two_pow h2]; simp
    · have hgek1 : ¬ (i < k + 1) := by omega
      simp only [hi1, hi2, hgek1, ↓reduceIte]
      by_cases hi3 : i < 2 * k + 1
      · simp only [hi3, ↓reduceIte]
        rw [testBit_add_mul_two_pow hy_lo]
        have hlt : i - (k + 1) < k := by omega
        simp only [hlt, ↓reduceIte]
        rw [hw_eq, testBit_add_mul_two_pow hz_lo]
        have hlt2 : i - 1 < 2 * k := by omega
        simp only [hlt2, ↓reduceIte, hzlo_eq, testBit_add_mul_two_pow hx_lo]
        have hge3 : ¬ (i - 1 < k) := by omega
        simp only [hge3, ↓reduceIte]
        congr 1; omega
      · by_cases hi4 : i = 2 * k + 1
        · subst hi4
          simp only [hi3, ↓reduceIte]
          have hsub : 2 * k + 1 - (k + 1) = k := by omega
          rw [hsub, testBit_add_mul_two_pow hy_lo]
          simp only [Nat.lt_irrefl, Nat.sub_self, ↓reduceIte]
          rw [hw_eq, testBit_add_mul_two_pow hz_lo]
          have hge2k : ¬ (2 * k + 1 < 2 * k) := by omega
          simp only [hge2k, ↓reduceIte]
          have hsub1 : 2 * k + 1 - 2 * k = 1 := by omega
          rw [hsub1, hm_eq]
          have h1 : 2 ^ 1 = 2 := rfl
          have h2 : X < 2 ^ 1 := by omega
          rw [← h1, testBit_add_mul_two_pow h2]; simp
        · simp only [hi3, hi4, ↓reduceIte]
          have hgek : k + 1 ≤ i - (k + 1) := by omega
          have hlt2 : y_lo + 2 ^ k * Y < 2 ^ (i - (k + 1)) :=
            Nat.lt_of_lt_of_le hy_lt (Nat.pow_le_pow_right (by omega) hgek)
          exact Nat.testBit_lt_two_pow hlt2

theorem packMSB_props (k : Nat) :
    (∀ z, z < 2 ^ (2 * (k + 1)) → packMSB k z < 2 ^ (2 * (k + 1))) ∧
    (∀ w, w < 2 ^ (2 * (k + 1)) → unpackMSB k w < 2 ^ (2 * (k + 1))) ∧
    (∀ z, z < 2 ^ (2 * (k + 1)) → unpackMSB k (packMSB k z) = z) ∧
    (∀ w, w < 2 ^ (2 * (k + 1)) → packMSB k (unpackMSB k w) = w) ∧
    (∀ w1 w2, w1 < 2 ^ (2 * (k + 1)) → w2 < 2 ^ (2 * (k + 1)) →
      unpackMSB k (w1 ^^^ w2) = unpackMSB k w1 ^^^ unpackMSB k w2) := by
  have hltP : ∀ z, z < 2 ^ (2 * (k + 1)) → packMSB k z < 2 ^ (2 * (k + 1)) := by
    intro z hz
    have hpow2 : 2 ^ (2 * (k + 1)) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hpowk : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have hpow4 : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add]
    unfold packMSB; dsimp only
    let x := z % 2 ^ (k + 1)
    let y := z / 2 ^ (k + 1)
    have hx : x < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hy : y < 2 ^ (k + 1) := Nat.div_lt_of_lt_mul (by rw [← hpow2]; exact hz)
    have hx_lo : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hy_lo : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hX : x / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [← hpowk]; exact hx)
    have hY : y / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [← hpowk]; exact hy)
    have hlo : x % 2 ^ k + 2 ^ k * (y % 2 ^ k) < 2 ^ (2 * k) := by
      rw [hpow2k]
      have : y % 2 ^ k + 1 ≤ 2 ^ k := hy_lo
      have hm := Nat.mul_le_mul_left (2 ^ k) this
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    have hmul : 2 ^ (2 * k) * (x / 2 ^ k + 2 * (y / 2 ^ k)) ≤ 2 ^ (2 * k) * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    change x % 2 ^ k + 2 ^ k * (y % 2 ^ k) + 2 ^ (2 * k) * (x / 2 ^ k + 2 * (y / 2 ^ k)) < _
    rw [hpow4]; omega
  have hltU : ∀ w, w < 2 ^ (2 * (k + 1)) → unpackMSB k w < 2 ^ (2 * (k + 1)) := by
    intro w hw
    have hpow2 : 2 ^ (2 * (k + 1)) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hpowk : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have hpow4 : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add]
    unfold unpackMSB; dsimp only
    let z_lo := w % 2 ^ (2 * k)
    let m := w / 2 ^ (2 * k)
    have hz_lo : z_lo < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : m < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hx_lo : z_lo % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hy_lo : z_lo / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← hpow2k]; exact hz_lo)
    have hX : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hY : m / 2 < 2 := by omega
    have hx_lt : z_lo % 2 ^ k + 2 ^ k * (m % 2) < 2 ^ (k + 1) := by
      rw [hpowk]; rcases lt2_ac hX with h | h <;> rw [h] <;> omega
    have hy_lt : z_lo / 2 ^ k + 2 ^ k * (m / 2) < 2 ^ (k + 1) := by
      rw [hpowk]; rcases lt2_ac hY with h | h <;> rw [h] <;> omega
    change (z_lo % 2 ^ k + 2 ^ k * (m % 2)) + 2 ^ (k + 1) * (z_lo / 2 ^ k + 2 ^ k * (m / 2)) < _
    rw [hpow2]
    have : z_lo / 2 ^ k + 2 ^ k * (m / 2) + 1 ≤ 2 ^ (k + 1) := hy_lt
    have hm' := Nat.mul_le_mul_left (2 ^ (k + 1)) this
    rw [Nat.mul_add, Nat.mul_one] at hm'; omega
  refine ⟨hltP, hltU, ?_, ?_, ?_⟩
  · intro z hz
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_unpackMSB_eq k (packMSB k z) i (hltP z hz)]
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte]; rw [testBit_packMSB_eq k z i hz]; simp [h1]
    · by_cases h2 : i = k
      · subst h2; simp only [h1, ↓reduceIte]; rw [testBit_packMSB_eq i z (2 * i) hz]
        have hlt1 : ¬ (2 * i < i) := by omega
        have hlt2 : ¬ (2 * i < 2 * i) := by omega
        simp [hlt1, hlt2]
      · by_cases h3 : i < 2 * k + 1
        · simp only [h1, h2, h3, ↓reduceIte]; rw [testBit_packMSB_eq k z (i - 1) hz]
          have hge : ¬ (i - 1 < k) := by omega
          have hlt : i - 1 < 2 * k := by omega
          simp only [hge, hlt, ↓reduceIte]; congr 1; omega
        · by_cases h4 : i = 2 * k + 1
          · subst h4; simp only [h1, h2, h3, ↓reduceIte]; rw [testBit_packMSB_eq k z (2 * k + 1) hz]
            have ha : ¬ (2 * k + 1 < k) := by omega
            have hb : ¬ (2 * k + 1 < 2 * k) := by omega
            simp [ha, hb]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  · intro w hw
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_packMSB_eq k (unpackMSB k w) i (hltU w hw)]
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte]; rw [testBit_unpackMSB_eq k w i hw]; simp [h1]
    · by_cases h2 : i < 2 * k
      · simp only [h1, h2, ↓reduceIte]; rw [testBit_unpackMSB_eq k w (i + 1) hw]
        have ha : ¬ (i + 1 < k) := by omega
        have hb : ¬ (i + 1 = k) := by omega
        have hc : i + 1 < 2 * k + 1 := by omega
        simp only [ha, hb, hc, ↓reduceIte, Nat.add_sub_cancel]
      · by_cases h3 : i = 2 * k
        · subst h3; simp only [h1, h2, ↓reduceIte]; rw [testBit_unpackMSB_eq k w k hw]
          simp [show ¬ (k < k) by omega]
        · by_cases h4 : i = 2 * k + 1
          · subst h4; simp only [h1, h2, h3, ↓reduceIte]; rw [testBit_unpackMSB_eq k w (2 * k + 1) hw]
            have ha : ¬ (2 * k + 1 < k) := by omega
            have hb : ¬ (2 * k + 1 = k) := by omega
            have hc : ¬ (2 * k + 1 < 2 * k + 1) := by omega
            simp [ha, hb, hc]
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  · intro w1 w2 hw1 hw2
    have hw12 : w1 ^^^ w2 < 2 ^ (2 * (k + 1)) := Nat.xor_lt_two_pow hw1 hw2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_unpackMSB_eq k (w1 ^^^ w2) i hw12,
        testBit_unpackMSB_eq k w1 i hw1, testBit_unpackMSB_eq k w2 i hw2]
    by_cases h1 : i < k
    · simp [h1, Nat.testBit_xor]
    · by_cases h2 : i = k
      · simp [h2, Nat.testBit_xor]
      · by_cases h3 : i < 2 * k + 1
        · simp [h1, h2, h3, Nat.testBit_xor]
        · by_cases h4 : i = 2 * k + 1
          · subst h4
            have ha : ¬ (2 * k + 1 < k) := by omega
            have hb : ¬ (2 * k + 1 = k) := by omega
            simp [ha, hb, Nat.testBit_xor]
          · simp [h1, h2, h3, h4]

-- ============================================================================
-- SECTION 2: MSB SPLITTING IDENTITY FOR `addCarryFn (k + 1)`
-- ============================================================================

/-- Sign evaluation of `addCarryFn (k + 1)` given MSB quadrant `m = X + 2 * Y < 4`
    and low-bit sign `s_lo = signBit (addCarryFn k z_lo)`. -/
@[inline] def msbSign (m : Nat) (s_lo : Int) : Int :=
  if m = 0 then 1 else if m = 3 then -1 else s_lo

private theorem addCarryFn_unpackMSB_sign (k z_lo m : Nat) (hz : z_lo < 2 ^ (2 * k)) (hm : m < 4) :
    signBit (addCarryFn (k + 1) (unpackMSB k (z_lo + 2 ^ (2 * k) * m))) =
      msbSign m (signBit (addCarryFn k z_lo)) := by
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpowk : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
  have hw_mod : (z_lo + 2 ^ (2 * k) * m) % 2 ^ (2 * k) = z_lo := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  have hw_div : (z_lo + 2 ^ (2 * k) * m) / 2 ^ (2 * k) = m := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, Nat.add_zero]
  let x_lo := z_lo % 2 ^ k
  let y_lo := z_lo / 2 ^ k
  have hx_lo : x_lo < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy_lo : y_lo < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← hpow2k]; exact hz)
  let X := m % 2
  let Y := m / 2
  have hx_lt : x_lo + 2 ^ k * X < 2 ^ (k + 1) := by
    rw [hpowk]; rcases (by omega : X = 0 ∨ X = 1) with h | h <;> rw [h] <;> omega
  have hu : unpackMSB k (z_lo + 2 ^ (2 * k) * m) =
      (x_lo + 2 ^ k * X) + 2 ^ (k + 1) * (y_lo + 2 ^ k * Y) := by
    unfold unpackMSB; dsimp only [x_lo, y_lo, X, Y]; rw [hw_mod, hw_div]
  rw [hu]
  unfold addCarryFn
  have hmod1 : ((x_lo + 2 ^ k * X) + 2 ^ (k + 1) * (y_lo + 2 ^ k * Y)) % 2 ^ (k + 1) = x_lo + 2 ^ k * X := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt]
  have hdiv1 : ((x_lo + 2 ^ k * X) + 2 ^ (k + 1) * (y_lo + 2 ^ k * Y)) / 2 ^ (k + 1) = y_lo + 2 ^ k * Y := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hx_lt, Nat.add_zero]
  rw [hmod1, hdiv1]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · simp only [X, Y, msbSign, ↓reduceIte, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero]
    have hlt : ¬ (x_lo + y_lo ≥ 2 ^ (k + 1)) := by rw [hpowk]; omega
    simp [hlt, signBit]
  · simp only [X, Y, msbSign, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 3 by decide]
    have hiff : (x_lo + 2 ^ k * (1 % 2) + (y_lo + 2 ^ k * (1 / 2)) ≥ 2 ^ (k + 1)) ↔ (x_lo + y_lo ≥ 2 ^ k) := by
      rw [hpowk]; omega
    split <;> split
    · rfl
    · next h1 h2 => exact absurd (hiff.mp h1) h2
    · next h1 h2 => exact absurd (hiff.mpr h2) h1
    · rfl
  · simp only [X, Y, msbSign, ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 3 by decide]
    have hiff : (x_lo + 2 ^ k * (2 % 2) + (y_lo + 2 ^ k * (2 / 2)) ≥ 2 ^ (k + 1)) ↔ (x_lo + y_lo ≥ 2 ^ k) := by
      rw [hpowk]; omega
    split <;> split
    · rfl
    · next h1 h2 => exact absurd (hiff.mp h1) h2
    · next h1 h2 => exact absurd (hiff.mpr h2) h1
    · rfl
  · simp only [X, Y, msbSign, ↓reduceIte, show (3 : Nat) ≠ 0 by decide]
    have hge : x_lo + 2 ^ k * (3 % 2) + (y_lo + 2 ^ k * (3 / 2)) ≥ 2 ^ (k + 1) := by
      have h3m : (3 : Nat) % 2 = 1 := rfl
      have h3d : (3 : Nat) / 2 = 1 := rfl
      rw [h3m, h3d, hpowk]; simp only [Nat.mul_one, Nat.mul_two]
      exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    split
    · rfl
    · next h => exact absurd hge h

private theorem xor_split_msb (r a b ma mb : Nat) (ha : a < 2 ^ r) (hb : b < 2 ^ r) :
    (a + 2 ^ r * ma) ^^^ (b + 2 ^ r * mb) = (a ^^^ b) + 2 ^ r * (ma ^^^ mb) := by
  have hab : a ^^^ b < 2 ^ r := Nat.xor_lt_two_pow ha hb
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hb, testBit_add_mul_two_pow hab]
  split <;> simp [Nat.testBit_xor]

-- ============================================================================
-- SECTION 3: EXACT GOWERS `U^2` RECURRENCE & CLOSED FORM (`1/7 + (6/7)*8^{-k}`)
-- ============================================================================

private theorem gowers2Int_bij (m : Nat) (L Linv : Nat → Nat)
    (hL_lt : ∀ x, x < 2 ^ m → L x < 2 ^ m)
    (hLinv_lt : ∀ y, y < 2 ^ m → Linv y < 2 ^ m)
    (hLinvL : ∀ x, x < 2 ^ m → Linv (L x) = x)
    (hLLinv : ∀ y, y < 2 ^ m → L (Linv y) = y)
    (hL_xor : ∀ x y, x < 2 ^ m → y < 2 ^ m → L (x ^^^ y) = L x ^^^ L y)
    (F : Nat → Int) :
    gowers2Int m (fun x => F (L x)) = gowers2Int m F := by
  unfold gowers2Int
  have hbody : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
        F (L x) * F (L (x ^^^ h1)) * F (L (x ^^^ h2)) * F (L (x ^^^ h1 ^^^ h2))))) =
      sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
        F (L x) * F (L x ^^^ L h1) * F (L x ^^^ L h2) * F (L x ^^^ L h1 ^^^ L h2)))) := by
    apply sumInt_congr; intro x hx; apply sumInt_congr; intro h1 hh1; apply sumInt_congr; intro h2 hh2
    rw [hL_xor x h1 hx hh1, hL_xor x h2 hx hh2, hL_xor (x ^^^ h1) h2 (Nat.xor_lt_two_pow hx hh1) hh2,
        hL_xor x h1 hx hh1]
  rw [hbody]
  have houter := sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
    (fun y => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
      F y * F (y ^^^ L h1) * F (y ^^^ L h2) * F (y ^^^ L h1 ^^^ L h2))))
  rw [houter]
  apply sumInt_congr; intro y _
  have hb1 := sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
    (fun u1 => sumInt (2 ^ m) (fun h2 => F y * F (y ^^^ u1) * F (y ^^^ L h2) * F (y ^^^ u1 ^^^ L h2)))
  rw [hb1]
  apply sumInt_congr; intro h1 _
  exact sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
    (fun u2 => F y * F (y ^^^ h1) * F (y ^^^ u2) * F (y ^^^ h1 ^^^ u2))

private theorem sumInt_split4_mul (R : Nat) (f : Nat → Int) :
    sumInt (R * 4) f = sumInt 4 (fun m => sumInt R (fun z => f (z + R * m))) := by
  have h4 : R * 4 = ((R + R) + R) + R := by omega
  rw [h4, sumInt_split_add, sumInt_split_add, sumInt_split_add]
  simp only [sumInt, Int.zero_add]
  have h0 : sumInt R (fun z => f z) = sumInt R (fun z => f (z + R * 0)) :=
    sumInt_congr (fun z _ => by simp)
  have h1 : sumInt R (fun z => f (R + z)) = sumInt R (fun z => f (z + R * 1)) :=
    sumInt_congr (fun z _ => by congr 1; omega)
  have h2 : sumInt R (fun z => f (R + R + z)) = sumInt R (fun z => f (z + R * 2)) :=
    sumInt_congr (fun z _ => by congr 1; omega)
  have h3 : sumInt R (fun z => f (R + R + R + z)) = sumInt R (fun z => f (z + R * 3)) :=
    sumInt_congr (fun z _ => by congr 1; omega)
  rw [h0, h1, h2, h3]

private def msbPar (m : Nat) : Nat := (m % 2 + m / 2) % 2

private def msbSignConst (m : Nat) : Int := if m = 3 then -1 else 1

private def u2_coeff_const : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
    if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 0 then
      msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2)
    else 0)))

private def u2_coeff_u1 : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
    if msbPar m1 ≠ 0 ∨ msbPar m2 ≠ 0 then
      msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2)
    else 0)))

private def u2_coeff_u2 : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
    if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 1 then 1 else 0)))

private theorem u2_coeff_const_eq : u2_coeff_const = 8 := rfl
private theorem u2_coeff_u1_eq : u2_coeff_u1 = 0 := rfl
private theorem u2_coeff_u2_eq : u2_coeff_u2 = 8 := rfl

private theorem natCast_two_pow_ac (m : Nat) : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl

private theorem sum_pair_F (r : Nat) (F : Nat → Int) :
    sumInt (2 ^ r) (fun z => sumInt (2 ^ r) (fun _h1 => sumInt (2 ^ r) (fun h2 =>
      F z * F (z ^^^ h2)))) =
    (2 : Int) ^ r * (sumInt (2 ^ r) F * sumInt (2 ^ r) F) := by
  have h1 : ∀ z, z < 2 ^ r →
      sumInt (2 ^ r) (fun _h1 => sumInt (2 ^ r) (fun h2 => F z * F (z ^^^ h2))) =
      (2 : Int) ^ r * (F z * sumInt (2 ^ r) F) := by
    intro z hz
    rw [sumInt_const, natCast_two_pow_ac, sumInt_mul_left]
    congr 2
    have hrx := sumInt_xor_reindex r z hz F
    rw [← hrx]
    apply sumInt_congr; intro h2 _; rw [Nat.xor_comm]
  rw [sumInt_congr h1, sumInt_mul_left]
  congr 1
  have hmul : ∀ n (g : Nat → Int) (c : Int), sumInt n (fun z => g z * c) = sumInt n g * c := by
    intro n g c
    induction n with
    | zero => simp [sumInt]
    | succ s ih =>
      change sumInt s (fun z => g z * c) + g s * c = (sumInt s g + g s) * c
      rw [ih]; grind
  exact hmul (2 ^ r) F (sumInt (2 ^ r) F)

/-- **EXACT `U^2` MSB-SPLITTING RECURRENCE FOR ADDITION CARRY (`ALL k ≥ 0`)**:
    `gowers2Sum (2*(k+1)) (addCarryFn (k+1)) = 8 * 2^(6*k) + 8 * gowers2Sum (2*k) (addCarryFn k)`. -/
theorem addition_carry_U2_step (k : Nat) :
    gowers2Sum (2 * (k + 1)) (addCarryFn (k + 1)) =
    8 * (2 : Int) ^ (6 * k) + 8 * gowers2Sum (2 * k) (addCarryFn k) := by
  let r := 2 * k
  let R := 2 ^ r
  have hR4 : 2 ^ (2 * (k + 1)) = R * 4 := by
    dsimp only [R, r]; have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this, Nat.pow_add]
  have hp := packMSB_props k
  unfold gowers2Sum
  rw [← gowers2Int_bij (2 * (k + 1)) (unpackMSB k) (packMSB k) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hp.2.2.2.2]
  unfold gowers2Int
  rw [hR4, sumInt_split4_mul R]
  have hs1 : sumInt 4 (fun m0 => sumInt R (fun z0 =>
        sumInt (R * 4) (fun h1 => sumInt (R * 4) (fun h2 =>
          signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h1))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h2))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h1 ^^^ h2))))))) =
      sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
        sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 =>
          msbSign m0 (signBit (addCarryFn k z0)) *
          msbSign (m0 ^^^ m1) (signBit (addCarryFn k (z0 ^^^ h1))) *
          msbSign (m0 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h2))) *
          msbSign (m0 ^^^ m1 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h1 ^^^ h2))))))))) := by
    apply sumInt_congr; intro m0 hm0
    have ha : ∀ z0, z0 < R →
        sumInt (R * 4) (fun h1 => sumInt (R * 4) (fun h2 =>
          signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h1))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h2))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h1 ^^^ h2))))) =
        sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
          sumInt R (fun h1 => sumInt R (fun h2 =>
            msbSign m0 (signBit (addCarryFn k z0)) *
            msbSign (m0 ^^^ m1) (signBit (addCarryFn k (z0 ^^^ h1))) *
            msbSign (m0 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h2))) *
            msbSign (m0 ^^^ m1 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h1 ^^^ h2))))))) := by
      intro z0 hz0
      rw [sumInt_split4_mul R]
      apply sumInt_congr; intro m1 hm1
      have hb : ∀ h1, h1 < R →
          sumInt (R * 4) (fun h2 =>
            signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1)))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ h2))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ h2)))) =
          sumInt 4 (fun m2 => sumInt R (fun h2 =>
            msbSign m0 (signBit (addCarryFn k z0)) *
            msbSign (m0 ^^^ m1) (signBit (addCarryFn k (z0 ^^^ h1))) *
            msbSign (m0 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h2))) *
            msbSign (m0 ^^^ m1 ^^^ m2) (signBit (addCarryFn k (z0 ^^^ h1 ^^^ h2))))) := by
        intro h1 hh1
        rw [sumInt_split4_mul R]
        apply sumInt_congr; intro m2 hm2
        apply sumInt_congr; intro h2 hh2
        have h01 : z0 ^^^ h1 < R := Nat.xor_lt_two_pow hz0 hh1
        have h02 : z0 ^^^ h2 < R := Nat.xor_lt_two_pow hz0 hh2
        have h012 : z0 ^^^ h1 ^^^ h2 < R := Nat.xor_lt_two_pow h01 hh2
        have hm01 : m0 ^^^ m1 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm1
        have hm02 : m0 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm2
        have hm012 : m0 ^^^ m1 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm2
        rw [xor_split_msb r z0 h1 m0 m1 hz0 hh1, xor_split_msb r z0 h2 m0 m2 hz0 hh2,
            xor_split_msb r (z0 ^^^ h1) h2 (m0 ^^^ m1) m2 h01 hh2]
        rw [addCarryFn_unpackMSB_sign k z0 m0 hz0 hm0,
            addCarryFn_unpackMSB_sign k (z0 ^^^ h1) (m0 ^^^ m1) h01 hm01,
            addCarryFn_unpackMSB_sign k (z0 ^^^ h2) (m0 ^^^ m2) h02 hm02,
            addCarryFn_unpackMSB_sign k (z0 ^^^ h1 ^^^ h2) (m0 ^^^ m1 ^^^ m2) h012 hm012]
      rw [sumInt_congr hb, sumInt_swap]
    rw [sumInt_congr ha, sumInt_swap]
    apply sumInt_congr; intro m1 _
    rw [sumInt_swap]
  rw [hs1]
  -- Evaluate each of the 64 MSB triples `(m0, m1, m2)` into `const`, `U1`, or `U2`!
  let F (z : Nat) : Int := signBit (addCarryFn k z)
  let U1_val : Int := (2 : Int) ^ r * (sumInt R F * sumInt R F)
  let U2_val : Int := gowers2Int r F
  have htriple : ∀ m0, m0 < 4 → ∀ m1, m1 < 4 → ∀ m2, m2 < 4 →
      sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 =>
        msbSign m0 (F z0) * msbSign (m0 ^^^ m1) (F (z0 ^^^ h1)) *
        msbSign (m0 ^^^ m2) (F (z0 ^^^ h2)) * msbSign (m0 ^^^ m1 ^^^ m2) (F (z0 ^^^ h1 ^^^ h2))))) =
      (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 0 then
        msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * (2 : Int) ^ (6 * k)
       else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 1 then U2_val
       else msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * U1_val) := by
    intro m0 hm0 m1 hm1 m2 hm2
    have hR3 : (R : Int) * ((R : Int) * (R : Int)) = (2 : Int) ^ (6 * k) := by
      dsimp only [R, r]; rw [natCast_two_pow_ac]
      have : 6 * k = 2 * k + (2 * k + 2 * k) := by omega
      rw [this, Int.pow_add, Int.pow_add]
    -- Helper: any 2-factor sum `∑_{z0,h1,h2} F(z0 ^^^ a) * F(z0 ^^^ b)` where one of `h1, h2` splits `a, b` equals `U1_val`!
    have hpair1 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h1)))) = U1_val := by
      have hs : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h1)))) =
          sumInt R (fun z0 => sumInt R (fun h2 => sumInt R (fun h1 => F z0 * F (z0 ^^^ h1)))) := by
        apply sumInt_congr; intro z0 _; exact sumInt_swap R R _
      rw [hs]; exact sum_pair_F r F
    have hpair2 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h2)))) = U1_val :=
      sum_pair_F r F
    have hpair12 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h1 ^^^ h2)))) = U1_val := by
      have : ∀ z0, z0 < R → ∀ h1, h1 < R →
          sumInt R (fun h2 => F z0 * F (z0 ^^^ h1 ^^^ h2)) = sumInt R (fun h2 => F z0 * F (z0 ^^^ h2)) := by
        intro z0 _ h1 hh1
        have hrx := sumInt_xor_reindex r h1 hh1 (fun u => F z0 * F (z0 ^^^ u))
        rw [← hrx]; apply sumInt_congr; intro h2 _
        rw [Nat.xor_comm h2 h1, ← Nat.xor_assoc]
      rw [sumInt_congr (fun z0 hz0 => sumInt_congr (fun h1 hh1 => this z0 hz0 h1 hh1))]
      exact hpair2
    have hpair_h1_h2 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h2)))) = U1_val := by
      have : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h2)))) =
          sumInt R (fun h1 => sumInt R (fun z0 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h2)))) :=
        sumInt_swap R R _
      rw [this]
      have hre : ∀ h1, h1 < R →
          sumInt R (fun z0 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h2))) =
          sumInt R (fun z0 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h1 ^^^ h2))) := by
        intro h1 hh1
        have hrx := sumInt_xor_reindex r h1 hh1 (fun u => sumInt R (fun h2 => F u * F (u ^^^ h1 ^^^ h2)))
        rw [← hrx]; apply sumInt_congr; intro z0 _; apply sumInt_congr; intro h2 _
        have h1' : z0 ^^^ h1 ^^^ h1 = z0 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [h1']
      rw [sumInt_congr hre, sumInt_swap]; exact hpair12
    have hpair_h1_12 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h1 ^^^ h2)))) = U1_val := by
      rw [sumInt_swap]
      have hre : ∀ h1, h1 < R →
          sumInt R (fun z0 => sumInt R (fun h2 => F (z0 ^^^ h1) * F (z0 ^^^ h1 ^^^ h2))) =
          sumInt R (fun z0 => sumInt R (fun h2 => F z0 * F (z0 ^^^ h2))) := by
        intro h1 hh1
        exact sumInt_xor_reindex r h1 hh1 (fun u => sumInt R (fun h2 => F u * F (u ^^^ h2)))
      rw [sumInt_congr hre, sumInt_swap]; exact hpair2
    have hpair_h2_12 : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F (z0 ^^^ h2) * F (z0 ^^^ h1 ^^^ h2)))) = U1_val := by
      have hsw : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => F (z0 ^^^ h2) * F (z0 ^^^ h1 ^^^ h2)))) =
          sumInt R (fun z0 => sumInt R (fun h2 => sumInt R (fun h1 => F (z0 ^^^ h2) * F (z0 ^^^ h2 ^^^ h1)))) := by
        apply sumInt_congr; intro z0 _
        rw [sumInt_swap]; apply sumInt_congr; intro h2 _; apply sumInt_congr; intro h1 _
        rw [Nat.xor_assoc z0 h1 h2, Nat.xor_comm h1 h2, ← Nat.xor_assoc]
      rw [hsw, sumInt_swap]
      have hre : ∀ h2, h2 < R →
          sumInt R (fun z0 => sumInt R (fun h1 => F (z0 ^^^ h2) * F (z0 ^^^ h2 ^^^ h1))) =
          sumInt R (fun z0 => sumInt R (fun h1 => F z0 * F (z0 ^^^ h1))) := by
        intro h2 hh2
        exact sumInt_xor_reindex r h2 hh2 (fun u => sumInt R (fun h1 => F u * F (u ^^^ h1)))
      rw [sumInt_congr hre, sumInt_swap]; exact hpair2
    -- Clean 3-case dispatch (zero 64-case blowup!):
    have hfac : ∀ m, m < 4 → ∀ s : Int, msbSign m s = msbSignConst m * (if msbPar m = 1 then s else 1) := by
      intro m hm s
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
        simp [msbSign, msbSignConst, msbPar]
    have hpar_xor : ∀ a b, a < 4 → b < 4 → msbPar (a ^^^ b) = (msbPar a + msbPar b) % 2 := by
      intro a b ha hb
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> decide
    have hm01 : m0 ^^^ m1 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm1
    have hm02 : m0 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm2
    have hm012 : m0 ^^^ m1 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm2
    have hp_lt : ∀ m, msbPar m = 0 ∨ msbPar m = 1 := fun m => by unfold msbPar; omega
    have hpt : ∀ z0 h1 h2,
        msbSign m0 (F z0) * msbSign (m0 ^^^ m1) (F (z0 ^^^ h1)) *
        msbSign (m0 ^^^ m2) (F (z0 ^^^ h2)) * msbSign (m0 ^^^ m1 ^^^ m2) (F (z0 ^^^ h1 ^^^ h2)) =
        (msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2)) *
        ((if msbPar m0 = 1 then F z0 else 1) *
         (if (msbPar m0 + msbPar m1) % 2 = 1 then F (z0 ^^^ h1) else 1) *
         (if (msbPar m0 + msbPar m2) % 2 = 1 then F (z0 ^^^ h2) else 1) *
         (if (msbPar m0 + msbPar m1 + msbPar m2) % 2 = 1 then F (z0 ^^^ h1 ^^^ h2) else 1)) := by
      intro z0 h1 h2
      rw [hfac m0 hm0, hfac (m0 ^^^ m1) hm01, hfac (m0 ^^^ m2) hm02, hfac (m0 ^^^ m1 ^^^ m2) hm012,
          hpar_xor m0 m1 hm0 hm1, hpar_xor m0 m2 hm0 hm2, hpar_xor (m0 ^^^ m1) m2 hm01 hm2,
          hpar_xor m0 m1 hm0 hm1]
      have hmod : ((msbPar m0 + msbPar m1) % 2 + msbPar m2) % 2 = (msbPar m0 + msbPar m1 + msbPar m2) % 2 := by omega
      rw [hmod]; grind
    have hpull : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 =>
          msbSign m0 (F z0) * msbSign (m0 ^^^ m1) (F (z0 ^^^ h1)) *
          msbSign (m0 ^^^ m2) (F (z0 ^^^ h2)) * msbSign (m0 ^^^ m1 ^^^ m2) (F (z0 ^^^ h1 ^^^ h2))))) =
        (msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2)) *
        sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 =>
          (if msbPar m0 = 1 then F z0 else 1) *
          (if (msbPar m0 + msbPar m1) % 2 = 1 then F (z0 ^^^ h1) else 1) *
          (if (msbPar m0 + msbPar m2) % 2 = 1 then F (z0 ^^^ h2) else 1) *
          (if (msbPar m0 + msbPar m1 + msbPar m2) % 2 = 1 then F (z0 ^^^ h1 ^^^ h2) else 1)))) := by
      rw [← sumInt_mul_left]; apply sumInt_congr; intro z0 _
      rw [← sumInt_mul_left]; apply sumInt_congr; intro h1 _
      rw [← sumInt_mul_left]; apply sumInt_congr; intro h2 _
      exact hpt z0 h1 h2
    rw [hpull]
    rcases hp_lt m0 with h0 | h0 <;> rcases hp_lt m1 with h1 | h1 <;> rcases hp_lt m2 with h2 | h2
    · -- (0, 0, 0): all 4 constant
      simp only [h0, h1, h2, ↓reduceIte, and_self, show (0 : Nat) = 1 ↔ False by decide,
                 show (0 + 0) % 2 = 0 by decide, Int.mul_one, sumInt_const]
      grind
    · -- (0, 0, 1): active are h2 and h1^h2
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (0 : Nat) = 1 ↔ False by decide, show (0 + 0) % 2 = 0 by decide,
                 show (0 + 1) % 2 = 1 by decide, Int.one_mul, Int.mul_one]
      rw [hpair_h2_12]
    · -- (0, 1, 0): active are h1 and h1^h2
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (0 : Nat) = 1 ↔ False by decide, show (0 + 1) % 2 = 1 by decide,
                 show (0 + 0) % 2 = 0 by decide, Int.one_mul, Int.mul_one]
      rw [hpair_h1_12]
    · -- (0, 1, 1): active are h1 and h2
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (0 : Nat) = 1 ↔ False by decide, show (0 + 1) % 2 = 1 by decide,
                 show (0 + 1 + 1) % 2 = 0 by decide, Int.one_mul, Int.mul_one]
      rw [hpair_h1_h2]
    · -- (1, 0, 0): all 4 active (each corner has msbPar = 1, so msbSignConst = 1!)
      have hs1 : msbSignConst m0 = 1 := by rcases (by unfold msbPar at h0; omega : m0 = 1 ∨ m0 = 2) with rfl | rfl <;> rfl
      have hs2 : msbSignConst (m0 ^^^ m1) = 1 := by
        have h' : msbPar (m0 ^^^ m1) = 1 := by rw [hpar_xor m0 m1 hm0 hm1, h0, h1]
        rcases (by unfold msbPar at h'; omega : m0 ^^^ m1 = 1 ∨ m0 ^^^ m1 = 2) with h | h <;> rw [h] <;> rfl
      have hs3 : msbSignConst (m0 ^^^ m2) = 1 := by
        have h' : msbPar (m0 ^^^ m2) = 1 := by rw [hpar_xor m0 m2 hm0 hm2, h0, h2]
        rcases (by unfold msbPar at h'; omega : m0 ^^^ m2 = 1 ∨ m0 ^^^ m2 = 2) with h | h <;> rw [h] <;> rfl
      have hs4 : msbSignConst (m0 ^^^ m1 ^^^ m2) = 1 := by
        have h' : msbPar (m0 ^^^ m1 ^^^ m2) = 1 := by
          rw [hpar_xor (m0 ^^^ m1) m2 hm01 hm2, hpar_xor m0 m1 hm0 hm1, h0, h1, h2]
        rcases (by unfold msbPar at h'; omega : m0 ^^^ m1 ^^^ m2 = 1 ∨ m0 ^^^ m1 ^^^ m2 = 2) with h | h <;> rw [h] <;> rfl
      simp only [h0, h1, h2, hs1, hs2, hs3, hs4, ↓reduceIte, and_self,
                 show (1 : Nat) = 0 ↔ False by decide, and_false,
                 show (1 + 0) % 2 = 1 by decide, Int.one_mul]
      rfl
    · -- (1, 0, 1): active are z0 and h1
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (1 + 0) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
                 show (0 : Nat) = 1 ↔ False by decide, Int.mul_one]
      rw [hpair1]
    · -- (1, 1, 0): active are z0 and h2
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (1 + 1) % 2 = 0 by decide, show (1 + 0) % 2 = 1 by decide,
                 show (0 : Nat) = 1 ↔ False by decide, Int.mul_one]
      rw [hpair2]
    · -- (1, 1, 1): active are z0 and h1^h2
      simp only [h0, h1, h2, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, and_false, false_and,
                 show (1 + 1) % 2 = 0 by decide, show (1 + 1 + 1) % 2 = 1 by decide,
                 show (0 : Nat) = 1 ↔ False by decide, Int.mul_one]
      rw [hpair12]
  -- Sum the 64 closed-form terms!
  rw [sumInt_congr (fun m0 hm0 => sumInt_congr (fun m1 hm1 => sumInt_congr (fun m2 hm2 => htriple m0 hm0 m1 hm1 m2 hm2)))]
  -- Split into `u2_coeff_const * 2^(6*k) + u2_coeff_u2 * U2_val + u2_coeff_u1 * U1_val`!
  have hsplit_sum :
      sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 =>
        if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 0 then
          msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * (2 : Int) ^ (6 * k)
        else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 1 then U2_val
        else msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * U1_val))) =
      u2_coeff_const * (2 : Int) ^ (6 * k) + u2_coeff_u2 * U2_val + u2_coeff_u1 * U1_val := by
    have hcomb : ∀ m0, m0 < 4 → ∀ m1, m1 < 4 → ∀ m2, m2 < 4 →
        (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 0 then
          msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * (2 : Int) ^ (6 * k)
         else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 1 then U2_val
         else msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) * U1_val) =
        (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 0 then
          msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) else 0) * (2 : Int) ^ (6 * k) +
        (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m0 = 1 then (1 : Int) else 0) * U2_val +
        (if msbPar m1 ≠ 0 ∨ msbPar m2 ≠ 0 then
          msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) else 0) * U1_val := by
      intro m0 _ m1 _ m2 _
      have hp0 : msbPar m0 = 0 ∨ msbPar m0 = 1 := by unfold msbPar; omega
      have hp1 : msbPar m1 = 0 ∨ msbPar m1 = 1 := by unfold msbPar; omega
      have hp2 : msbPar m2 = 0 ∨ msbPar m2 = 1 := by unfold msbPar; omega
      rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> simp [h0, h1, h2]
    have hmul_r : ∀ n (g : Nat → Int) (c : Int), sumInt n (fun i => g i * c) = sumInt n g * c := by
      intro n g c
      induction n with
      | zero => simp [sumInt]
      | succ s ih =>
        change sumInt s (fun i => g i * c) + g s * c = (sumInt s g + g s) * c
        rw [ih]; grind
    rw [sumInt_congr (fun m0 hm0 => sumInt_congr (fun m1 hm1 => sumInt_congr (fun m2 hm2 => hcomb m0 hm0 m1 hm1 m2 hm2)))]
    simp only [sumInt_add, hmul_r]
    rfl
  rw [hsplit_sum, u2_coeff_const_eq, u2_coeff_u2_eq, u2_coeff_u1_eq]
  simp only [Int.zero_mul, Int.add_zero]
  rfl

/-- **EXACT CLOSED FORM FOR ADDITION CARRY GOWERS `U^2` NORM (`ALL k ≥ 0`)**:
    `7 * gowers2Sum (2 * k) (addCarryFn k) = (2^(3*k) + 6) * 2^(3*k)`
    (equivalently `||(-1)^{c_k}||_{U^2}^4 = 1/7 + (6/7) * 8^{-k}`). -/
theorem addition_carry_U2_exact (k : Nat) :
    7 * gowers2Sum (2 * k) (addCarryFn k) = ((2 : Int) ^ (3 * k) + 6) * (2 : Int) ^ (3 * k) := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [addition_carry_U2_step n]
    have h6 : (2 : Int) ^ (6 * n) = (2 : Int) ^ (3 * n) * (2 : Int) ^ (3 * n) := by
      have : 6 * n = 3 * n + 3 * n := by omega
      rw [this, Int.pow_add]
    have h3 : (2 : Int) ^ (3 * (n + 1)) = 8 * (2 : Int) ^ (3 * n) := by
      have : 3 * (n + 1) = 3 * n + 3 := by omega
      rw [this, Int.pow_add]; grind
    rw [h3, h6]; grind

-- ============================================================================
-- SECTION 4: EXACT GOWERS `U^3` RECURRENCE & CLOSED FORM (`1/5 + 3/2^{3k-2} - 7/(5*2^{4k-3})`)
-- ============================================================================

private theorem gowers3Sum_bij (m : Nat) (L Linv : Nat → Nat)
    (hL_lt : ∀ x, x < 2 ^ m → L x < 2 ^ m)
    (hLinv_lt : ∀ y, y < 2 ^ m → Linv y < 2 ^ m)
    (hLinvL : ∀ x, x < 2 ^ m → Linv (L x) = x)
    (hLLinv : ∀ y, y < 2 ^ m → L (Linv y) = y)
    (hL_xor : ∀ x y, x < 2 ^ m → y < 2 ^ m → L (x ^^^ y) = L x ^^^ L y)
    (f : Nat → Nat) :
    gowers3Sum m (fun x => f (L x)) = gowers3Sum m f := by
  have h := pauli4Sum_affine_bij m L Linv 0 (Nat.two_pow_pos m) hL_lt hLinv_lt hLinvL hLLinv hL_xor f
  simp only [Nat.xor_zero] at h
  rw [pauli4Sum_eq_two_pow_mul_gowers3, pauli4Sum_eq_two_pow_mul_gowers3] at h
  have hpos : (2 : Int) ^ m ≠ 0 := by
    have : (0 : Int) < (2 : Int) ^ m := by rw [← natCast_two_pow_ac]; exact Int.natCast_pos.mpr (Nat.two_pow_pos m)
    omega
  exact Int.eq_of_mul_eq_mul_left hpos h

/-- Evaluate a single 3-cube's 8-corner product for MSB tuple `(m0, m1, m2, m3)` and low-bit `F`. -/
private def u3_eval_corner (m0 m1 m2 m3 : Nat) (F : Nat → Int) (z0 h1 h2 h3 : Nat) : Int :=
  msbSign m0 (F z0) *
  msbSign (m0 ^^^ m1) (F (z0 ^^^ h1)) *
  msbSign (m0 ^^^ m2) (F (z0 ^^^ h2)) *
  msbSign (m0 ^^^ m1 ^^^ m2) (F (z0 ^^^ h1 ^^^ h2)) *
  msbSign (m0 ^^^ m3) (F (z0 ^^^ h3)) *
  msbSign (m0 ^^^ m1 ^^^ m3) (F (z0 ^^^ h1 ^^^ h3)) *
  msbSign (m0 ^^^ m2 ^^^ m3) (F (z0 ^^^ h2 ^^^ h3)) *
  msbSign (m0 ^^^ m1 ^^^ m2 ^^^ m3) (F (z0 ^^^ h1 ^^^ h2 ^^^ h3))

private def u3_msb_sgn (m0 m1 m2 m3 : Nat) : Int :=
  msbSignConst m0 * msbSignConst (m0 ^^^ m1) * msbSignConst (m0 ^^^ m2) * msbSignConst (m0 ^^^ m1 ^^^ m2) *
  msbSignConst (m0 ^^^ m3) * msbSignConst (m0 ^^^ m1 ^^^ m3) * msbSignConst (m0 ^^^ m2 ^^^ m3) *
  msbSignConst (m0 ^^^ m1 ^^^ m2 ^^^ m3)

private def u3_coeff_const : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
    if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0 then u3_msb_sgn m0 m1 m2 m3 else 0))))

private def u3_coeff_u2 : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
    if msbPar m1 ≠ 0 ∨ msbPar m2 ≠ 0 ∨ msbPar m3 ≠ 0 then u3_msb_sgn m0 m1 m2 m3 else 0))))

private def u3_coeff_u3 : Int :=
  sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
    if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1 then 1 else 0))))

private theorem u3_coeff_const_eq : u3_coeff_const = 16 := rfl
private theorem u3_coeff_u2_eq : u3_coeff_u2 = 224 := rfl
private theorem u3_coeff_u3_eq : u3_coeff_u3 = 16 := rfl

/-- Generic affine 2-plane evaluation lemma: whenever `c1 = 1` (so the 4 active corners are
    `z0 ^^^ (b0 ? h1 : 0)` with shifts `h2 ^^^ (c2 ? h1 : 0)` and `h3 ^^^ (c3 ? h1 : 0)`),
    summing the 4-corner product over `(z0, h1, h2, h3) ∈ [0, 2^r)^4` gives `2^r * gowers2Int r F`! -/
private theorem sum_plane_c1 (r : Nat) (F : Nat → Int) (b0 c2 c3 : Nat) :
    sumInt (2 ^ r) (fun z0 => sumInt (2 ^ r) (fun h1 => sumInt (2 ^ r) (fun h2 => sumInt (2 ^ r) (fun h3 =>
      let b := if b0 = 0 then 0 else h1
      let u := if c2 = 0 then h2 else h2 ^^^ h1
      let v := if c3 = 0 then h3 else h3 ^^^ h1
      F (z0 ^^^ b) * F (z0 ^^^ b ^^^ u) * F (z0 ^^^ b ^^^ v) * F (z0 ^^^ b ^^^ u ^^^ v))))) =
    (2 : Int) ^ r * gowers2Int r F := by
  let R := 2 ^ r
  -- Swap `h1` outside `(z0, h2, h3)`
  rw [sumInt_swap]
  have hfix : ∀ h1, h1 < R →
      sumInt R (fun z0 => sumInt R (fun h2 => sumInt R (fun h3 =>
        let b := if b0 = 0 then 0 else h1
        let u := if c2 = 0 then h2 else h2 ^^^ h1
        let v := if c3 = 0 then h3 else h3 ^^^ h1
        F (z0 ^^^ b) * F (z0 ^^^ b ^^^ u) * F (z0 ^^^ b ^^^ v) * F (z0 ^^^ b ^^^ u ^^^ v)))) =
      gowers2Int r F := by
    intro h1 hh1
    dsimp only
    -- Reindex `z0` by `b`, `h2` by `c2 ? h1 : 0`, `h3` by `c3 ? h1 : 0`!
    have hb_lt : (if b0 = 0 then 0 else h1) < R := by split; exact Nat.two_pow_pos r; exact hh1
    rw [sumInt_xor_reindex r (if b0 = 0 then 0 else h1) hb_lt
      (fun z' => sumInt R (fun h2 => sumInt R (fun h3 =>
        let u := if c2 = 0 then h2 else h2 ^^^ h1
        let v := if c3 = 0 then h3 else h3 ^^^ h1
        F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v))))]
    unfold gowers2Int
    apply sumInt_congr; intro z' _
    have hc2_lt : (if c2 = 0 then 0 else h1) < R := by split; exact Nat.two_pow_pos r; exact hh1
    have hu_eq : ∀ h2, (if c2 = 0 then h2 else h2 ^^^ h1) = h2 ^^^ (if c2 = 0 then 0 else h1) := by
      intro h2; split <;> simp
    have hre2 : sumInt R (fun h2 => sumInt R (fun h3 =>
          let u := if c2 = 0 then h2 else h2 ^^^ h1
          let v := if c3 = 0 then h3 else h3 ^^^ h1
          F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v))) =
        sumInt R (fun h2 => sumInt R (fun h3 =>
          let v := if c3 = 0 then h3 else h3 ^^^ h1
          F z' * F (z' ^^^ h2) * F (z' ^^^ v) * F (z' ^^^ h2 ^^^ v))) := by
      have hcon : ∀ h2, h2 < R →
          sumInt R (fun h3 =>
            let u := if c2 = 0 then h2 else h2 ^^^ h1
            let v := if c3 = 0 then h3 else h3 ^^^ h1
            F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v)) =
          sumInt R (fun h3 =>
            let v := if c3 = 0 then h3 else h3 ^^^ h1
            F z' * F (z' ^^^ (h2 ^^^ (if c2 = 0 then 0 else h1))) * F (z' ^^^ v) *
            F (z' ^^^ (h2 ^^^ (if c2 = 0 then 0 else h1)) ^^^ v)) := by
        intro h2 _; apply sumInt_congr; intro h3 _; dsimp only; rw [hu_eq h2]
      rw [sumInt_congr hcon]
      exact sumInt_xor_reindex r (if c2 = 0 then 0 else h1) hc2_lt
        (fun u => sumInt R (fun h3 =>
          let v := if c3 = 0 then h3 else h3 ^^^ h1
          F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v)))
    rw [hre2]
    apply sumInt_congr; intro u _
    have hc3_lt : (if c3 = 0 then 0 else h1) < R := by split; exact Nat.two_pow_pos r; exact hh1
    have hv_eq : ∀ h3, (if c3 = 0 then h3 else h3 ^^^ h1) = h3 ^^^ (if c3 = 0 then 0 else h1) := by
      intro h3; split <;> simp
    have hcon3 : sumInt R (fun h3 =>
          let v := if c3 = 0 then h3 else h3 ^^^ h1
          F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v)) =
        sumInt R (fun h3 =>
          F z' * F (z' ^^^ u) * F (z' ^^^ (h3 ^^^ (if c3 = 0 then 0 else h1))) *
          F (z' ^^^ u ^^^ (h3 ^^^ (if c3 = 0 then 0 else h1)))) := by
      apply sumInt_congr; intro h3 _; dsimp only; rw [hv_eq h3]
    rw [hcon3]
    exact sumInt_xor_reindex r (if c3 = 0 then 0 else h1) hc3_lt
      (fun v => F z' * F (z' ^^^ u) * F (z' ^^^ v) * F (z' ^^^ u ^^^ v))
  rw [sumInt_congr hfix, sumInt_const, natCast_two_pow_ac]

/-- Pointwise factor identity for Case C (`msbPar m1 = 1`): for ANY `(z0, h1, h2, h3)`,
    `u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3` equals `u3_msb_sgn m0 m1 m2 m3` times the exact
    affine 2-plane product in `sum_plane_c1`! -/
private theorem u3_eval_caseC_c1 (m0 m1 m2 m3 : Nat) (hm0 : m0 < 4) (hm1 : m1 < 4) (hm2 : m2 < 4) (hm3 : m3 < 4)
    (hp1 : msbPar m1 = 1) (F : Nat → Int) (z0 h1 h2 h3 : Nat) :
    u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3 =
    u3_msb_sgn m0 m1 m2 m3 *
      (let b := if msbPar m0 = 1 then 0 else h1
       let u := if msbPar m2 = 0 then h2 else h2 ^^^ h1
       let v := if msbPar m3 = 0 then h3 else h3 ^^^ h1
       F (z0 ^^^ b) * F (z0 ^^^ b ^^^ u) * F (z0 ^^^ b ^^^ v) * F (z0 ^^^ b ^^^ u ^^^ v)) := by
  -- Express each of the 8 `msbSign` factors as `msbSignConst * (F(...) if active else 1)`!
  have hfac : ∀ m, m < 4 → ∀ s : Int, msbSign m s = msbSignConst m * (if msbPar m = 1 then s else 1) := by
    intro m hm s
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp [msbSign, msbSignConst, msbPar]
  have hpar_xor : ∀ a b, a < 4 → b < 4 → msbPar (a ^^^ b) = (msbPar a + msbPar b) % 2 := by
    intro a b ha hb
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> decide
  have hm01 : m0 ^^^ m1 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm1
  have hm02 : m0 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm2
  have hm012 : m0 ^^^ m1 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm2
  have hm03 : m0 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm3
  have hm013 : m0 ^^^ m1 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm3
  have hm023 : m0 ^^^ m2 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm02 hm3
  have hm0123 : m0 ^^^ m1 ^^^ m2 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm012 hm3
  unfold u3_eval_corner u3_msb_sgn
  rw [hfac m0 hm0, hfac (m0 ^^^ m1) hm01, hfac (m0 ^^^ m2) hm02, hfac (m0 ^^^ m1 ^^^ m2) hm012,
      hfac (m0 ^^^ m3) hm03, hfac (m0 ^^^ m1 ^^^ m3) hm013, hfac (m0 ^^^ m2 ^^^ m3) hm023,
      hfac (m0 ^^^ m1 ^^^ m2 ^^^ m3) hm0123]
  have hp01 : msbPar (m0 ^^^ m1) = (msbPar m0 + 1) % 2 := by rw [hpar_xor m0 m1 hm0 hm1, hp1]
  have hp02 : msbPar (m0 ^^^ m2) = (msbPar m0 + msbPar m2) % 2 := hpar_xor m0 m2 hm0 hm2
  have hp012 : msbPar (m0 ^^^ m1 ^^^ m2) = (msbPar m0 + 1 + msbPar m2) % 2 := by
    rw [hpar_xor (m0 ^^^ m1) m2 hm01 hm2, hp01]; omega
  have hp03 : msbPar (m0 ^^^ m3) = (msbPar m0 + msbPar m3) % 2 := hpar_xor m0 m3 hm0 hm3
  have hp013 : msbPar (m0 ^^^ m1 ^^^ m3) = (msbPar m0 + 1 + msbPar m3) % 2 := by
    rw [hpar_xor (m0 ^^^ m1) m3 hm01 hm3, hp01]; omega
  have hp023 : msbPar (m0 ^^^ m2 ^^^ m3) = (msbPar m0 + msbPar m2 + msbPar m3) % 2 := by
    rw [hpar_xor (m0 ^^^ m2) m3 hm02 hm3, hp02]; omega
  have hp0123 : msbPar (m0 ^^^ m1 ^^^ m2 ^^^ m3) = (msbPar m0 + 1 + msbPar m2 + msbPar m3) % 2 := by
    rw [hpar_xor (m0 ^^^ m1 ^^^ m2) m3 hm012 hm3, hp012]; omega
  rw [hp01, hp02, hp012, hp03, hp013, hp023, hp0123]
  have hp0_lt : msbPar m0 < 2 := Nat.mod_lt _ (by decide)
  have hp2_lt : msbPar m2 < 2 := Nat.mod_lt _ (by decide)
  have hp3_lt : msbPar m3 < 2 := Nat.mod_lt _ (by decide)
  -- Helper XOR rearrangements for all 8 parity combinations `(msbPar m0, msbPar m2, msbPar m3) ∈ {0, 1}^3`!
  have hx_h1_h2h1 : z0 ^^^ h1 ^^^ (h2 ^^^ h1) = z0 ^^^ h2 := by
    rw [Nat.xor_assoc z0 h1 (h2 ^^^ h1), Nat.xor_comm h2 h1, ← Nat.xor_assoc h1 h1 h2, Nat.xor_self, Nat.zero_xor]
  have hx_h1_h3h1 : z0 ^^^ h1 ^^^ (h3 ^^^ h1) = z0 ^^^ h3 := by
    rw [Nat.xor_assoc z0 h1 (h3 ^^^ h1), Nat.xor_comm h3 h1, ← Nat.xor_assoc h1 h1 h3, Nat.xor_self, Nat.zero_xor]
  have hx_0_h2h1 : z0 ^^^ (h2 ^^^ h1) = z0 ^^^ h1 ^^^ h2 := by
    rw [Nat.xor_comm h2 h1, ← Nat.xor_assoc]
  have hx_0_h3h1 : z0 ^^^ (h3 ^^^ h1) = z0 ^^^ h1 ^^^ h3 := by
    rw [Nat.xor_comm h3 h1, ← Nat.xor_assoc]
  have hx_2_h3h1 : z0 ^^^ h2 ^^^ (h3 ^^^ h1) = z0 ^^^ h1 ^^^ h2 ^^^ h3 := by
    rw [Nat.xor_comm h3 h1, ← Nat.xor_assoc, Nat.xor_assoc z0 h2 h1, Nat.xor_comm h2 h1, ← Nat.xor_assoc]
  have hx_12_h3h1 : z0 ^^^ h1 ^^^ h2 ^^^ (h3 ^^^ h1) = z0 ^^^ h2 ^^^ h3 := by
    rw [Nat.xor_comm h3 h1, ← Nat.xor_assoc, Nat.xor_assoc (z0 ^^^ h1) h2 h1, Nat.xor_comm h2 h1,
        ← Nat.xor_assoc (z0 ^^^ h1) h1 h2, Nat.xor_assoc z0 h1 h1, Nat.xor_self, Nat.xor_zero]
  rcases (by omega : msbPar m0 = 0 ∨ msbPar m0 = 1) with h0 | h0 <;>
  rcases (by omega : msbPar m2 = 0 ∨ msbPar m2 = 1) with h2' | h2' <;>
  rcases (by omega : msbPar m3 = 0 ∨ msbPar m3 = 1) with h3' | h3'
  all_goals simp [h0, h2', h3', hx_h1_h2h1, hx_h1_h3h1, hx_0_h2h1, hx_0_h3h1, hx_2_h3h1, hx_12_h3h1]
  all_goals grind

private theorem u3_eval_swap12 (m0 m1 m2 m3 : Nat) (F : Nat → Int) (z0 h1 h2 h3 : Nat) :
    u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3 = u3_eval_corner m0 m2 m1 m3 F z0 h2 h1 h3 := by
  unfold u3_eval_corner
  have hm : m0 ^^^ m1 ^^^ m2 = m0 ^^^ m2 ^^^ m1 := by
    rw [Nat.xor_assoc, Nat.xor_comm m1 m2, ← Nat.xor_assoc]
  have hh : z0 ^^^ h1 ^^^ h2 = z0 ^^^ h2 ^^^ h1 := by
    rw [Nat.xor_assoc, Nat.xor_comm h1 h2, ← Nat.xor_assoc]
  rw [hm, hh]; grind

private theorem u3_eval_swap13 (m0 m1 m2 m3 : Nat) (F : Nat → Int) (z0 h1 h2 h3 : Nat) :
    u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3 = u3_eval_corner m0 m3 m2 m1 F z0 h3 h2 h1 := by
  unfold u3_eval_corner
  have hm1 : m0 ^^^ m1 ^^^ m3 = m0 ^^^ m3 ^^^ m1 := by
    rw [Nat.xor_assoc, Nat.xor_comm m1 m3, ← Nat.xor_assoc]
  have hm2 : m0 ^^^ m1 ^^^ m2 ^^^ m3 = m0 ^^^ m3 ^^^ m2 ^^^ m1 := by
    rw [Nat.xor_assoc (m0 ^^^ m1) m2 m3, Nat.xor_comm m2 m3, ← Nat.xor_assoc (m0 ^^^ m1) m3 m2,
        hm1, Nat.xor_assoc (m0 ^^^ m3) m1 m2, Nat.xor_comm m1 m2, ← Nat.xor_assoc]
  have hh1 : z0 ^^^ h1 ^^^ h3 = z0 ^^^ h3 ^^^ h1 := by
    rw [Nat.xor_assoc, Nat.xor_comm h1 h3, ← Nat.xor_assoc]
  have hh2 : z0 ^^^ h1 ^^^ h2 ^^^ h3 = z0 ^^^ h3 ^^^ h2 ^^^ h1 := by
    rw [Nat.xor_assoc (z0 ^^^ h1) h2 h3, Nat.xor_comm h2 h3, ← Nat.xor_assoc (z0 ^^^ h1) h3 h2,
        hh1, Nat.xor_assoc (z0 ^^^ h3) h1 h2, Nat.xor_comm h1 h2, ← Nat.xor_assoc]
  rw [hm1, hm2, hh1, hh2]; grind

private theorem u3_msb_sgn_swap12 (m0 m1 m2 m3 : Nat) :
    u3_msb_sgn m0 m1 m2 m3 = u3_msb_sgn m0 m2 m1 m3 := by
  unfold u3_msb_sgn
  have hm : m0 ^^^ m1 ^^^ m2 = m0 ^^^ m2 ^^^ m1 := by
    rw [Nat.xor_assoc, Nat.xor_comm m1 m2, ← Nat.xor_assoc]
  rw [hm]; grind

private theorem u3_msb_sgn_swap13 (m0 m1 m2 m3 : Nat) :
    u3_msb_sgn m0 m1 m2 m3 = u3_msb_sgn m0 m3 m2 m1 := by
  unfold u3_msb_sgn
  have hm1 : m0 ^^^ m1 ^^^ m3 = m0 ^^^ m3 ^^^ m1 := by
    rw [Nat.xor_assoc, Nat.xor_comm m1 m3, ← Nat.xor_assoc]
  have hm2 : m0 ^^^ m1 ^^^ m2 ^^^ m3 = m0 ^^^ m3 ^^^ m2 ^^^ m1 := by
    rw [Nat.xor_assoc (m0 ^^^ m1) m2 m3, Nat.xor_comm m2 m3, ← Nat.xor_assoc (m0 ^^^ m1) m3 m2,
        hm1, Nat.xor_assoc (m0 ^^^ m3) m1 m2, Nat.xor_comm m1 m2, ← Nat.xor_assoc]
  rw [hm1, hm2]; grind

/-- **EXACT `U^3` MSB-SPLITTING RECURRENCE FOR ADDITION CARRY (`ALL k ≥ 0`)**:
    `gowers3Sum (2*(k+1)) (addCarryFn (k+1)) =`
    `  16 * 2^(8*k) + 224 * 2^(2*k) * gowers2Sum (2*k) (addCarryFn k) + 16 * gowers3Sum (2*k) (addCarryFn k)`. -/
theorem addition_carry_U3_step (k : Nat) :
    gowers3Sum (2 * (k + 1)) (addCarryFn (k + 1)) =
    16 * (2 : Int) ^ (8 * k) +
    224 * (2 : Int) ^ (2 * k) * gowers2Sum (2 * k) (addCarryFn k) +
    16 * gowers3Sum (2 * k) (addCarryFn k) := by
  let r := 2 * k
  let R := 2 ^ r
  have hR4 : 2 ^ (2 * (k + 1)) = R * 4 := by
    dsimp only [R, r]; have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this, Nat.pow_add]
  have hp := packMSB_props k
  rw [← gowers3Sum_bij (2 * (k + 1)) (unpackMSB k) (packMSB k) hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hp.2.2.2.2]
  let F (z : Nat) : Int := signBit (addCarryFn k z)
  -- Split all 4 variables `(z, h1, h2, h3)` into `(m0, m1, m2, m3 < 4)` and `(z0, h1, h2, h3 < R)`!
  have hsplit : gowers3Sum (2 * (k + 1)) (fun x => addCarryFn (k + 1) (unpackMSB k x)) =
      sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
        sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
          u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))))))) := by
    unfold gowers3Sum
    rw [hR4, sumInt_split4_mul R]
    apply sumInt_congr; intro m0 hm0
    have hA : ∀ z0, z0 < R →
        sumInt (R * 4) (fun a1 => sumInt (R * 4) (fun a2 => sumInt (R * 4) (fun a3 =>
          signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a1))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a2))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a1 ^^^ a2))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a3))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a1 ^^^ a3))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a2 ^^^ a3))) *
          signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a1 ^^^ a2 ^^^ a3)))))) =
        sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
          sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
            u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))))) := by
      intro z0 hz0
      rw [sumInt_split4_mul R]; apply sumInt_congr; intro m1 hm1
      have hB : ∀ h1, h1 < R →
          sumInt (R * 4) (fun a2 => sumInt (R * 4) (fun a3 =>
            signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1)))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a2))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ a2))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a3))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ a3))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a2 ^^^ a3))) *
            signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ a2 ^^^ a3))))) =
          sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
            sumInt R (fun h2 => sumInt R (fun h3 => u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))) := by
        intro h1 hh1
        rw [sumInt_split4_mul R]; apply sumInt_congr; intro m2 hm2
        have hC : ∀ h2, h2 < R →
            sumInt (R * 4) (fun a3 =>
              signBit (addCarryFn (k + 1) (unpackMSB k (z0 + R * m0))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1)))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h2 + R * m2)))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ (h2 + R * m2)))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ a3))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ a3))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h2 + R * m2) ^^^ a3))) *
              signBit (addCarryFn (k + 1) (unpackMSB k ((z0 + R * m0) ^^^ (h1 + R * m1) ^^^ (h2 + R * m2) ^^^ a3)))) =
            sumInt 4 (fun m3 => sumInt R (fun h3 => u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)) := by
          intro h2 hh2
          rw [sumInt_split4_mul R]; apply sumInt_congr; intro m3 hm3; apply sumInt_congr; intro h3 hh3
          have h01 : z0 ^^^ h1 < R := Nat.xor_lt_two_pow hz0 hh1
          have h02 : z0 ^^^ h2 < R := Nat.xor_lt_two_pow hz0 hh2
          have h012 : z0 ^^^ h1 ^^^ h2 < R := Nat.xor_lt_two_pow h01 hh2
          have h03 : z0 ^^^ h3 < R := Nat.xor_lt_two_pow hz0 hh3
          have h013 : z0 ^^^ h1 ^^^ h3 < R := Nat.xor_lt_two_pow h01 hh3
          have h023 : z0 ^^^ h2 ^^^ h3 < R := Nat.xor_lt_two_pow h02 hh3
          have h0123 : z0 ^^^ h1 ^^^ h2 ^^^ h3 < R := Nat.xor_lt_two_pow h012 hh3
          have hm01 : m0 ^^^ m1 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm1
          have hm02 : m0 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm2
          have hm012 : m0 ^^^ m1 ^^^ m2 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm2
          have hm03 : m0 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm0 hm3
          have hm013 : m0 ^^^ m1 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm01 hm3
          have hm023 : m0 ^^^ m2 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm02 hm3
          have hm0123 : m0 ^^^ m1 ^^^ m2 ^^^ m3 < 4 := Nat.xor_lt_two_pow (n := 2) hm012 hm3
          rw [xor_split_msb r z0 h1 m0 m1 hz0 hh1, xor_split_msb r z0 h2 m0 m2 hz0 hh2,
              xor_split_msb r (z0 ^^^ h1) h2 (m0 ^^^ m1) m2 h01 hh2,
              xor_split_msb r z0 h3 m0 m3 hz0 hh3,
              xor_split_msb r (z0 ^^^ h1) h3 (m0 ^^^ m1) m3 h01 hh3,
              xor_split_msb r (z0 ^^^ h2) h3 (m0 ^^^ m2) m3 h02 hh3,
              xor_split_msb r (z0 ^^^ h1 ^^^ h2) h3 (m0 ^^^ m1 ^^^ m2) m3 h012 hh3]
          unfold u3_eval_corner
          rw [addCarryFn_unpackMSB_sign k z0 m0 hz0 hm0,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h1) (m0 ^^^ m1) h01 hm01,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h2) (m0 ^^^ m2) h02 hm02,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h1 ^^^ h2) (m0 ^^^ m1 ^^^ m2) h012 hm012,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h3) (m0 ^^^ m3) h03 hm03,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h1 ^^^ h3) (m0 ^^^ m1 ^^^ m3) h013 hm013,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h2 ^^^ h3) (m0 ^^^ m2 ^^^ m3) h023 hm023,
              addCarryFn_unpackMSB_sign k (z0 ^^^ h1 ^^^ h2 ^^^ h3) (m0 ^^^ m1 ^^^ m2 ^^^ m3) h0123 hm0123]
        rw [sumInt_congr hC, sumInt_swap]
      rw [sumInt_congr hB, sumInt_swap]; apply sumInt_congr; intro m2 _; rw [sumInt_swap]
    rw [sumInt_congr hA, sumInt_swap]
    apply sumInt_congr; intro m1 _; rw [sumInt_swap]
    apply sumInt_congr; intro m2 _; rw [sumInt_swap]
  rw [hsplit]
  -- Evaluate EVERY one of the 256 MSB tuples `(m0, m1, m2, m3)` cleanly in 3 cases!
  have hquad : ∀ m0, m0 < 4 → ∀ m1, m1 < 4 → ∀ m2, m2 < 4 → ∀ m3, m3 < 4 →
      sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
        u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))) =
      (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0 then
        u3_msb_sgn m0 m1 m2 m3 * (2 : Int) ^ (8 * k)
       else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1 then
        gowers3Sum r (addCarryFn k)
       else u3_msb_sgn m0 m1 m2 m3 * ((2 : Int) ^ r * gowers2Int r F)) := by
    intro m0 hm0 m1 hm1 m2 hm2 m3 hm3
    have hp_lt : ∀ m, msbPar m = 0 ∨ msbPar m = 1 := fun m => by unfold msbPar; omega
    have hcaseC1 : ∀ a0 a1 a2 a3, a0 < 4 → a1 < 4 → a2 < 4 → a3 < 4 → msbPar a1 = 1 →
        sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
          u3_eval_corner a0 a1 a2 a3 F z0 h1 h2 h3)))) =
        u3_msb_sgn a0 a1 a2 a3 * ((2 : Int) ^ r * gowers2Int r F) := by
      intro a0 a1 a2 a3 ha0 ha1 ha2 ha3 hpa1
      have hcon : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
            u3_eval_corner a0 a1 a2 a3 F z0 h1 h2 h3)))) =
          u3_msb_sgn a0 a1 a2 a3 *
          sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
            let b := if (if msbPar a0 = 1 then 0 else 1) = 0 then 0 else h1
            let u := if msbPar a2 = 0 then h2 else h2 ^^^ h1
            let v := if msbPar a3 = 0 then h3 else h3 ^^^ h1
            F (z0 ^^^ b) * F (z0 ^^^ b ^^^ u) * F (z0 ^^^ b ^^^ v) * F (z0 ^^^ b ^^^ u ^^^ v))))) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro z0 _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro h1 _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro h2 _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro h3 _
        rw [u3_eval_caseC_c1 a0 a1 a2 a3 ha0 ha1 ha2 ha3 hpa1 F z0 h1 h2 h3]
        dsimp only; rcases hp_lt a0 with h0 | h0 <;> simp [h0]
      rw [hcon, sum_plane_c1 r F (if msbPar a0 = 1 then 0 else 1) (msbPar a2) (msbPar a3)]
    by_cases hp1 : msbPar m1 = 1
    · have hne1 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0) := by omega
      have hne2 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1) := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact hcaseC1 m0 m1 m2 m3 hm0 hm1 hm2 hm3 hp1
    · by_cases hp2 : msbPar m2 = 1
      · have hne1 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0) := by omega
        have hne2 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1) := by omega
        simp only [hne1, hne2, ↓reduceIte]
        have hsw : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
              u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))) =
            sumInt R (fun z0 => sumInt R (fun h2 => sumInt R (fun h1 => sumInt R (fun h3 =>
              u3_eval_corner m0 m2 m1 m3 F z0 h2 h1 h3)))) := by
          apply sumInt_congr; intro z0 _
          rw [sumInt_swap]; apply sumInt_congr; intro h2 _; apply sumInt_congr; intro h1 _
          apply sumInt_congr; intro h3 _; exact u3_eval_swap12 m0 m1 m2 m3 F z0 h1 h2 h3
        rw [hsw, hcaseC1 m0 m2 m1 m3 hm0 hm2 hm1 hm3 hp2, u3_msb_sgn_swap12]
      · by_cases hp3 : msbPar m3 = 1
        · have hne1 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0) := by omega
          have hne2 : ¬ (msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1) := by omega
          simp only [hne1, hne2, ↓reduceIte]
          have hsw : sumInt R (fun z0 => sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
                u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3)))) =
              sumInt R (fun z0 => sumInt R (fun h3 => sumInt R (fun h2 => sumInt R (fun h1 =>
                u3_eval_corner m0 m3 m2 m1 F z0 h3 h2 h1)))) := by
            apply sumInt_congr; intro z0 _
            have h12 : sumInt R (fun h1 => sumInt R (fun h2 => sumInt R (fun h3 =>
                  u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3))) =
                sumInt R (fun h1 => sumInt R (fun h3 => sumInt R (fun h2 =>
                  u3_eval_corner m0 m1 m2 m3 F z0 h1 h2 h3))) :=
              sumInt_congr (fun h1 _ => sumInt_swap R R _)
            rw [h12, sumInt_swap]
            apply sumInt_congr; intro h3 _
            rw [sumInt_swap]; apply sumInt_congr; intro h2 _; apply sumInt_congr; intro h1 _
            exact u3_eval_swap13 m0 m1 m2 m3 F z0 h1 h2 h3
          rw [hsw, hcaseC1 m0 m3 m2 m1 hm0 hm3 hm2 hm1 hp3, u3_msb_sgn_swap13]
        · -- Case A (`msbPar m0 = 0`) & Case B (`msbPar m0 = 1`), with `m1, m2, m3 ∈ {0, 3}`!
          have hp1_0 : msbPar m1 = 0 := by rcases hp_lt m1 with h | h; exact h; exact absurd h hp1
          have hp2_0 : msbPar m2 = 0 := by rcases hp_lt m2 with h | h; exact h; exact absurd h hp2
          have hp3_0 : msbPar m3 = 0 := by rcases hp_lt m3 with h | h; exact h; exact absurd h hp3
          have hm1_03 : m1 = 0 ∨ m1 = 3 := by unfold msbPar at hp1_0; omega
          have hm2_03 : m2 = 0 ∨ m2 = 3 := by unfold msbPar at hp2_0; omega
          have hm3_03 : m3 = 0 ∨ m3 = 3 := by unfold msbPar at hp3_0; omega
          have hR4' : (R : Int) * ((R : Int) * ((R : Int) * (R : Int))) = (2 : Int) ^ (8 * k) := by
            dsimp only [R, r]; rw [natCast_two_pow_ac]
            have : 8 * k = 2 * k + (2 * k + (2 * k + 2 * k)) := by omega
            rw [this, Int.pow_add, Int.pow_add, Int.pow_add]
          rcases (by omega : m0 = 0 ∨ m0 = 1 ∨ m0 = 2 ∨ m0 = 3) with rfl | rfl | rfl | rfl
          · -- m0 = 0: all 8 corners in `{0, 3}` -> constant!
            simp only [hp1_0, hp2_0, hp3_0, show msbPar 0 = 0 by decide, and_self, ↓reduceIte]
            have hconst : ∀ z0 h1 h2 h3, u3_eval_corner 0 m1 m2 m3 F z0 h1 h2 h3 = u3_msb_sgn 0 m1 m2 m3 := by
              intro z0 h1 h2 h3; unfold u3_eval_corner u3_msb_sgn
              rcases hm1_03 with rfl | rfl <;> rcases hm2_03 with rfl | rfl <;> rcases hm3_03 with rfl | rfl <;>
                simp [msbSign, msbSignConst]
            simp only [hconst, sumInt_const]; grind
          · -- m0 = 1: all 8 corners in `{1, 2}` -> exact `gowers3Sum`!
            simp only [hp1_0, hp2_0, hp3_0, show msbPar 1 = 1 by decide,
                       show (1 : Nat) = 0 ↔ False by decide, and_false, and_self, ↓reduceIte]
            have hall : ∀ z0 h1 h2 h3, u3_eval_corner 1 m1 m2 m3 F z0 h1 h2 h3 =
                F z0 * F (z0 ^^^ h1) * F (z0 ^^^ h2) * F (z0 ^^^ h1 ^^^ h2) *
                F (z0 ^^^ h3) * F (z0 ^^^ h1 ^^^ h3) * F (z0 ^^^ h2 ^^^ h3) * F (z0 ^^^ h1 ^^^ h2 ^^^ h3) := by
              intro z0 h1 h2 h3; unfold u3_eval_corner
              rcases hm1_03 with rfl | rfl <;> rcases hm2_03 with rfl | rfl <;> rcases hm3_03 with rfl | rfl <;>
                simp [msbSign]
            simp only [hall]; rfl
          · -- m0 = 2: all 8 corners in `{1, 2}` -> exact `gowers3Sum`!
            simp only [hp1_0, hp2_0, hp3_0, show msbPar 2 = 1 by decide,
                       show (1 : Nat) = 0 ↔ False by decide, and_false, and_self, ↓reduceIte]
            have hall : ∀ z0 h1 h2 h3, u3_eval_corner 2 m1 m2 m3 F z0 h1 h2 h3 =
                F z0 * F (z0 ^^^ h1) * F (z0 ^^^ h2) * F (z0 ^^^ h1 ^^^ h2) *
                F (z0 ^^^ h3) * F (z0 ^^^ h1 ^^^ h3) * F (z0 ^^^ h2 ^^^ h3) * F (z0 ^^^ h1 ^^^ h2 ^^^ h3) := by
              intro z0 h1 h2 h3; unfold u3_eval_corner
              rcases hm1_03 with rfl | rfl <;> rcases hm2_03 with rfl | rfl <;> rcases hm3_03 with rfl | rfl <;>
                simp [msbSign]
            simp only [hall]; rfl
          · -- m0 = 3: all 8 corners in `{0, 3}` -> constant!
            simp only [hp1_0, hp2_0, hp3_0, show msbPar 3 = 0 by decide, and_self, ↓reduceIte]
            have hconst : ∀ z0 h1 h2 h3, u3_eval_corner 3 m1 m2 m3 F z0 h1 h2 h3 = u3_msb_sgn 3 m1 m2 m3 := by
              intro z0 h1 h2 h3; unfold u3_eval_corner u3_msb_sgn
              rcases hm1_03 with rfl | rfl <;> rcases hm2_03 with rfl | rfl <;> rcases hm3_03 with rfl | rfl <;>
                simp [msbSign, msbSignConst]
            simp only [hconst, sumInt_const]; grind
  rw [sumInt_congr (fun m0 hm0 => sumInt_congr (fun m1 hm1 =>
        sumInt_congr (fun m2 hm2 => sumInt_congr (fun m3 hm3 => hquad m0 hm0 m1 hm1 m2 hm2 m3 hm3))))]
  -- Combine the 256 closed-form terms into `u3_coeff_const * 2^(8*k) + u3_coeff_u2 * (...) + u3_coeff_u3 * (...)`!
  let A : Int := (2 : Int) ^ (8 * k)
  let B : Int := (2 : Int) ^ r * gowers2Int r F
  let C : Int := gowers3Sum r (addCarryFn k)
  have hcombine : ∀ m0, m0 < 4 → ∀ m1, m1 < 4 → ∀ m2, m2 < 4 → ∀ m3, m3 < 4 →
      (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0 then u3_msb_sgn m0 m1 m2 m3 * A
       else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1 then C
       else u3_msb_sgn m0 m1 m2 m3 * B) =
      (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0 then u3_msb_sgn m0 m1 m2 m3 else 0) * A +
      (if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1 then (1 : Int) else 0) * C +
      (if msbPar m1 ≠ 0 ∨ msbPar m2 ≠ 0 ∨ msbPar m3 ≠ 0 then u3_msb_sgn m0 m1 m2 m3 else 0) * B := by
    intro m0 _ m1 _ m2 _ m3 _
    have hp0 : msbPar m0 = 0 ∨ msbPar m0 = 1 := by unfold msbPar; omega
    have hp1 : msbPar m1 = 0 ∨ msbPar m1 = 1 := by unfold msbPar; omega
    have hp2 : msbPar m2 = 0 ∨ msbPar m2 = 1 := by unfold msbPar; omega
    have hp3 : msbPar m3 = 0 ∨ msbPar m3 = 1 := by unfold msbPar; omega
    rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> rcases hp3 with h3 | h3 <;>
      simp [h0, h1, h2, h3]
  have hsum_split :
      sumInt 4 (fun m0 => sumInt 4 (fun m1 => sumInt 4 (fun m2 => sumInt 4 (fun m3 =>
        if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 0 then u3_msb_sgn m0 m1 m2 m3 * A
        else if msbPar m1 = 0 ∧ msbPar m2 = 0 ∧ msbPar m3 = 0 ∧ msbPar m0 = 1 then C
        else u3_msb_sgn m0 m1 m2 m3 * B)))) =
      u3_coeff_const * A + u3_coeff_u3 * C + u3_coeff_u2 * B := by
    rw [sumInt_congr (fun m0 hm0 => sumInt_congr (fun m1 hm1 =>
          sumInt_congr (fun m2 hm2 => sumInt_congr (fun m3 hm3 => hcombine m0 hm0 m1 hm1 m2 hm2 m3 hm3))))]
    have hmul_r : ∀ n (g : Nat → Int) (c : Int), sumInt n (fun i => g i * c) = sumInt n g * c := by
      intro n g c
      induction n with
      | zero => simp [sumInt]
      | succ s ih =>
        change sumInt s (fun i => g i * c) + g s * c = (sumInt s g + g s) * c
        rw [ih]; grind
    simp only [sumInt_add, hmul_r]
    rfl
  rw [hsum_split, u3_coeff_const_eq, u3_coeff_u2_eq, u3_coeff_u3_eq]
  dsimp only [A, B, C, F, r]
  change 16 * (2 : Int) ^ (8 * k) + 16 * gowers3Sum (2 * k) (addCarryFn k) +
      224 * ((2 : Int) ^ (2 * k) * gowers2Sum (2 * k) (addCarryFn k)) = _
  grind

/-- **EXACT CLOSED FORM FOR ADDITION CARRY GOWERS `U^3` SUM (`ALL k ≥ 1`)**:
    `5 * gowers3Sum (2 * k) (addCarryFn k) = (2^(4*k - 3) + 15 * 2^(k - 1) - 7) * 2^(4*k + 3)`. -/
theorem addition_carry_U3_exact (k : Nat) (hk : k ≥ 1) :
    5 * gowers3Sum (2 * k) (addCarryFn k) =
    ((2 : Int) ^ (4 * k - 3) + 15 * (2 : Int) ^ (k - 1) - 7) * (2 : Int) ^ (4 * k + 3) := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · have hn1 : n ≥ 1 := by omega
      have ih' := ih hn1
      rw [addition_carry_U3_step n]
      have hu2 := addition_carry_U2_exact n
      -- Clear factor 7 in `224 = 32 * 7`!
      have h224 : (224 : Int) * (2 : Int) ^ (2 * n) * gowers2Sum (2 * n) (addCarryFn n) =
          32 * (2 : Int) ^ (2 * n) * (7 * gowers2Sum (2 * n) (addCarryFn n)) := by grind
      rw [h224, hu2]
      have hp1 : (2 : Int) ^ (4 * (n + 1) - 3) = 16 * (2 : Int) ^ (4 * n - 3) := by
        have : 4 * (n + 1) - 3 = (4 * n - 3) + 4 := by omega
        rw [this, Int.pow_add]; grind
      have hp2 : (2 : Int) ^ (n + 1 - 1) = 2 * (2 : Int) ^ (n - 1) := by
        have : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [this, Int.pow_add]; grind
      have hp3 : (2 : Int) ^ (4 * (n + 1) + 3) = 16 * (2 : Int) ^ (4 * n + 3) := by
        have : 4 * (n + 1) + 3 = (4 * n + 3) + 4 := by omega
        rw [this, Int.pow_add]; grind
      have hp8 : (2 : Int) ^ (8 * n) = (2 : Int) ^ (4 * n - 3) * (2 : Int) ^ (4 * n + 3) := by
        rw [← Int.pow_add]; congr 1; omega
      have hp5 : (2 : Int) ^ (2 * n) * (2 : Int) ^ (3 * n) = (2 : Int) ^ (n - 1) * (2 : Int) ^ (4 * n + 1) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      have hp43 : (2 : Int) ^ (4 * n + 3) = 4 * (2 : Int) ^ (4 * n + 1) := by
        have : 4 * n + 3 = (4 * n + 1) + 2 := by omega
        rw [this, Int.pow_add]; grind
      have hp8' : (2 : Int) ^ (2 * n) * ((2 : Int) ^ (3 * n) * (2 : Int) ^ (3 * n)) =
          (2 : Int) ^ (4 * n - 3) * (2 : Int) ^ (4 * n + 3) := by
        rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
      have hre : 32 * (2 : Int) ^ (2 * n) * (((2 : Int) ^ (3 * n) + 6) * (2 : Int) ^ (3 * n)) =
          32 * ((2 : Int) ^ (2 * n) * ((2 : Int) ^ (3 * n) * (2 : Int) ^ (3 * n))) +
          192 * ((2 : Int) ^ (2 * n) * (2 : Int) ^ (3 * n)) := by grind
      rw [hre, hp8', hp5, hp1, hp2, hp3, hp8]
      rw [hp43] at ih' ⊢
      grind

/-- **MAIN THEOREM 1 (EXACT CLOSED-FORM 2-RENYI MAGIC OF BINARY ADDITION CARRY, ALL `k ≥ 1`)**:
    `5 * pauli4Sum (2 * k) (addCarryFn k) = (2^(4*k - 3) + 15 * 2^(k - 1) - 7) * 2^(6*k + 3)`.
    Equivalently:
      `2^{-M_2(c_k)} = 1/5 + 3 / 2^(3k - 2) - 7 / (5 * 2^(4k - 3))`  (`lim_{k -> ∞} M_2(c_k) = log_2 5`)! -/
theorem addition_carry_pauli4_exact (k : Nat) (hk : k ≥ 1) :
    5 * pauli4Sum (2 * k) (addCarryFn k) =
    ((2 : Int) ^ (4 * k - 3) + 15 * (2 : Int) ^ (k - 1) - 7) * (2 : Int) ^ (6 * k + 3) := by
  rw [pauli4Sum_eq_two_pow_mul_gowers3]
  have hre : 5 * ((2 : Int) ^ (2 * k) * gowers3Sum (2 * k) (addCarryFn k)) =
      (2 : Int) ^ (2 * k) * (5 * gowers3Sum (2 * k) (addCarryFn k)) := by grind
  rw [hre, addition_carry_U3_exact k hk]
  have hp : (2 : Int) ^ (2 * k) * (2 : Int) ^ (4 * k + 3) = (2 : Int) ^ (6 * k + 3) := by
    rw [← Int.pow_add]; congr 1; omega
  grind

/-- **EXACT 2-ADIC VALUATION & ODD DENOMINATOR OF ADDITION CARRY (`ALL k ≥ 2`)**:
    For every `k ≥ 2`, `D_k^{add} = (2^(4*k - 3) + 15 * 2^(k - 1) - 7) / 5` is a positive **ODD**
    integer, `pauli4Sum (2 * k) (addCarryFn k) = D_k^{add} * 2^(6*k + 3)`, and
    `v_2(N_odd (2 * k) (addCarryFn k)) = 4 * k + 2`! -/
theorem addition_carry_D_odd (k : Nat) (hk : k ≥ 2) :
    ∃ D_k : Nat,
      D_k % 2 = 1 ∧
      5 * D_k = 2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) - 7 ∧
      pauli4Sum (2 * k) (addCarryFn k) = (D_k : Int) * (2 : Int) ^ (6 * k + 3) ∧
      ∃ q_odd : Nat, q_odd % 2 = 1 ∧ N_odd (2 * k) (addCarryFn k) = 2 ^ (4 * k + 2) * q_odd := by
  -- Show `2^(4*k - 3) % 5 = 2` for all `k ≥ 1`
  have hmod5 : ∀ n : Nat, (2 ^ (4 * n + 1)) % 5 = 2 := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      have : 4 * (m + 1) + 1 = (4 * m + 1) + 4 := by omega
      rw [this, Nat.pow_add, Nat.mul_mod, ih]
  have h4k : 4 * k - 3 = 4 * (k - 1) + 1 := by omega
  have h2m5 : (2 ^ (4 * k - 3)) % 5 = 2 := by rw [h4k]; exact hmod5 (k - 1)
  have hge7 : 2 ^ (4 * k - 3) ≥ 32 := by
    have : 2 ^ 5 ≤ 2 ^ (4 * k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdvd5 : (2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) - 7) % 5 = 0 := by omega
  let D_k : Nat := (2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) - 7) / 5
  have h5D : 5 * D_k = 2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) - 7 := by omega
  have hev1 : 2 ^ (4 * k - 3) % 2 = 0 := by
    have : 4 * k - 3 = (4 * k - 4) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hev2 : 2 ^ (k - 1) % 2 = 0 := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hDodd : D_k % 2 = 1 := by omega
  have hcast : ((2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) - 7 : Nat) : Int) =
      (2 : Int) ^ (4 * k - 3) + 15 * (2 : Int) ^ (k - 1) - 7 := by
    have hge : 7 ≤ 2 ^ (4 * k - 3) + 15 * 2 ^ (k - 1) := by omega
    rw [Int.ofNat_sub hge, Int.natCast_add, Int.natCast_mul, natCast_two_pow_ac, natCast_two_pow_ac]; rfl
  have hpauli : pauli4Sum (2 * k) (addCarryFn k) = (D_k : Int) * (2 : Int) ^ (6 * k + 3) := by
    have h := addition_carry_pauli4_exact k (by omega)
    rw [← hcast, ← h5D, Int.natCast_mul] at h
    grind
  -- Derive `N_odd (2 * k) (addCarryFn k) = 2^(4*k + 2) * q_odd` with `q_odd` odd!
  have hN := pauli4Sum_eq_N_odd (2 * k) (addCarryFn k)
  rw [hpauli] at hN
  have hpow6 : (2 : Int) ^ (6 * k + 3) = (2 : Int) ^ (2 * k) * (2 : Int) ^ (4 * k + 3) := by
    rw [← Int.pow_add]; congr 1; omega
  rw [hpow6] at hN
  have hpos : (2 : Int) ^ (2 * k) ≠ 0 := by
    have : (0 : Int) < (2 : Int) ^ (2 * k) := by rw [← natCast_two_pow_ac]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
    omega
  have hcancel : (D_k : Int) * (2 : Int) ^ (4 * k + 3) = (2 : Int) ^ (4 * (2 * k)) - 2 * (N_odd (2 * k) (addCarryFn k) : Int) := by
    apply Int.eq_of_mul_eq_mul_left hpos; grind
  have h8k : (2 : Int) ^ (4 * (2 * k)) = 2 * (2 : Int) ^ (4 * k + 2) * (2 : Int) ^ (4 * k - 3) := by
    have h2 : (2 : Int) * (2 : Int) ^ (4 * k + 2) * (2 : Int) ^ (4 * k - 3) =
        (2 : Int) ^ 1 * (2 : Int) ^ (4 * k + 2) * (2 : Int) ^ (4 * k - 3) := by simp
    rw [h2, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have h43 : (2 : Int) ^ (4 * k + 3) = 2 * (2 : Int) ^ (4 * k + 2) := by
    have : 4 * k + 3 = (4 * k + 2) + 1 := by omega
    rw [this, Int.pow_succ]; grind
  rw [h8k, h43] at hcancel
  have hN_eq : (N_odd (2 * k) (addCarryFn k) : Int) =
      (2 : Int) ^ (4 * k + 2) * ((2 : Int) ^ (4 * k - 3) - (D_k : Int)) := by grind
  have hD_lt : D_k < 2 ^ (4 * k - 3) := by
    have : 15 * 2 ^ (k - 1) < 4 * 2 ^ (4 * k - 3) := by
      have hle : 2 ^ (k - 1) * 16 ≤ 2 ^ (4 * k - 3) := by
        have h16 : (16 : Nat) = 2 ^ 4 := rfl
        rw [h16, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  let q_odd : Nat := 2 ^ (4 * k - 3) - D_k
  have hq_odd : q_odd % 2 = 1 := by omega
  have hN_nat : N_odd (2 * k) (addCarryFn k) = 2 ^ (4 * k + 2) * q_odd := by
    apply Int.ofNat.inj
    change ((N_odd (2 * k) (addCarryFn k) : Nat) : Int) = ((2 ^ (4 * k + 2) * q_odd : Nat) : Int)
    rw [hN_eq, Int.natCast_mul, natCast_two_pow_ac]
    congr 1
    dsimp only [q_odd]
    rw [Int.ofNat_sub (by omega), natCast_two_pow_ac]
  exact ⟨D_k, hDodd, h5D, hpauli, q_odd, hq_odd, hN_nat⟩

-- ============================================================================
-- SECTION 5: CLIFFORD REDUCTION OF `addCarryFn k` TO IRREDUCIBLE `gFn k` (`2k - 1` QUBITS)
-- ============================================================================

/-- Linear bijection on `2*(k+1)` bits mapping `(z_lo, S, U)` (`z_lo < 2^(2k)`, `S, U < 2`)
    to `(z_lo, U, U ^^^ S)` (so `X = U`, `Y = U ^^^ S`, `X ^^^ Y = S`)! -/
def cnotSU (k w : Nat) : Nat :=
  let z_lo := w % 2 ^ (2 * k)
  let m := w / 2 ^ (2 * k)
  let S := m % 2
  let U := m / 2
  z_lo + 2 ^ (2 * k) * (U + 2 * (U ^^^ S))

def cnotSUInv (k w : Nat) : Nat :=
  let z_lo := w % 2 ^ (2 * k)
  let m := w / 2 ^ (2 * k)
  let X := m % 2
  let Y := m / 2
  z_lo + 2 ^ (2 * k) * ((X ^^^ Y) + 2 * X)

theorem cnotSU_props (k : Nat) :
    (∀ w, w < 2 ^ (2 * (k + 1)) → cnotSU k w < 2 ^ (2 * (k + 1))) ∧
    (∀ w, w < 2 ^ (2 * (k + 1)) → cnotSUInv k w < 2 ^ (2 * (k + 1))) ∧
    (∀ w, w < 2 ^ (2 * (k + 1)) → cnotSUInv k (cnotSU k w) = w) ∧
    (∀ w, w < 2 ^ (2 * (k + 1)) → cnotSU k (cnotSUInv k w) = w) ∧
    (∀ w1 w2, w1 < 2 ^ (2 * (k + 1)) → w2 < 2 ^ (2 * (k + 1)) →
      cnotSU k (w1 ^^^ w2) = cnotSU k w1 ^^^ cnotSU k w2) := by
  have hpow4 : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
    have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this, Nat.pow_add]
  have htb : ∀ w i, w < 2 ^ (2 * (k + 1)) →
      (cnotSU k w).testBit i =
        if i < 2 * k then w.testBit i
        else if i = 2 * k then w.testBit (2 * k + 1)
        else if i = 2 * k + 1 then (w.testBit (2 * k) != w.testBit (2 * k + 1))
        else false := by
    intro w i hw
    unfold cnotSU; dsimp only
    let z_lo := w % 2 ^ (2 * k)
    let m := w / 2 ^ (2 * k)
    have hz_lo : z_lo < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : m < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hw_eq : w = z_lo + 2 ^ (2 * k) * m := by dsimp only [z_lo, m]; have := Nat.div_add_mod w (2 ^ (2 * k)); omega
    change (z_lo + 2 ^ (2 * k) * (m / 2 + 2 * (m / 2 ^^^ m % 2))).testBit i = _
    rw [testBit_add_mul_two_pow hz_lo]
    by_cases h1 : i < 2 * k
    · simp only [h1, ↓reduceIte]; rw [hw_eq, testBit_add_mul_two_pow hz_lo]; simp [h1]
    · simp only [h1, ↓reduceIte]
      have hwb0 : w.testBit (2 * k) = m.testBit 0 := by
        rw [hw_eq, testBit_add_mul_two_pow hz_lo]; simp
      have hwb1 : w.testBit (2 * k + 1) = m.testBit 1 := by
        rw [hw_eq, testBit_add_mul_two_pow hz_lo]
        have : ¬ (2 * k + 1 < 2 * k) := by omega
        have hsub : 2 * k + 1 - 2 * k = 1 := by omega
        simp [this, hsub]
      rw [hwb0, hwb1]
      by_cases h2 : i = 2 * k
      · subst h2; simp only [Nat.sub_self, ↓reduceIte]
        rcases lt4_ac hm with hm' | hm' | hm' | hm' <;> rw [hm'] <;> decide
      · by_cases h3 : i = 2 * k + 1
        · subst h3; simp only [h2, ↓reduceIte]
          have hsub : 2 * k + 1 - 2 * k = 1 := by omega
          rw [hsub]
          rcases lt4_ac hm with hm' | hm' | hm' | hm' <;> rw [hm'] <;> decide
        · simp only [h2, h3, ↓reduceIte]
          have hge2 : 2 ≤ i - 2 * k := by omega
          have hlt4 : m / 2 + 2 * (m / 2 ^^^ m % 2) < 4 := by
            rcases lt4_ac hm with hm' | hm' | hm' | hm' <;> rw [hm'] <;> decide
          have : m / 2 + 2 * (m / 2 ^^^ m % 2) < 2 ^ (i - 2 * k) := by
            have h4 : 2 ^ 2 ≤ 2 ^ (i - 2 * k) := Nat.pow_le_pow_right (by omega) hge2
            omega
          exact Nat.testBit_lt_two_pow this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; unfold cnotSU; dsimp only
    have hz : w % 2 ^ (2 * k) < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : w / 2 ^ (2 * k) < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hlt4 : w / 2 ^ (2 * k) / 2 + 2 * (w / 2 ^ (2 * k) / 2 ^^^ w / 2 ^ (2 * k) % 2) < 4 := by
      rcases lt4_ac hm with h | h | h | h <;> rw [h] <;> decide
    have hmul : 2 ^ (2 * k) * (w / 2 ^ (2 * k) / 2 + 2 * (w / 2 ^ (2 * k) / 2 ^^^ w / 2 ^ (2 * k) % 2)) ≤ 2 ^ (2 * k) * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hpow4]; omega
  · intro w hw; unfold cnotSUInv; dsimp only
    have hz : w % 2 ^ (2 * k) < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : w / 2 ^ (2 * k) < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hlt4 : (w / 2 ^ (2 * k) % 2 ^^^ w / 2 ^ (2 * k) / 2) + 2 * (w / 2 ^ (2 * k) % 2) < 4 := by
      rcases lt4_ac hm with h | h | h | h <;> rw [h] <;> decide
    have hmul : 2 ^ (2 * k) * ((w / 2 ^ (2 * k) % 2 ^^^ w / 2 ^ (2 * k) / 2) + 2 * (w / 2 ^ (2 * k) % 2)) ≤ 2 ^ (2 * k) * 3 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hpow4]; omega
  · intro w hw; unfold cnotSUInv cnotSU; dsimp only
    have hz : w % 2 ^ (2 * k) < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : w / 2 ^ (2 * k) < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hmod : (w % 2 ^ (2 * k) + 2 ^ (2 * k) * (w / 2 ^ (2 * k) / 2 + 2 * (w / 2 ^ (2 * k) / 2 ^^^ w / 2 ^ (2 * k) % 2))) % 2 ^ (2 * k) = w % 2 ^ (2 * k) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    have hdiv : (w % 2 ^ (2 * k) + 2 ^ (2 * k) * (w / 2 ^ (2 * k) / 2 + 2 * (w / 2 ^ (2 * k) / 2 ^^^ w / 2 ^ (2 * k) % 2))) / 2 ^ (2 * k) =
        w / 2 ^ (2 * k) / 2 + 2 * (w / 2 ^ (2 * k) / 2 ^^^ w / 2 ^ (2 * k) % 2) := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, Nat.add_zero]
    rw [hmod, hdiv]
    have hm_back : ∀ m, m < 4 → ((m / 2 + 2 * (m / 2 ^^^ m % 2)) % 2 ^^^ (m / 2 + 2 * (m / 2 ^^^ m % 2)) / 2) +
        2 * ((m / 2 + 2 * (m / 2 ^^^ m % 2)) % 2) = m := by
      intro m hm'; rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [hm_back _ hm]; have := Nat.div_add_mod w (2 ^ (2 * k)); omega
  · intro w hw; unfold cnotSU cnotSUInv; dsimp only
    have hz : w % 2 ^ (2 * k) < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : w / 2 ^ (2 * k) < 4 := by rw [hpow4] at hw; exact Nat.div_lt_of_lt_mul (by omega)
    have hmod : (w % 2 ^ (2 * k) + 2 ^ (2 * k) * ((w / 2 ^ (2 * k) % 2 ^^^ w / 2 ^ (2 * k) / 2) + 2 * (w / 2 ^ (2 * k) % 2))) % 2 ^ (2 * k) = w % 2 ^ (2 * k) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    have hdiv : (w % 2 ^ (2 * k) + 2 ^ (2 * k) * ((w / 2 ^ (2 * k) % 2 ^^^ w / 2 ^ (2 * k) / 2) + 2 * (w / 2 ^ (2 * k) % 2))) / 2 ^ (2 * k) =
        (w / 2 ^ (2 * k) % 2 ^^^ w / 2 ^ (2 * k) / 2) + 2 * (w / 2 ^ (2 * k) % 2) := by
      rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, Nat.add_zero]
    rw [hmod, hdiv]
    have hm_back : ∀ m, m < 4 → (((m % 2 ^^^ m / 2) + 2 * (m % 2)) / 2) +
        2 * ((((m % 2 ^^^ m / 2) + 2 * (m % 2)) / 2) ^^^ (((m % 2 ^^^ m / 2) + 2 * (m % 2)) % 2)) = m := by
      intro m hm'; rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [hm_back _ hm]; have := Nat.div_add_mod w (2 ^ (2 * k)); omega
  · intro w1 w2 hw1 hw2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, htb _ i (Nat.xor_lt_two_pow hw1 hw2), htb w1 i hw1, htb w2 i hw2]
    split
    · rw [Nat.testBit_xor]
    · split
      · rw [Nat.testBit_xor]
      · split
        · simp only [Nat.testBit_xor]
          cases w1.testBit (2 * k) <;> cases w2.testBit (2 * k) <;>
          cases w1.testBit (2 * k + 1) <;> cases w2.testBit (2 * k + 1) <;> rfl
        · rfl

/-- Helper: `bit i x * bit j x` is always quadratic (`IsQuadratic`). -/
theorem isQuadratic_bit_mul (m i j : Nat) (hi : i < m) (hj : j < m) :
    IsQuadratic m (fun x => bit i x * bit j x) := by
  intro a ha
  refine ⟨bit i a * bit j a, (if bit j a = 1 then 2 ^ i else 0) ^^^ (if bit i a = 1 then 2 ^ j else 0), ?_, ?_⟩
  · apply Nat.xor_lt_two_pow
    · split; exact Nat.pow_lt_pow_right (by omega) hi; exact Nat.two_pow_pos m
    · split; exact Nat.pow_lt_pow_right (by omega) hj; exact Nat.two_pow_pos m
  · intro x hx
    have hdot_pow : ∀ p, p < m → dot2 m (2 ^ p) x = bit p x := by
      intro p hp
      rw [dot2_eq_sum_bits]
      have hterm : ∀ t, t < m → bit t (2 ^ p) * bit t x = if t = p then bit p x else 0 := by
        intro t _
        by_cases htp : t = p
        · subst htp; rw [bit_eq_div_mod, Nat.div_self (Nat.two_pow_pos _)]; simp
        · rw [bit_eq_div_mod]
          by_cases hlt : t < p
          · have hpow : 2 ^ p = 2 ^ t * (2 * 2 ^ (p - t - 1)) := by
              have h2 : 2 * 2 ^ (p - t - 1) = 2 ^ (p - t) := by
                have hpt : p - t = (p - t - 1) + 1 := by omega
                conv => rhs; rw [hpt]
                rw [Nat.pow_succ, Nat.mul_comm]
              rw [h2, ← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]
            simp [htp]
          · have hdiv0 : 2 ^ p / 2 ^ t = 0 := Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
            simp [hdiv0, htp]
      have hsum : sumNat m (fun t => bit t (2 ^ p) * bit t x) = bit p x := by
        rw [sumNat_congr hterm]
        have hsingle : ∀ n idx v, idx < n → sumNat n (fun t => if t = idx then v else 0) = v := by
          intro n idx v hidx
          induction n with
          | zero => omega
          | succ s ih =>
            change sumNat s (fun t => if t = idx then v else 0) + (if s = idx then v else 0) = v
            by_cases hsi : s = idx
            · subst hsi
              have hz : sumNat s (fun t => if t = s then v else 0) = 0 := by
                have h0 : sumNat s (fun t => if t = s then v else 0) = sumNat s (fun _ => 0) :=
                  sumNat_congr (fun t ht => by simp [show t ≠ s by omega])
                have hsz : ∀ u, sumNat u (fun _ => 0) = 0 := fun u => by
                  induction u with | zero => rfl | succ q ihq => change sumNat q _ + 0 = 0; omega
                rw [h0, hsz]
              simp [hz]
            · simp only [hsi, ↓reduceIte, Nat.add_zero]; exact ih (by omega)
        exact hsingle m p (bit p x) hp
      rw [hsum, Nat.mod_eq_of_lt (bit_lt2 p x)]
    have hdot_xor : dot2 m ((if bit j a = 1 then 2 ^ i else 0) ^^^ (if bit i a = 1 then 2 ^ j else 0)) x =
        (bit j a * bit i x + bit i a * bit j x) % 2 := by
      have h1 : dot2 m ((if bit j a = 1 then 2 ^ i else 0) ^^^ (if bit i a = 1 then 2 ^ j else 0)) x =
          (dot2 m (if bit j a = 1 then 2 ^ i else 0) x + dot2 m (if bit i a = 1 then 2 ^ j else 0) x) % 2 := by
        rw [dot2_comm, dot2_xor_right, dot2_comm m x, dot2_comm m x]
      rw [h1]
      have ha1 : dot2 m (if bit j a = 1 then 2 ^ i else 0) x = bit j a * bit i x := by
        rcases (by have := bit_lt2 j a; omega : bit j a = 0 ∨ bit j a = 1) with h | h <;>
          simp [h, dot2_zero_left, hdot_pow i hi]
      have ha2 : dot2 m (if bit i a = 1 then 2 ^ j else 0) x = bit i a * bit j x := by
        rcases (by have := bit_lt2 i a; omega : bit i a = 0 ∨ bit i a = 1) with h | h <;>
          simp [h, dot2_zero_left, hdot_pow j hj]
      rw [ha1, ha2]
    rw [hdot_xor]
    have hbi : bit i (x ^^^ a) = (bit i x + bit i a) % 2 := by
      have hbt : ∀ t z, bit t z = if z.testBit t then 1 else 0 := fun t z => by
        rw [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
        rcases (by have := Nat.mod_lt (z / 2 ^ t) (by decide : 0 < 2); omega : (z / 2 ^ t) % 2 = 0 ∨ (z / 2 ^ t) % 2 = 1) with h | h <;> simp [h]
      rw [hbt i (x ^^^ a), hbt i x, hbt i a, Nat.testBit_xor]
      cases x.testBit i <;> cases a.testBit i <;> decide
    have hbj : bit j (x ^^^ a) = (bit j x + bit j a) % 2 := by
      have hbt : ∀ t z, bit t z = if z.testBit t then 1 else 0 := fun t z => by
        rw [bit_eq_div_mod, Nat.testBit_eq_decide_div_mod_eq]
        rcases (by have := Nat.mod_lt (z / 2 ^ t) (by decide : 0 < 2); omega : (z / 2 ^ t) % 2 = 0 ∨ (z / 2 ^ t) % 2 = 1) with h | h <;> simp [h]
      rw [hbt j (x ^^^ a), hbt j x, hbt j a, Nat.testBit_xor]
      cases x.testBit j <;> cases a.testBit j <;> decide
    dsimp only
    rw [hbi, hbj]
    have h1 := bit_lt2 i x; have h2 := bit_lt2 j x; have h3 := bit_lt2 i a; have h4 := bit_lt2 j a
    rcases (by omega : bit i x = 0 ∨ bit i x = 1) with hi1 | hi1 <;>
    rcases (by omega : bit j x = 0 ∨ bit j x = 1) with hj1 | hj1 <;>
    rcases (by omega : bit i a = 0 ∨ bit i a = 1) with hi2 | hi2 <;>
    rcases (by omega : bit j a = 0 ∨ bit j a = 1) with hj2 | hj2 <;>
    simp [hi1, hj1, hi2, hj2]

/-- **IRREDUCIBLE `(2k - 1)`-QUBIT ADDITION CARRY REDUCTION (`ALL k ≥ 1`)**:
    `pauli4Sum (2 * k) (addCarryFn k) = 32 * pauli4Sum (2 * k - 1) (gFn k)`. -/
theorem pauli4Sum_addCarryFn_eq_32_gFn (k : Nat) (hk : k ≥ 1) :
    pauli4Sum (2 * k) (addCarryFn k) = 32 * pauli4Sum (2 * k - 1) (gFn k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [h1]
  have hp := packMSB_props n
  have hc := cnotSU_props n
  -- Step 1: Apply `unpackMSB n` then `cnotSU n`!
  rw [← pauli4Sum_affine_bij (2 * (n + 1)) (unpackMSB n) (packMSB n) 0 (Nat.two_pow_pos _)
        hp.2.1 hp.1 hp.2.2.2.1 hp.2.2.1 hp.2.2.2.2]
  simp only [Nat.xor_zero]
  rw [← pauli4Sum_affine_bij (2 * (n + 1)) (cnotSU n) (cnotSUInv n) 0 (Nat.two_pow_pos _)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2]
  simp only [Nat.xor_zero]
  -- Step 2: Show pointwise `addCarryFn (n+1) (unpackMSB n (cnotSU n w)) % 2 = (gFn (n+1) (w % 2^(2n+1)) + bit (2n+1) w + bit (2n) w * bit (2n+1) w) % 2`!
  have hpow4 : 2 ^ (2 * (n + 1)) = 2 ^ (2 * n) * 4 := by
    have : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [this, Nat.pow_add]
  have hpt : ∀ w, w < 2 ^ (2 * (n + 1)) →
      addCarryFn (n + 1) (unpackMSB n (cnotSU n w)) % 2 =
      (gFn (n + 1) (w % 2 ^ (2 * n + 1)) + (bit (2 * n + 1) w + bit (2 * n) w * bit (2 * n + 1) w)) % 2 := by
    intro w hw
    let z_lo := w % 2 ^ (2 * n)
    let m := w / 2 ^ (2 * n)
    have hz_lo : z_lo < 2 ^ (2 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hm : m < 4 := Nat.div_lt_of_lt_mul (by rw [← hpow4]; exact hw)
    have hS : bit (2 * n) w = m % 2 := by rw [bit_eq_div_mod]
    have hU : bit (2 * n + 1) w = m / 2 := by
      rw [bit_eq_div_mod, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have : m / 2 < 2 := by omega
      exact Nat.mod_eq_of_lt this
    have hmod2n1 : w % 2 ^ (2 * n + 1) = z_lo + 2 ^ (2 * n) * (m % 2) := by
      have hw_eq : w = z_lo + 2 ^ (2 * n) * m := by dsimp only [z_lo, m]; have := Nat.div_add_mod w (2 ^ (2 * n)); omega
      have h2n1 : 2 ^ (2 * n + 1) = 2 ^ (2 * n) * 2 := by rw [Nat.pow_succ]
      have hlt : z_lo + 2 ^ (2 * n) * (m % 2) < 2 ^ (2 * n + 1) := by
        rw [h2n1]; rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;> rw [h] <;> omega
      have hw2 : w = 2 ^ (2 * n + 1) * (m / 2) + (z_lo + 2 ^ (2 * n) * (m % 2)) := by
        rw [h2n1]; have : m = 2 * (m / 2) + m % 2 := by omega
        calc w = z_lo + 2 ^ (2 * n) * (2 * (m / 2) + m % 2) := by rw [← this, hw_eq]
          _ = 2 ^ (2 * n) * 2 * (m / 2) + (z_lo + 2 ^ (2 * n) * (m % 2)) := by grind
      rw [hw2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hg_eq : gFn (n + 1) (w % 2 ^ (2 * n + 1)) = (m % 2) * addCarryFn n z_lo := by
      unfold gFn; simp only [Nat.add_sub_cancel, hmod2n1]
      rw [Nat.add_comm z_lo, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hz_lo, Nat.add_zero,
          Nat.add_comm (2 ^ (2 * n) * (m % 2)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz_lo]
    rw [hg_eq, hS, hU]
    have hcnot : cnotSU n w = z_lo + 2 ^ (2 * n) * (m / 2 + 2 * (m / 2 ^^^ m % 2)) := rfl
    have hm' : m / 2 + 2 * (m / 2 ^^^ m % 2) < 4 := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with h | h | h | h <;> rw [h] <;> decide
    have hsgn := addCarryFn_unpackMSB_sign n z_lo (m / 2 + 2 * (m / 2 ^^^ m % 2)) hz_lo hm'
    rw [← hcnot] at hsgn
    have hbit_eq : ∀ a b : Nat, signBit a = signBit b → a % 2 = b % 2 := by
      intro a b hab
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
      rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
      simp [signBit, ha, hb] at hab ⊢
    apply hbit_eq
    rw [hsgn]
    have hclt : addCarryFn n z_lo = 0 ∨ addCarryFn n z_lo = 1 := by unfold addCarryFn; split <;> simp
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with hm' | hm' | hm' | hm' <;>
    rcases hclt with hc' | hc' <;>
    simp [hm', hc', msbSign, signBit]
  rw [pauli4Sum_congr hpt]
  have hq : IsQuadratic (2 * (n + 1)) (fun w => bit (2 * n + 1) w + bit (2 * n) w * bit (2 * n + 1) w) :=
    isQuadratic_add (2 * (n + 1)) _ _
      (isQuadratic_bit (2 * (n + 1)) (2 * n + 1) (by omega))
      (isQuadratic_bit_mul (2 * (n + 1)) (2 * n) (2 * n + 1) (by omega) (by omega))
  rw [pauli4Sum_add_quadratic (2 * (n + 1)) _ _ hq]
  have h2n2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2n2, pauli4Sum_add_dummy (2 * n + 1) (gFn (n + 1))]

end MultiplicationMagic
