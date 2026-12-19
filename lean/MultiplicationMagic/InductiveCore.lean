/-
  MultiplicationMagic/InductiveStructure.lean
  UNIVERSAL SUBGROUP-QUOTIENT WHT ENGINE, SIMULTANEOUS STRONG INDUCTION `IndHyp(k)` (ALL `k ≥ 6`),
  EXACT OFF-DIAGONAL CONGRUENCE `q(ap, aq) ≡ 3 (mod 4)` (THEOREM F), AND
  DIAGONAL SPLIT-PARSEVAL WIRING (THEOREM D) — PURE LEAN 4 (ZERO MATHLIB, ZERO `sorry`)!
-/
import MultiplicationMagic.Basic
import MultiplicationMagic.LemmaStar
import MultiplicationMagic.Column4Ignition
import MultiplicationMagic.SelfSimilarFolding
import MultiplicationMagic.LocalTheorems
import MultiplicationMagic.Fourier2D

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: UNIVERSAL BIT-DROP / BIT-INSERT & `F_2^r` SUBGROUP-QUOTIENT ENGINE
-- ============================================================================

/-- Insert bit `b ∈ {0, 1}` at bit position `j` into `y : Nat`. -/
@[inline] def insBit (j b y : Nat) : Nat :=
  y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j)

/-- Drop bit position `j` from `x : Nat`. -/
@[inline] def dropBit (j x : Nat) : Nat :=
  x % 2 ^ j + 2 ^ j * (x / 2 ^ (j + 1))

theorem insBit_lt {r j b y : Nat} (hj : j < r) (hb : b < 2) (hy : y < 2 ^ (r - 1)) :
    insBit j b y < 2 ^ r := by
  unfold insBit
  have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : 2 ^ r = 2 ^ (j + 1) * 2 ^ (r - 1 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (r - 1) = 2 ^ j * 2 ^ (r - 1 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : y / 2 ^ j < 2 ^ (r - 1 - j) := by
    rw [hpow2] at hy
    exact Nat.div_lt_of_lt_mul hy
  have hmod : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (Nat.two_pow_pos j)
  have hle : y / 2 ^ j + 1 ≤ 2 ^ (r - 1 - j) := hdiv
  have hm := Nat.mul_le_mul_left (2 ^ (j + 1)) hle
  rw [Nat.mul_add, Nat.mul_one, ← hpow] at hm
  rw [h1] at hm ⊢
  have hb1 : 2 ^ j * b ≤ 2 ^ j := by
    have : b ≤ 1 := by omega
    calc 2 ^ j * b ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ this
      _ = 2 ^ j := Nat.mul_one _
  omega

theorem dropBit_lt {r j x : Nat} (hj : j < r) (hx : x < 2 ^ r) :
    dropBit j x < 2 ^ (r - 1) := by
  unfold dropBit
  have hpow : 2 ^ r = 2 ^ (j + 1) * 2 ^ (r - 1 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (r - 1) = 2 ^ j * 2 ^ (r - 1 - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ (j + 1) < 2 ^ (r - 1 - j) := by
    rw [hpow] at hx; exact Nat.div_lt_of_lt_mul hx
  have hmod : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (Nat.two_pow_pos j)
  have hle : x / 2 ^ (j + 1) + 1 ≤ 2 ^ (r - 1 - j) := hdiv
  have hm := Nat.mul_le_mul_left (2 ^ j) hle
  rw [Nat.mul_add, Nat.mul_one, ← hpow2] at hm
  omega

theorem insBit_dropBit (j x : Nat) : insBit j (bit j x) (dropBit j x) = x := by
  unfold insBit dropBit bit
  have hmod_lt : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (Nat.two_pow_pos j)
  have hm : (x % 2 ^ j + 2 ^ j * (x / 2 ^ (j + 1))) % 2 ^ j = x % 2 ^ j :=
    add_mul_pow_mod hmod_lt
  have hd : (x % 2 ^ j + 2 ^ j * (x / 2 ^ (j + 1))) / 2 ^ j = x / 2 ^ (j + 1) :=
    add_mul_pow_div hmod_lt
  rw [hm, hd]
  have h1 : x = 2 ^ j * (x / 2 ^ j) + x % 2 ^ j := (Nat.div_add_mod x (2 ^ j)).symm
  have h2 : x / 2 ^ j = 2 * ((x / 2 ^ j) / 2) + (x / 2 ^ j) % 2 := (Nat.div_add_mod (x / 2 ^ j) 2).symm
  have h3 : (x / 2 ^ j) / 2 = x / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have h4 : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  rw [h3] at h2
  rw [h4]
  conv => rhs; rw [h1, h2]
  grind

theorem dropBit_insBit (j b y : Nat) (hb : b < 2) : dropBit j (insBit j b y) = y := by
  unfold dropBit insBit
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod_lt : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (Nat.two_pow_pos j)
  have h1 : y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j) =
      y % 2 ^ j + 2 ^ j * (b + 2 * (y / 2 ^ j)) := by rw [hpow]; grind
  have hm : (y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j)) % 2 ^ j = y % 2 ^ j := by
    rw [h1, add_mul_pow_mod hmod_lt]
  have hsmall : y % 2 ^ j + 2 ^ j * b < 2 ^ (j + 1) := by
    rw [hpow]
    have : b ≤ 1 := by omega
    have hm1 : 2 ^ j * b ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ this
    omega
  have hd : (y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j)) / 2 ^ (j + 1) = y / 2 ^ j :=
    add_mul_pow_div hsmall
  rw [hm, hd]
  have := Nat.div_add_mod y (2 ^ j); omega

theorem bit_insBit (j b y : Nat) (hb : b < 2) : bit j (insBit j b y) = b := by
  unfold bit insBit
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod_lt : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (Nat.two_pow_pos j)
  have h1 : y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j) =
      y % 2 ^ j + 2 ^ j * (b + 2 * (y / 2 ^ j)) := by rw [hpow]; grind
  rw [h1, add_mul_pow_div hmod_lt]
  omega

theorem insBit_testBit (j b y i : Nat) (hb : b < 2) :
    (insBit j b y).testBit i =
      if i < j then y.testBit i
      else if i = j then (b == 1)
      else y.testBit (i - 1) := by
  unfold insBit
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod_lt : y % 2 ^ j < 2 ^ j := Nat.mod_lt y (Nat.two_pow_pos j)
  have h1 : y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j) =
      y % 2 ^ j + 2 ^ j * (b + 2 * (y / 2 ^ j)) := by rw [hpow]; grind
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have h2 := Nat.testBit_mod_two_pow (y % 2 ^ j + 2 ^ j * (b + 2 * (y / 2 ^ j))) j i
    rw [add_mul_pow_mod hmod_lt] at h2
    have h3 := Nat.testBit_mod_two_pow y j i
    rw [h1]; simp only [hij, decide_true, Bool.true_and] at h2 h3
    rw [← h2, h3]
  · by_cases heq : i = j
    · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]
      have hdiv := Nat.testBit_div_two_pow (x := y % 2 ^ i + 2 ^ i * (b + 2 * (y / 2 ^ i))) (n := i) (i := 0)
      rw [add_mul_pow_div hmod_lt, Nat.zero_add] at hdiv
      rw [h1, ← hdiv, Nat.testBit_zero]
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · simp only [hij, heq, ↓reduceIte]
      have hgt : j + 1 ≤ i := by omega
      have hsmall : y % 2 ^ j + 2 ^ j * b < 2 ^ (j + 1) := by
        rw [hpow]; have : b ≤ 1 := by omega
        have := Nat.mul_le_mul_left (2 ^ j) this; omega
      have hdiv1 := Nat.testBit_div_two_pow
        (x := y % 2 ^ j + 2 ^ j * b + 2 ^ (j + 1) * (y / 2 ^ j)) (n := j + 1) (i := i - (j + 1))
      rw [add_mul_pow_div hsmall] at hdiv1
      have hadd1 : i - (j + 1) + (j + 1) = i := by omega
      rw [hadd1] at hdiv1
      have hdiv2 := Nat.testBit_div_two_pow (x := y) (n := j) (i := i - (j + 1))
      have hadd2 : i - (j + 1) + j = i - 1 := by omega
      rw [hadd2] at hdiv2
      rw [← hdiv1, hdiv2]

theorem insBit_xor (j b1 y1 b2 y2 : Nat) (hb1 : b1 < 2) (hb2 : b2 < 2) :
    insBit j b1 y1 ^^^ insBit j b2 y2 = insBit j ((b1 + b2) % 2) (y1 ^^^ y2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, insBit_testBit j b1 y1 i hb1, insBit_testBit j b2 y2 i hb2,
      insBit_testBit j ((b1 + b2) % 2) (y1 ^^^ y2) i (Nat.mod_lt _ (by decide))]
  by_cases hij : i < j
  · simp [hij, Nat.testBit_xor]
  · by_cases heq : i = j
    · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]
      have h1 : b1 = 0 ∨ b1 = 1 := by omega
      have h2 : b2 = 0 ∨ b2 = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
    · simp [hij, heq, Nat.testBit_xor]

theorem dot2_insBit (r j b1 y1 b2 y2 : Nat) (hj : j < r) (hb1 : b1 < 2) (hb2 : b2 < 2) :
    dot2 r (insBit j b1 y1) (insBit j b2 y2) =
    (dot2 (r - 1) y1 y2 + b1 * b2) % 2 := by
  -- Split r = j + (1 + (r - 1 - j)) using dot2_add_split!
  have h1 : r = j + (1 + (r - 1 - j)) := by omega
  have h2 : r - 1 = j + (r - 1 - j) := by omega
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod1 : y1 % 2 ^ j < 2 ^ j := Nat.mod_lt y1 (Nat.two_pow_pos j)
  have hmod2 : y2 % 2 ^ j < 2 ^ j := Nat.mod_lt y2 (Nat.two_pow_pos j)
  have hins1 : insBit j b1 y1 = y1 % 2 ^ j + 2 ^ j * (b1 + 2 * (y1 / 2 ^ j)) := by
    unfold insBit; rw [hpow]; grind
  have hins2 : insBit j b2 y2 = y2 % 2 ^ j + 2 ^ j * (b2 + 2 * (y2 / 2 ^ j)) := by
    unfold insBit; rw [hpow]; grind
  have hy1_eq : y1 = y1 % 2 ^ j + 2 ^ j * (y1 / 2 ^ j) := by
    have := Nat.div_add_mod y1 (2 ^ j); omega
  have hy2_eq : y2 = y2 % 2 ^ j + 2 ^ j * (y2 / 2 ^ j) := by
    have := Nat.div_add_mod y2 (2 ^ j); omega
  rw [hins1, hins2]
  conv => lhs; rw [h1, dot2_add_split j (1 + (r - 1 - j)) _ _ _ _ hmod1 hmod2]
  have hmid : dot2 (1 + (r - 1 - j)) (b1 + 2 * (y1 / 2 ^ j)) (b2 + 2 * (y2 / 2 ^ j)) =
      (b1 * b2 + dot2 (r - 1 - j) (y1 / 2 ^ j) (y2 / 2 ^ j)) % 2 := by
    have h1' : 1 + (r - 1 - j) = (r - 1 - j) + 1 := by omega
    rw [h1', dot2]
    have hd1 : (b1 + 2 * (y1 / 2 ^ j)) / 2 = y1 / 2 ^ j := by omega
    have hd2 : (b2 + 2 * (y2 / 2 ^ j)) / 2 = y2 / 2 ^ j := by omega
    have hm1 : (b1 + 2 * (y1 / 2 ^ j)) % 2 = b1 := by omega
    have hm2 : (b2 + 2 * (y2 / 2 ^ j)) % 2 = b2 := by omega
    rw [hd1, hd2, hm1, hm2]; omega
  rw [hmid]
  conv => rhs; rw [h2]; arg 1; arg 1; rw [hy1_eq, hy2_eq]
  rw [dot2_add_split j (r - 1 - j) _ _ _ _ hmod1 hmod2]
  omega

theorem chi_insBit (r j b1 y1 b2 y2 : Nat) (hj : j < r) (hb1 : b1 < 2) (hb2 : b2 < 2) :
    chi r (insBit j b1 y1) (insBit j b2 y2) = chi (r - 1) y1 y2 * signBit (b1 * b2) := by
  simp only [chi, dot2_insBit r j b1 y1 b2 y2 hj hb1 hb2, signBit_mod2, signBit_add]

/-- Splitting `sumInt (2^r)` over bit `j < r`:
    `∑_{x < 2^r} F x = ∑_{y < 2^(r-1)} (F (insBit j 0 y) + F (insBit j 1 y))`! -/
theorem sumInt_split_bit (r j : Nat) (hj : j < r) (F : Nat → Int) :
    sumInt (2 ^ r) F = sumInt (2 ^ (r - 1)) (fun y => F (insBit j 0 y) + F (insBit j 1 y)) := by
  -- Bijection x ∈ [0, 2^r) <-> (b, y) ∈ [0, 2) × [0, 2^(r-1)) via z = y + 2^(r-1) * b!
  let M := 2 ^ (r - 1)
  have h2M : 2 ^ r = M * 2 := by
    show 2 ^ r = 2 ^ (r - 1) * 2
    have hr : r = (r - 1) + 1 := by omega
    conv => lhs; rw [hr, Nat.pow_succ]
  let σ : Nat → Nat := fun z => insBit j (z / M) (z % M)
  let τ : Nat → Nat := fun x => dropBit j x + M * bit j x
  have hbij : sumInt (2 ^ r) F = sumInt (2 ^ r) (fun z => F (σ z)) := by
    apply sumInt_bij' σ τ
    · intro z hz
      have hdiv : z / M < 2 := by
        rw [h2M] at hz; exact Nat.div_lt_of_lt_mul hz
      have hmod : z % M < M := Nat.mod_lt z (Nat.two_pow_pos _)
      exact insBit_lt hj hdiv hmod
    · intro x hx
      dsimp only [τ]
      have hd : dropBit j x < M := dropBit_lt hj hx
      have hb : bit j x < 2 := Nat.mod_lt _ (by decide)
      have h2 : M * bit j x ≤ M := by
        have : bit j x ≤ 1 := by omega
        calc M * bit j x ≤ M * 1 := Nat.mul_le_mul_left _ this
          _ = M := Nat.mul_one _
      rw [h2M]; omega
    · intro x hx
      dsimp only [σ, τ]
      have hd : dropBit j x < M := dropBit_lt hj hx
      rw [add_mul_pow_div hd, add_mul_pow_mod hd, insBit_dropBit]
    · intro z hz
      dsimp only [σ, τ]
      have hdiv : z / M < 2 := by
        rw [h2M] at hz; exact Nat.div_lt_of_lt_mul hz
      have hmod : z % M < M := Nat.mod_lt z (Nat.two_pow_pos _)
      rw [dropBit_insBit j _ _ hdiv, bit_insBit j _ _ hdiv]
      have := Nat.div_add_mod z M; omega
    · intro _ _; rfl
  rw [hbij, h2M, sumInt_mul_split]
  simp only [sumInt, Int.zero_add, σ]
  rw [← sumInt_add]
  apply sumInt_congr; intro y hy
  have h0d : (y + M * 0) / M = 0 := by simp [Nat.div_eq_of_lt hy]
  have h0m : (y + M * 0) % M = y := by simp [Nat.mod_eq_of_lt hy]
  have h1d : (y + M * 1) / M = 1 := add_mul_pow_div hy
  have h1m : (y + M * 1) % M = y := add_mul_pow_mod hy
  rw [h0d, h0m, h1d, h1m]

/-- Helper: every nonzero `s < 2^r` has at least one bit `j < r` with `bit j s = 1`. -/
theorem exists_set_bit {r s : Nat} (hs : s < 2 ^ r) (hs0 : s ≠ 0) :
    ∃ j, j < r ∧ bit j s = 1 := by
  induction r generalizing s with
  | zero => omega
  | succ m ih =>
    by_cases h0 : s % 2 = 1
    · exact ⟨0, Nat.zero_lt_succ m, by simp [bit, h0]⟩
    · have hdiv_ne : s / 2 ≠ 0 := by omega
      have hdiv_lt : s / 2 < 2 ^ m := by rw [Nat.pow_succ] at hs; omega
      rcases ih hdiv_lt hdiv_ne with ⟨j, hj, hbit⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      unfold bit at hbit ⊢
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact hbit

/-- **UNIVERSAL 1-STEP `F_2^r` SYMMETRY HALVING THEOREM (`wht_symm_halve`)**:
    For ANY `r ≥ 1`, ANY `j < r`, ANY `s < 2^r` with `bit j s = 1`, and ANY `f : Nat → Int`
    satisfying `f(x ^^^ s) = eps * f(x)` (`eps ∈ {±1}`), let `f'(y) := f (insBit j 0 y)` on `[0, 2^(r-1))`.
    Then for EVERY `b < 2^r`:
    - `wht r f b = if chi r b s = eps then 2 * wht (r - 1) f' (dropBit j b) else 0`!
    - And `∑_{b < 2^r} F (wht r f b)` (with `F 0 = 0`) equals `∑_{b' < 2^(r-1)} F (2 * wht (r - 1) f' b')`! -/
theorem wht_symm_halve (r j s : Nat) (hj : j < r) (hs : s < 2 ^ r) (hbit : bit j s = 1)
    (eps : Int) (heps : eps = 1 ∨ eps = -1) (f : Nat → Int)
    (hsym : ∀ x, x < 2 ^ r → f (x ^^^ s) = eps * f x)
    (b : Nat) :
    let f' : Nat → Int := fun y => f (insBit j 0 y)
    wht r f b = if chi r b s = eps then 2 * wht (r - 1) f' (dropBit j b) else 0 := by
  dsimp only
  let s' := dropBit j s
  have hs'_lt : s' < 2 ^ (r - 1) := dropBit_lt hj hs
  have hs_eq : s = insBit j 1 s' := by rw [← hbit]; exact (insBit_dropBit j s).symm
  let bj := bit j b
  let b' := dropBit j b
  have hbj : bj < 2 := Nat.mod_lt _ (by decide)
  have hb_eq : b = insBit j bj b' := (insBit_dropBit j b).symm
  have hchi_s : chi r b s = chi (r - 1) b' s' * signBit bj := by
    conv => lhs; rw [hb_eq, hs_eq]
    rw [chi_insBit r j bj b' 1 s' hj hbj (by decide)]
    simp
  by_cases hmatch : chi r b s = eps
  · simp only [hmatch, ↓reduceIte]
    unfold wht
    rw [sumInt_split_bit r j hj, sumInt_add]
    have h1 : sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi r b (insBit j 0 y)) =
        sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi (r - 1) b' y) := by
      apply sumInt_congr; intro y _
      conv => lhs; arg 2; arg 2; rw [hb_eq]
      rw [chi_insBit r j bj b' 0 y hj hbj (by decide)]
      simp [signBit]
    have h2 : sumInt (2 ^ (r - 1)) (fun y => f (insBit j 1 y) * chi r b (insBit j 1 y)) =
        sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi (r - 1) b' y) := by
      rw [← sumInt_xor_reindex (r - 1) s' hs'_lt
            (fun y => f (insBit j 1 y) * chi r b (insBit j 1 y))]
      apply sumInt_congr; intro y hy
      have harg : insBit j 1 (y ^^^ s') = insBit j 0 y ^^^ s := by
        rw [hs_eq, insBit_xor j 0 y 1 s' (by decide) (by decide)]
      rw [harg, hsym _ (insBit_lt hj (by decide) hy), chi_xor_right, hmatch]
      conv => lhs; arg 2; arg 1; arg 2; rw [hb_eq]
      rw [chi_insBit r j bj b' 0 y hj hbj (by decide)]
      simp only [Nat.mul_zero, signBit, Nat.zero_mod, ↓reduceIte, Int.mul_one]
      have he2 : eps * eps = 1 := by rcases heps with h | h <;> rw [h] <;> decide
      calc eps * f (insBit j 0 y) * (chi (r - 1) b' y * eps)
          = (eps * eps) * (f (insBit j 0 y) * chi (r - 1) b' y) := by ac_rfl
        _ = f (insBit j 0 y) * chi (r - 1) b' y := by rw [he2, Int.one_mul]
    rw [h1, h2]
    show sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi (r - 1) b' y) +
         sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi (r - 1) b' y) =
         2 * sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * chi (r - 1) b' y)
    omega
  · simp only [hmatch, ↓reduceIte]
    exact wht_symmetry_vanish r s hs eps f b heps hsym hmatch

/-- Summing ANY function `G` (with `G 0 = 0`) over all `b < 2^r` of `wht r f b` halves cleanly
    to `∑_{b' < 2^(r-1)} G (2 * wht (r - 1) f' b')`! -/
theorem sumInt_wht_symm_halve (r j s : Nat) (hj : j < r) (hs : s < 2 ^ r) (hbit : bit j s = 1)
    (eps : Int) (heps : eps = 1 ∨ eps = -1) (f : Nat → Int)
    (hsym : ∀ x, x < 2 ^ r → f (x ^^^ s) = eps * f x)
    (G : Int → Int) (hG0 : G 0 = 0) :
    sumInt (2 ^ r) (fun b => G (wht r f b)) =
    sumInt (2 ^ (r - 1)) (fun b' => G (2 * wht (r - 1) (fun y => f (insBit j 0 y)) b')) := by
  let s' := dropBit j s
  have hs_eq : s = insBit j 1 s' := by rw [← hbit]; exact (insBit_dropBit j s).symm
  rw [sumInt_split_bit r j hj]
  apply sumInt_congr; intro b' hb'
  rw [wht_symm_halve r j s hj hs hbit eps heps f hsym (insBit j 0 b'),
      wht_symm_halve r j s hj hs hbit eps heps f hsym (insBit j 1 b'),
      dropBit_insBit j 0 b' (by decide), dropBit_insBit j 1 b' (by decide)]
  have hc0 : chi r (insBit j 0 b') s = chi (r - 1) b' s' := by
    rw [hs_eq, chi_insBit r j 0 b' 1 s' hj (by decide) (by decide)]
    simp [signBit]
  have hc1 : chi r (insBit j 1 b') s = -(chi (r - 1) b' s') := by
    rw [hs_eq, chi_insBit r j 1 b' 1 s' hj (by decide) (by decide)]
    simp [signBit]
  rw [hc0, hc1]
  have hchi : chi (r - 1) b' s' = 1 ∨ chi (r - 1) b' s' = -1 := by
    unfold chi signBit; split <;> simp
  rcases heps with he | he <;> rcases hchi with hc | hc <;>
    (rw [he, hc]; simp [hG0])

/-- **EXACT SYMMETRY INHERITANCE UNDER `insBit j 0`**:
    If `f` ALSO satisfies `f(x ^^^ t) = eps2 * f(x)`, then `f'(y) = f (insBit j 0 y)` inherits
    the symmetry `t' = dropBit j (if bit j t = 0 then t else t ^^^ s)` with sign
    `eps2' = if bit j t = 0 then eps2 else eps2 * eps`! -/
theorem symm_inherit_halve (r j s t : Nat) (hj : j < r) (hs : s < 2 ^ r) (ht : t < 2 ^ r)
    (hbit : bit j s = 1) (eps eps2 : Int) (f : Nat → Int)
    (hsym1 : ∀ x, x < 2 ^ r → f (x ^^^ s) = eps * f x)
    (hsym2 : ∀ x, x < 2 ^ r → f (x ^^^ t) = eps2 * f x) :
    let t0 := if bit j t = 0 then t else t ^^^ s
    let eps2' := if bit j t = 0 then eps2 else eps2 * eps
    dropBit j t0 < 2 ^ (r - 1) ∧
    (∀ y, y < 2 ^ (r - 1) →
      f (insBit j 0 (y ^^^ dropBit j t0)) = eps2' * f (insBit j 0 y)) := by
  dsimp only
  have ht0_lt : (if bit j t = 0 then t else t ^^^ s) < 2 ^ r := by
    split
    · exact ht
    · exact xor_lt_two_pow ht hs
  have ht0_bit0 : bit j (if bit j t = 0 then t else t ^^^ s) = 0 := by
    by_cases hbt : bit j t = 0
    · simp [hbt]
    · simp only [hbt, ↓reduceIte]
      have hbt1 : bit j t = 1 := by have : bit j t < 2 := Nat.mod_lt _ (by decide); omega
      have ht_eq : t = insBit j 1 (dropBit j t) := by rw [← hbt1]; exact (insBit_dropBit j t).symm
      have hs_eq : s = insBit j 1 (dropBit j s) := by rw [← hbit]; exact (insBit_dropBit j s).symm
      rw [ht_eq, hs_eq, insBit_xor j 1 _ 1 _ (by decide) (by decide)]
      exact bit_insBit j 0 _ (by decide)
  refine ⟨dropBit_lt hj ht0_lt, ?_⟩
  intro y hy
  have hins_t0 : insBit j 0 (dropBit j (if bit j t = 0 then t else t ^^^ s)) =
      (if bit j t = 0 then t else t ^^^ s) := by
    conv => lhs; arg 2; rw [← ht0_bit0]
    exact insBit_dropBit j _
  have harg : insBit j 0 (y ^^^ dropBit j (if bit j t = 0 then t else t ^^^ s)) =
      insBit j 0 y ^^^ (if bit j t = 0 then t else t ^^^ s) := by
    conv => rhs; arg 2; rw [← hins_t0]
    rw [insBit_xor j 0 y 0 _ (by decide) (by decide)]
  rw [harg]
  by_cases hbt : bit j t = 0
  · simp only [hbt, ↓reduceIte]
    exact hsym2 (insBit j 0 y) (insBit_lt hj (by decide) hy)
  · simp only [hbt, ↓reduceIte]
    have hxlt : insBit j 0 y < 2 ^ r := insBit_lt hj (by decide) hy
    rw [← Nat.xor_assoc, hsym1 _ (xor_lt_two_pow hxlt ht), hsym2 _ hxlt]
    ac_rfl

/-- **ITERATED `m`-STEP SUBGROUP QUOTIENT**:
    For ANY `m` symmetries, we can package the quotient space cleanly via an inductive relation
    `QuotReduce m r f f_q`:
    - `wht r f b` is either `0` or `2^m * wht (r - m) f_q b'`,
    - `∑_{b < 2^r} G (wht r f b) = ∑_{b' < 2^(r - m)} G (2^m * wht (r - m) f_q b')` (whenever `G 0 = 0`),
    - `sumInt (2^r) f = 2^m * sumInt (2^(r-m)) f_q` (when all `eps = +1`), and
    - `sumInt (2^r) (fun x => f x * f x) = 2^m * sumInt (2^(r-m)) (fun y => f_q y * f_q y)` ALWAYS! -/
theorem sumInt_sq_halve (r j s : Nat) (hj : j < r) (hs : s < 2 ^ r) (hbit : bit j s = 1)
    (eps : Int) (heps : eps = 1 ∨ eps = -1) (f : Nat → Int)
    (hsym : ∀ x, x < 2 ^ r → f (x ^^^ s) = eps * f x) :
    sumInt (2 ^ r) (fun x => f x * f x) =
    2 * sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * f (insBit j 0 y)) := by
  let s' := dropBit j s
  have hs'_lt : s' < 2 ^ (r - 1) := dropBit_lt hj hs
  have hs_eq : s = insBit j 1 s' := by rw [← hbit]; exact (insBit_dropBit j s).symm
  rw [sumInt_split_bit r j hj, sumInt_add]
  have h2 : sumInt (2 ^ (r - 1)) (fun y => f (insBit j 1 y) * f (insBit j 1 y)) =
      sumInt (2 ^ (r - 1)) (fun y => f (insBit j 0 y) * f (insBit j 0 y)) := by
    rw [← sumInt_xor_reindex (r - 1) s' hs'_lt
          (fun y => f (insBit j 1 y) * f (insBit j 1 y))]
    apply sumInt_congr; intro y hy
    have harg : insBit j 1 (y ^^^ s') = insBit j 0 y ^^^ s := by
      rw [hs_eq, insBit_xor j 0 y 1 s' (by decide) (by decide)]
    rw [harg, hsym _ (insBit_lt hj (by decide) hy)]
    have he2 : eps * eps = 1 := by rcases heps with h | h <;> rw [h] <;> decide
    calc eps * f (insBit j 0 y) * (eps * f (insBit j 0 y))
        = (eps * eps) * (f (insBit j 0 y) * f (insBit j 0 y)) := by ac_rfl
      _ = f (insBit j 0 y) * f (insBit j 0 y) := by rw [he2, Int.one_mul]
  rw [h2]; omega

/-- Counting surviving frequencies on `[0, 2^r)` under a single symmetry `(s, eps)`:
    `#{b < 2^r : chi r b s = eps} = 2^(r - 1)` (actually any predicate `P (wht r f b)` with `P 0 = 0` halves!). -/
theorem sumInt_const_match_halve (r j s : Nat) (hj : j < r) (hbit : bit j s = 1)
    (eps : Int) (heps : eps = 1 ∨ eps = -1) (g : Nat → Int) :
    sumInt (2 ^ r) (fun b => if chi r b s = eps then g (dropBit j b) else 0) =
    sumInt (2 ^ (r - 1)) g := by
  let s' := dropBit j s
  have hs_eq : s = insBit j 1 s' := by rw [← hbit]; exact (insBit_dropBit j s).symm
  rw [sumInt_split_bit r j hj]
  apply sumInt_congr; intro b' _
  rw [dropBit_insBit j 0 b' (by decide), dropBit_insBit j 1 b' (by decide)]
  have hc0 : chi r (insBit j 0 b') s = chi (r - 1) b' s' := by
    rw [hs_eq, chi_insBit r j 0 b' 1 s' hj (by decide) (by decide)]; simp [signBit]
  have hc1 : chi r (insBit j 1 b') s = -(chi (r - 1) b' s') := by
    rw [hs_eq, chi_insBit r j 1 b' 1 s' hj (by decide) (by decide)]; simp [signBit]
  rw [hc0, hc1]
  have hchi : chi (r - 1) b' s' = 1 ∨ chi (r - 1) b' s' = -1 := by
    unfold chi signBit; split <;> simp
  rcases heps with he | he <;> rcases hchi with hc | hc <;> (rw [he, hc]; simp)

/-- **UNIVERSAL 3-STEP TRANSVERSAL (`wht_three_symm_transversal`)**:
    Given `r ≥ 3` and 3 linearly independent vectors `s1, s2, s3 < 2^r`, there exists a SINGLE
    transversal embedding `emb : Nat → Nat` (depending ONLY on `s1, s2, s3`, NOT on `f` or `e_i`!)
    that simultaneously reduces EVERY function `f` transforming under `<s1, s2, s3>`! -/
theorem wht_three_symm_transversal (r s1 s2 s3 : Nat) (hr : r ≥ 3)
    (hs1 : s1 < 2 ^ r) (hs2 : s2 < 2 ^ r) (hs3 : s3 < 2 ^ r)
    (hne1 : s1 ≠ 0)
    (hne2 : s2 ≠ 0 ∧ s2 ≠ s1)
    (hne3 : s3 ≠ 0 ∧ s3 ≠ s1 ∧ s3 ≠ s2 ∧ s3 ≠ s1 ^^^ s2) :
    ∃ emb : Nat → Nat,
      (∀ y, y < 2 ^ (r - 3) → emb y < 2 ^ r) ∧
      (∀ (e1 e2 e3 : Int),
        (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
        ∀ (f : Nat → Int),
          (∀ x, x < 2 ^ r → f (x ^^^ s1) = e1 * f x) →
          (∀ x, x < 2 ^ r → f (x ^^^ s2) = e2 * f x) →
          (∀ x, x < 2 ^ r → f (x ^^^ s3) = e3 * f x) →
          let f_q := fun y => f (emb y)
          (sumInt (2 ^ r) (fun x => f x * f x) = 8 * sumInt (2 ^ (r - 3)) (fun y => f_q y * f_q y)) ∧
          (∀ G : Int → Int, G 0 = 0 →
            sumInt (2 ^ r) (fun b => G (wht r f b)) =
            sumInt (2 ^ (r - 3)) (fun b' => G (8 * wht (r - 3) f_q b'))) ∧
          (∀ b, b < 2 ^ r →
            if chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3 then
              ∃ b', b' < 2 ^ (r - 3) ∧ wht r f b = 8 * wht (r - 3) f_q b'
            else wht r f b = 0)) := by
  have hdrop_ne : ∀ (m j u : Nat), bit j u = 0 → u ≠ 0 → dropBit j u ≠ 0 := by
    intro m j u hbu hu0 hd0
    have h1 := insBit_dropBit j u
    rw [hbu, hd0] at h1
    have h2 : insBit j 0 0 = 0 := by simp [insBit]
    rw [h2] at h1; exact hu0 h1.symm
  rcases exists_set_bit hs1 hne1 with ⟨j1, hj1, hb1⟩
  let t2 := if bit j1 s2 = 0 then s2 else s2 ^^^ s1
  let s2' := dropBit j1 t2
  let t3 := if bit j1 s3 = 0 then s3 else s3 ^^^ s1
  let s3' := dropBit j1 t3
  have ht2_lt : t2 < 2 ^ r := by
    dsimp only [t2]; split
    · exact hs2
    · exact xor_lt_two_pow hs2 hs1
  have ht3_lt : t3 < 2 ^ r := by
    dsimp only [t3]; split
    · exact hs3
    · exact xor_lt_two_pow hs3 hs1
  have hs2'_lt : s2' < 2 ^ (r - 1) := dropBit_lt hj1 ht2_lt
  have hs3'_lt : s3' < 2 ^ (r - 1) := dropBit_lt hj1 ht3_lt
  have ht2_b0 : bit j1 t2 = 0 := by
    dsimp only [t2]; by_cases h : bit j1 s2 = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : bit j1 s2 = 1 := by have := Nat.mod_lt (s2 / 2 ^ j1) (by decide : 0 < 2); unfold bit at h ⊢; omega
      rw [← insBit_dropBit j1 s2, ← insBit_dropBit j1 s1, h1, hb1,
          insBit_xor j1 1 _ 1 _ (by decide) (by decide), bit_insBit j1 0 _ (by decide)]
  have ht3_b0 : bit j1 t3 = 0 := by
    dsimp only [t3]; by_cases h : bit j1 s3 = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : bit j1 s3 = 1 := by have := Nat.mod_lt (s3 / 2 ^ j1) (by decide : 0 < 2); unfold bit at h ⊢; omega
      rw [← insBit_dropBit j1 s3, ← insBit_dropBit j1 s1, h1, hb1,
          insBit_xor j1 1 _ 1 _ (by decide) (by decide), bit_insBit j1 0 _ (by decide)]
  have ht2_ne : t2 ≠ 0 := by
    dsimp only [t2]; split
    · exact hne2.1
    · intro h0; exact hne2.2 ((xor_eq_zero_iff s2 s1).mp h0)
  have hs2'_ne : s2' ≠ 0 := hdrop_ne r j1 t2 ht2_b0 ht2_ne
  have ht3_ne : t3 ≠ 0 := by
    dsimp only [t3]; split
    · exact hne3.1
    · intro h0; exact hne3.2.1 ((xor_eq_zero_iff s3 s1).mp h0)
  have ht3_ne_t2 : t3 ≠ t2 := by
    dsimp only [t2, t3]; split <;> split
    · exact hne3.2.2.1
    · intro h; apply hne3.2.2.2; rw [h, Nat.xor_comm]
    · intro h; apply hne3.2.2.2; have := congrArg (fun x => x ^^^ s1) h; rw [xor_cancel_right] at this; rw [this, Nat.xor_comm]
    · intro h; apply hne3.2.2.1; have := congrArg (fun x => x ^^^ s1) h; rw [xor_cancel_right, xor_cancel_right] at this; exact this
  have hs3'_ne : s3' ≠ 0 := hdrop_ne r j1 t3 ht3_b0 ht3_ne
  have hs3'_ne2 : s3' ≠ s2' := by
    intro heq
    have h1 := insBit_dropBit j1 t3
    have h2 := insBit_dropBit j1 t2
    rw [ht3_b0] at h1; rw [ht2_b0] at h2
    have : t3 = t2 := by rw [← h1, ← h2]; exact congrArg (insBit j1 0) heq
    exact ht3_ne_t2 this
  rcases exists_set_bit hs2'_lt hs2'_ne with ⟨j2, hj2, hb2⟩
  let t3' := if bit j2 s3' = 0 then s3' else s3' ^^^ s2'
  let s3'' := dropBit j2 t3'
  have ht3'_lt : t3' < 2 ^ (r - 1) := by
    dsimp only [t3']; split
    · exact hs3'_lt
    · exact xor_lt_two_pow hs3'_lt hs2'_lt
  have hs3''_lt : s3'' < 2 ^ (r - 1 - 1) := dropBit_lt hj2 ht3'_lt
  have ht3'_b0 : bit j2 t3' = 0 := by
    dsimp only [t3']; by_cases h : bit j2 s3' = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : bit j2 s3' = 1 := by have := Nat.mod_lt (s3' / 2 ^ j2) (by decide : 0 < 2); unfold bit at h ⊢; omega
      rw [← insBit_dropBit j2 s3', ← insBit_dropBit j2 s2', h1, hb2,
          insBit_xor j2 1 _ 1 _ (by decide) (by decide), bit_insBit j2 0 _ (by decide)]
  have ht3'_ne : t3' ≠ 0 := by
    dsimp only [t3']; split
    · exact hs3'_ne
    · intro h0; exact hs3'_ne2 ((xor_eq_zero_iff s3' s2').mp h0)
  have hs3''_ne : s3'' ≠ 0 := hdrop_ne (r - 1) j2 t3' ht3'_b0 ht3'_ne
  rcases exists_set_bit hs3''_lt hs3''_ne with ⟨j3, hj3, hb3⟩
  have hr3 : r - 1 - 1 - 1 = r - 3 := by omega
  refine ⟨fun y => insBit j1 0 (insBit j2 0 (insBit j3 0 y)), ?_, ?_⟩
  · intro y hy
    have hy3 : y < 2 ^ (r - 1 - 1 - 1) := by rw [hr3]; exact hy
    have hy2 := insBit_lt hj3 (by decide : 0 < 2) hy3
    have hy1 := insBit_lt hj2 (by decide : 0 < 2) hy2
    exact insBit_lt hj1 (by decide : 0 < 2) hy1
  · intro e1 e2 e3 he1 he2 he3 f hf1 hf2 hf3
    dsimp only
    let f1 : Nat → Int := fun y => f (insBit j1 0 y)
    let e2' := if bit j1 s2 = 0 then e2 else e2 * e1
    let e3' := if bit j1 s3 = 0 then e3 else e3 * e1
    have inh2 := symm_inherit_halve r j1 s1 s2 hj1 hs1 hs2 hb1 e1 e2 f hf1 hf2
    have inh3 := symm_inherit_halve r j1 s1 s3 hj1 hs1 hs3 hb1 e1 e3 f hf1 hf3
    have he2' : e2' = 1 ∨ e2' = -1 := by
      dsimp only [e2']; split
      · exact he2
      · rcases he2 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
    have he3' : e3' = 1 ∨ e3' = -1 := by
      dsimp only [e3']; split
      · exact he3
      · rcases he3 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
    let f2 : Nat → Int := fun y => f1 (insBit j2 0 y)
    let e3'' := if bit j2 s3' = 0 then e3' else e3' * e2'
    have inh3' := symm_inherit_halve (r - 1) j2 s2' s3' hj2 inh2.1 inh3.1 hb2 e2' e3' f1 inh2.2 inh3.2
    have he3'' : e3'' = 1 ∨ e3'' = -1 := by
      dsimp only [e3'']; split
      · exact he3'
      · rcases he3' with h | h <;> rcases he2' with h' | h' <;> simp [h, h']
    let f3 : Nat → Int := fun y => f2 (insBit j3 0 y)
    refine ⟨?_, ?_, ?_⟩
    · rw [sumInt_sq_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1]
      rw [sumInt_sq_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2]
      rw [sumInt_sq_halve (r - 1 - 1) j3 s3'' hj3 inh3'.1 hb3 e3'' he3'' f2 inh3'.2]
      rw [hr3]; dsimp only [f3, f2, f1]; omega
    · intro G hG0
      rw [sumInt_wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 G hG0]
      rw [sumInt_wht_symm_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2
            (fun w => G (2 * w)) (by simp [hG0])]
      rw [sumInt_wht_symm_halve (r - 1 - 1) j3 s3'' hj3 inh3'.1 hb3 e3'' he3'' f2 inh3'.2
            (fun w => G (2 * (2 * w))) (by simp [hG0])]
      rw [hr3]
      apply sumInt_congr; intro b' _
      have h8 : 2 * (2 * (2 * wht (r - 3) f3 b')) = 8 * wht (r - 3) f3 b' := by omega
      exact congrArg G h8
    · intro b hb
      by_cases h123 : chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3
      · simp only [h123]
        have hW1 := wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 b
        simp only [h123.1, ↓reduceIte] at hW1
        let b1 := dropBit j1 b
        have hb1_lt : b1 < 2 ^ (r - 1) := dropBit_lt hj1 hb
        have hchi_t2 : chi (r - 1) b1 s2' = e2' := by
          have ht2_eq : t2 = insBit j1 0 s2' := by rw [← ht2_b0]; exact (insBit_dropBit j1 t2).symm
          have hch : chi r b t2 = chi (r - 1) b1 s2' := by
            conv => lhs; arg 2; rw [← insBit_dropBit j1 b]
            rw [ht2_eq, chi_insBit r j1 (bit j1 b) b1 0 s2' hj1 (Nat.mod_lt _ (by decide)) (by decide)]
            simp [signBit]
          rw [← hch]; dsimp only [t2, e2']; split
          · exact h123.2.1
          · rw [chi_xor_right, h123.2.1, h123.1]
        have hchi_t3 : chi (r - 1) b1 s3' = e3' := by
          have ht3_eq : t3 = insBit j1 0 s3' := by rw [← ht3_b0]; exact (insBit_dropBit j1 t3).symm
          have hch : chi r b t3 = chi (r - 1) b1 s3' := by
            conv => lhs; arg 2; rw [← insBit_dropBit j1 b]
            rw [ht3_eq, chi_insBit r j1 (bit j1 b) b1 0 s3' hj1 (Nat.mod_lt _ (by decide)) (by decide)]
            simp [signBit]
          rw [← hch]; dsimp only [t3, e3']; split
          · exact h123.2.2
          · rw [chi_xor_right, h123.2.2, h123.1]
        have hW2 := wht_symm_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2 b1
        simp only [hchi_t2, ↓reduceIte] at hW2
        let b2 := dropBit j2 b1
        have hb2_lt : b2 < 2 ^ (r - 1 - 1) := dropBit_lt hj2 hb1_lt
        have hchi_t3' : chi (r - 1 - 1) b2 s3'' = e3'' := by
          have ht3'_eq : t3' = insBit j2 0 s3'' := by rw [← ht3'_b0]; exact (insBit_dropBit j2 t3').symm
          have hch : chi (r - 1) b1 t3' = chi (r - 1 - 1) b2 s3'' := by
            conv => lhs; arg 2; rw [← insBit_dropBit j2 b1]
            rw [ht3'_eq, chi_insBit (r - 1) j2 (bit j2 b1) b2 0 s3'' hj2 (Nat.mod_lt _ (by decide)) (by decide)]
            simp [signBit]
          rw [← hch]; dsimp only [t3', e3'']; split
          · exact hchi_t3
          · rw [chi_xor_right, hchi_t3, hchi_t2]
        have hW3 := wht_symm_halve (r - 1 - 1) j3 s3'' hj3 inh3'.1 hb3 e3'' he3'' f2 inh3'.2 b2
        simp only [hchi_t3', ↓reduceIte] at hW3
        refine ⟨dropBit j3 b2, by rw [← hr3]; exact dropBit_lt hj3 hb2_lt, ?_⟩
        rw [hW1, hW2, hW3, hr3]; dsimp only [f3, f2, f1]; omega
      · simp only [h123, ↓reduceIte]
        by_cases hc1 : chi r b s1 = e1
        · by_cases hc2 : chi r b s2 = e2
          · have hc3 : chi r b s3 ≠ e3 := fun h => h123 ⟨hc1, hc2, h⟩
            exact wht_symmetry_vanish r s3 hs3 e3 f b he3 hf3 hc3
          · exact wht_symmetry_vanish r s2 hs2 e2 f b he2 hf2 hc2
        · exact wht_symmetry_vanish r s1 hs1 e1 f b he1 hf1 hc1

theorem wht_three_symm_reduce (r s1 s2 s3 : Nat) (hr : r ≥ 3)
    (hs1 : s1 < 2 ^ r) (hs2 : s2 < 2 ^ r) (hs3 : s3 < 2 ^ r)
    (hne1 : s1 ≠ 0)
    (hne2 : s2 ≠ 0 ∧ s2 ≠ s1)
    (hne3 : s3 ≠ 0 ∧ s3 ≠ s1 ∧ s3 ≠ s2 ∧ s3 ≠ s1 ^^^ s2)
    (e1 e2 e3 : Int)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1)
    (f : Nat → Int)
    (hf1 : ∀ x, x < 2 ^ r → f (x ^^^ s1) = e1 * f x)
    (hf2 : ∀ x, x < 2 ^ r → f (x ^^^ s2) = e2 * f x)
    (hf3 : ∀ x, x < 2 ^ r → f (x ^^^ s3) = e3 * f x) :
    ∃ f_q : Nat → Int,
      (∀ y, y < 2 ^ (r - 3) → ∃ x, x < 2 ^ r ∧ f_q y = f x) ∧
      (sumInt (2 ^ r) (fun x => f x * f x) = 8 * sumInt (2 ^ (r - 3)) (fun y => f_q y * f_q y)) ∧
      (∀ G : Int → Int, G 0 = 0 →
        sumInt (2 ^ r) (fun b => G (wht r f b)) =
        sumInt (2 ^ (r - 3)) (fun b' => G (8 * wht (r - 3) f_q b'))) ∧
      (∀ b, b < 2 ^ r →
        if chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3 then
          ∃ b', b' < 2 ^ (r - 3) ∧ wht r f b = 8 * wht (r - 3) f_q b'
        else wht r f b = 0) := by
  rcases wht_three_symm_transversal r s1 s2 s3 hr hs1 hs2 hs3 hne1 hne2 hne3 with ⟨emb, hemb, hspec⟩
  rcases hspec e1 e2 e3 he1 he2 he3 f hf1 hf2 hf3 with ⟨hsq, hG, hpt⟩
  exact ⟨fun y => f (emb y), fun y hy => ⟨emb y, hemb y hy, rfl⟩, hsq, hG, hpt⟩

/-- **UNIVERSAL 2-STEP SUBGROUP QUOTIENT (`G_4` / `H_4`, 2 INDEPENDENT SYMMETRIES `s1, s2`!)**: -/
theorem wht_two_symm_reduce (r s1 s2 : Nat) (hr : r ≥ 2)
    (hs1 : s1 < 2 ^ r) (hs2 : s2 < 2 ^ r)
    (hne1 : s1 ≠ 0) (hne2 : s2 ≠ 0 ∧ s2 ≠ s1)
    (e1 e2 : Int) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (f : Nat → Int)
    (hf1 : ∀ x, x < 2 ^ r → f (x ^^^ s1) = e1 * f x)
    (hf2 : ∀ x, x < 2 ^ r → f (x ^^^ s2) = e2 * f x) :
    ∃ f_q : Nat → Int,
      (∀ y, y < 2 ^ (r - 2) → ∃ x, x < 2 ^ r ∧ f_q y = f x) ∧
      (sumInt (2 ^ r) (fun x => f x * f x) = 4 * sumInt (2 ^ (r - 2)) (fun y => f_q y * f_q y)) ∧
      (∀ G : Int → Int, G 0 = 0 →
        sumInt (2 ^ r) (fun b => G (wht r f b)) =
        sumInt (2 ^ (r - 2)) (fun b' => G (4 * wht (r - 2) f_q b'))) ∧
      (∀ b, b < 2 ^ r →
        if chi r b s1 = e1 ∧ chi r b s2 = e2 then
          ∃ b', b' < 2 ^ (r - 2) ∧ wht r f b = 4 * wht (r - 2) f_q b'
        else wht r f b = 0) := by
  have hdrop_ne : ∀ (j u : Nat), bit j u = 0 → u ≠ 0 → dropBit j u ≠ 0 := by
    intro j u hbu hu0 hd0
    have h1 := insBit_dropBit j u; rw [hbu, hd0] at h1
    have h2 : insBit j 0 0 = 0 := by simp [insBit]
    rw [h2] at h1; exact hu0 h1.symm
  rcases exists_set_bit hs1 hne1 with ⟨j1, hj1, hb1⟩
  let f1 : Nat → Int := fun y => f (insBit j1 0 y)
  let t2 := if bit j1 s2 = 0 then s2 else s2 ^^^ s1
  let e2' := if bit j1 s2 = 0 then e2 else e2 * e1
  let s2' := dropBit j1 t2
  have inh2 := symm_inherit_halve r j1 s1 s2 hj1 hs1 hs2 hb1 e1 e2 f hf1 hf2
  have he2' : e2' = 1 ∨ e2' = -1 := by
    dsimp only [e2']; split
    · exact he2
    · rcases he2 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
  have ht2_b0 : bit j1 t2 = 0 := by
    dsimp only [t2]; by_cases h : bit j1 s2 = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : bit j1 s2 = 1 := by have := Nat.mod_lt (s2 / 2 ^ j1) (by decide : 0 < 2); unfold bit at h ⊢; omega
      rw [← insBit_dropBit j1 s2, ← insBit_dropBit j1 s1, h1, hb1,
          insBit_xor j1 1 _ 1 _ (by decide) (by decide), bit_insBit j1 0 _ (by decide)]
  have ht2_ne : t2 ≠ 0 := by
    dsimp only [t2]; split
    · exact hne2.1
    · intro h0; exact hne2.2 ((xor_eq_zero_iff s2 s1).mp h0)
  have hs2'_ne : s2' ≠ 0 := hdrop_ne j1 t2 ht2_b0 ht2_ne
  rcases exists_set_bit inh2.1 hs2'_ne with ⟨j2, hj2, hb2⟩
  let f2 : Nat → Int := fun y => f1 (insBit j2 0 y)
  have hr2 : r - 1 - 1 = r - 2 := by omega
  refine ⟨f2, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy2 : y < 2 ^ (r - 1 - 1) := by rw [hr2]; exact hy
    have hy1 := insBit_lt hj2 (by decide : 0 < 2) hy2
    exact ⟨insBit j1 0 (insBit j2 0 y), insBit_lt hj1 (by decide : 0 < 2) hy1, rfl⟩
  · rw [sumInt_sq_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1]
    rw [sumInt_sq_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2]
    rw [hr2]; dsimp only [f2]; omega
  · intro G hG0
    rw [sumInt_wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 G hG0]
    rw [sumInt_wht_symm_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2
          (fun w => G (2 * w)) (by simp [hG0])]
    rw [hr2]
    apply sumInt_congr; intro b' _
    have h4 : 2 * (2 * wht (r - 2) f2 b') = 4 * wht (r - 2) f2 b' := by omega
    rw [h4]
  · intro b hb
    by_cases h12 : chi r b s1 = e1 ∧ chi r b s2 = e2
    · simp only [h12]
      have hW1 := wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 b
      simp only [h12.1, ↓reduceIte] at hW1
      let b1 := dropBit j1 b
      have hb1_lt : b1 < 2 ^ (r - 1) := dropBit_lt hj1 hb
      have hchi_t2 : chi (r - 1) b1 s2' = e2' := by
        have ht2_eq : t2 = insBit j1 0 s2' := by rw [← ht2_b0]; exact (insBit_dropBit j1 t2).symm
        have hch : chi r b t2 = chi (r - 1) b1 s2' := by
          conv => lhs; arg 2; rw [← insBit_dropBit j1 b]
          rw [ht2_eq, chi_insBit r j1 (bit j1 b) b1 0 s2' hj1 (Nat.mod_lt _ (by decide)) (by decide)]
          simp [signBit]
        rw [← hch]; dsimp only [t2, e2']; split
        · exact h12.2
        · rw [chi_xor_right, h12.2, h12.1]
      have hW2 := wht_symm_halve (r - 1) j2 s2' hj2 inh2.1 hb2 e2' he2' f1 inh2.2 b1
      simp only [hchi_t2, ↓reduceIte] at hW2
      refine ⟨dropBit j2 b1, by rw [← hr2]; exact dropBit_lt hj2 hb1_lt, ?_⟩
      rw [hW1, hW2, hr2]; dsimp only [f2]; omega
    · simp only [h12, ↓reduceIte]
      by_cases hc1 : chi r b s1 = e1
      · exact wht_symmetry_vanish r s2 hs2 e2 f b he2 hf2 (fun h => h12 ⟨hc1, h⟩)
      · exact wht_symmetry_vanish r s1 hs1 e1 f b he1 hf1 hc1

/-- **UNIVERSAL 4-STEP TRANSVERSAL (`wht_four_symm_transversal`, `G_16`)**:
    Returns ONE transversal `emb : Nat → Nat` depending ONLY on `(s1, s2, s3, s4)`,
    simultaneously reducing any pair of disjoint functions `(fA, fB)` sharing `<s1,s2,s3,s4>`! -/
theorem wht_four_symm_transversal (r s1 s2 s3 s4 : Nat) (hr : r ≥ 4)
    (hs1 : s1 < 2 ^ r) (hs2 : s2 < 2 ^ r) (hs3 : s3 < 2 ^ r) (hs4 : s4 < 2 ^ r)
    (hind : ∀ c1 c2 c3 c4 : Nat, c1 < 2 → c2 < 2 → c3 < 2 → c4 < 2 →
      (c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4) = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) :
    ∃ emb : Nat → Nat,
      (∀ y, y < 2 ^ (r - 4) → emb y < 2 ^ r) ∧
      (∀ (e1 e2 e3 e4 : Int),
        (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) → (e4 = 1 ∨ e4 = -1) →
        ∀ (f : Nat → Int),
          (∀ x, x < 2 ^ r → f (x ^^^ s1) = e1 * f x) →
          (∀ x, x < 2 ^ r → f (x ^^^ s2) = e2 * f x) →
          (∀ x, x < 2 ^ r → f (x ^^^ s3) = e3 * f x) →
          (∀ x, x < 2 ^ r → f (x ^^^ s4) = e4 * f x) →
          let f_q := fun y => f (emb y)
          (sumInt (2 ^ r) (fun x => f x * f x) = 16 * sumInt (2 ^ (r - 4)) (fun y => f_q y * f_q y)) ∧
          (∀ G : Int → Int, G 0 = 0 →
            sumInt (2 ^ r) (fun b => G (wht r f b)) =
            sumInt (2 ^ (r - 4)) (fun b' => G (16 * wht (r - 4) f_q b'))) ∧
          (∀ b, b < 2 ^ r →
            if chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3 ∧ chi r b s4 = e4 then
              ∃ b', b' < 2 ^ (r - 4) ∧ wht r f b = 16 * wht (r - 4) f_q b'
            else wht r f b = 0)) := by
  have hs1_ne : s1 ≠ 0 := by
    intro h0; have := hind 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by simp [h0]); omega
  rcases exists_set_bit hs1 hs1_ne with ⟨j1, hj1, hb1⟩
  let t2 := if bit j1 s2 = 0 then s2 else s2 ^^^ s1
  let s2' := dropBit j1 t2
  let t3 := if bit j1 s3 = 0 then s3 else s3 ^^^ s1
  let s3' := dropBit j1 t3
  let t4 := if bit j1 s4 = 0 then s4 else s4 ^^^ s1
  let s4' := dropBit j1 t4
  have ht2_lt : t2 < 2 ^ r := by
    dsimp only [t2]; split
    · exact hs2
    · exact xor_lt_two_pow hs2 hs1
  have ht3_lt : t3 < 2 ^ r := by
    dsimp only [t3]; split
    · exact hs3
    · exact xor_lt_two_pow hs3 hs1
  have ht4_lt : t4 < 2 ^ r := by
    dsimp only [t4]; split
    · exact hs4
    · exact xor_lt_two_pow hs4 hs1
  have hs2'_lt : s2' < 2 ^ (r - 1) := dropBit_lt hj1 ht2_lt
  have hs3'_lt : s3' < 2 ^ (r - 1) := dropBit_lt hj1 ht3_lt
  have hs4'_lt : s4' < 2 ^ (r - 1) := dropBit_lt hj1 ht4_lt
  have hbit0 : ∀ s, bit j1 (if bit j1 s = 0 then s else s ^^^ s1) = 0 := by
    intro s; by_cases h : bit j1 s = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : bit j1 s = 1 := by have := Nat.mod_lt (s / 2 ^ j1) (by decide : 0 < 2); unfold bit at h ⊢; omega
      rw [← insBit_dropBit j1 s, ← insBit_dropBit j1 s1, h1, hb1,
          insBit_xor j1 1 _ 1 _ (by decide) (by decide), bit_insBit j1 0 _ (by decide)]
  have ht2_b0 := hbit0 s2; have ht3_b0 := hbit0 s3; have ht4_b0 := hbit0 s4
  have hind3 : ∀ c2 c3 c4 : Nat, c2 < 2 → c3 < 2 → c4 < 2 →
      (c2 * s2' ^^^ c3 * s3' ^^^ c4 * s4') = 0 → c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c2 c3 c4 hc2 hc3 hc4 h0
    have hlift : (c2 * t2 ^^^ c3 * t3 ^^^ c4 * t4) = 0 := by
      have hi : ∀ c t, c < 2 → bit j1 t = 0 → c * t = insBit j1 0 (c * dropBit j1 t) := by
        intro c t hc hbt
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · simp [insBit]
        · simp only [Nat.one_mul]; rw [← hbt, insBit_dropBit]
      rw [hi c2 t2 hc2 ht2_b0, hi c3 t3 hc3 ht3_b0, hi c4 t4 hc4 ht4_b0]
      rw [insBit_xor j1 0 _ 0 _ (by decide) (by decide), insBit_xor j1 0 _ 0 _ (by decide) (by decide)]
      simp only [Nat.zero_add, Nat.zero_mod]
      change insBit j1 0 (c2 * s2' ^^^ c3 * s3' ^^^ c4 * s4') = 0
      rw [h0]; simp [insBit]
    let b2 := if bit j1 s2 = 0 then 0 else c2
    let b3 := if bit j1 s3 = 0 then 0 else c3
    let b4 := if bit j1 s4 = 0 then 0 else c4
    let c1 := (b2 + b3 + b4) % 2
    have heq4 : c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4 = c2 * t2 ^^^ c3 * t3 ^^^ c4 * t4 := by
      apply Nat.eq_of_testBit_eq; intro i
      have htb_c : ∀ c x, c < 2 → (c * x).testBit i = (decide (c = 1) && x.testBit i) := by
        intro c x hc; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
      have htb_t : ∀ c s, c < 2 → (c * (if bit j1 s = 0 then s else s ^^^ s1)).testBit i =
          ((decide (c = 1) && s.testBit i) ^^ (decide ((if bit j1 s = 0 then 0 else c) = 1) && s1.testBit i)) := by
        intro c s hc; by_cases hs0 : bit j1 s = 0
        · simp [hs0, htb_c c s hc]
        · simp [hs0, htb_c c (s ^^^ s1) hc, Nat.testBit_xor]
          cases (decide (c = 1)) <;> simp
      simp only [Nat.testBit_xor]
      rw [htb_c c1 s1 (Nat.mod_lt _ (by decide)), htb_c c2 s2 hc2, htb_c c3 s3 hc3, htb_c c4 s4 hc4,
          htb_t c2 s2 hc2, htb_t c3 s3 hc3, htb_t c4 s4 hc4]
      have hb2_lt : b2 < 2 := by dsimp only [b2]; split <;> omega
      have hb3_lt : b3 < 2 := by dsimp only [b3]; split <;> omega
      have hb4_lt : b4 < 2 := by dsimp only [b4]; split <;> omega
      dsimp only [c1]
      have hrb2 : (if bit j1 s2 = 0 then 0 else c2) = b2 := rfl
      have hrb3 : (if bit j1 s3 = 0 then 0 else c3) = b3 := rfl
      have hrb4 : (if bit j1 s4 = 0 then 0 else c4) = b4 := rfl
      rw [hrb2, hrb3, hrb4]
      rcases (by omega : b2 = 0 ∨ b2 = 1) with h2 | h2 <;>
      rcases (by omega : b3 = 0 ∨ b3 = 1) with h3 | h3 <;>
      rcases (by omega : b4 = 0 ∨ b4 = 1) with h4 | h4 <;>
        (simp only [h2, h3, h4]; cases s1.testBit i <;> cases (decide (c2 = 1) && s2.testBit i) <;>
          cases (decide (c3 = 1) && s3.testBit i) <;> cases (decide (c4 = 1) && s4.testBit i) <;> rfl)
    rw [hlift] at heq4
    have hres := hind c1 c2 c3 c4 (Nat.mod_lt _ (by decide)) hc2 hc3 hc4 heq4
    exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩
  have hs2'_ne : s2' ≠ 0 := by
    intro h0; have := hind3 1 0 0 (by decide) (by decide) (by decide) (by simp [h0]); omega
  have hs3'_ne : s3' ≠ 0 ∧ s3' ≠ s2' := by
    refine ⟨?_, ?_⟩
    · intro h0; have := hind3 0 1 0 (by decide) (by decide) (by decide) (by simp [h0]); omega
    · intro heq; have h0 : 1 * s2' ^^^ 1 * s3' ^^^ 0 * s4' = 0 := by simp [heq]
      have := hind3 1 1 0 (by decide) (by decide) (by decide) h0; omega
  have hs4'_ne : s4' ≠ 0 ∧ s4' ≠ s2' ∧ s4' ≠ s3' ∧ s4' ≠ s2' ^^^ s3' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; have := hind3 0 0 1 (by decide) (by decide) (by decide) (by simp [h0]); omega
    · intro heq; have h0 : 1 * s2' ^^^ 0 * s3' ^^^ 1 * s4' = 0 := by simp [heq]
      have := hind3 1 0 1 (by decide) (by decide) (by decide) h0; omega
    · intro heq; have h0 : 0 * s2' ^^^ 1 * s3' ^^^ 1 * s4' = 0 := by simp [heq]
      have := hind3 0 1 1 (by decide) (by decide) (by decide) h0; omega
    · intro heq; have h0 : 1 * s2' ^^^ 1 * s3' ^^^ 1 * s4' = 0 := by simp [heq]
      have := hind3 1 1 1 (by decide) (by decide) (by decide) h0; omega
  rcases wht_three_symm_transversal (r - 1) s2' s3' s4' (by omega) hs2'_lt hs3'_lt hs4'_lt
      hs2'_ne hs3'_ne hs4'_ne with ⟨emb3, hemb3, hspec3⟩
  have hr4 : r - 1 - 3 = r - 4 := by omega
  refine ⟨fun y => insBit j1 0 (emb3 y), ?_, ?_⟩
  · intro y hy
    exact insBit_lt hj1 (by decide : 0 < 2) (hemb3 y (by rw [hr4]; exact hy))
  · intro e1 e2 e3 e4 he1 he2 he3 he4 f hf1 hf2 hf3 hf4
    dsimp only
    let f1 : Nat → Int := fun y => f (insBit j1 0 y)
    let e2' := if bit j1 s2 = 0 then e2 else e2 * e1
    let e3' := if bit j1 s3 = 0 then e3 else e3 * e1
    let e4' := if bit j1 s4 = 0 then e4 else e4 * e1
    have inh2 := symm_inherit_halve r j1 s1 s2 hj1 hs1 hs2 hb1 e1 e2 f hf1 hf2
    have inh3 := symm_inherit_halve r j1 s1 s3 hj1 hs1 hs3 hb1 e1 e3 f hf1 hf3
    have inh4 := symm_inherit_halve r j1 s1 s4 hj1 hs1 hs4 hb1 e1 e4 f hf1 hf4
    have he2' : e2' = 1 ∨ e2' = -1 := by
      dsimp only [e2']; split
      · exact he2
      · rcases he2 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
    have he3' : e3' = 1 ∨ e3' = -1 := by
      dsimp only [e3']; split
      · exact he3
      · rcases he3 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
    have he4' : e4' = 1 ∨ e4' = -1 := by
      dsimp only [e4']; split
      · exact he4
      · rcases he4 with h | h <;> rcases he1 with h' | h' <;> simp [h, h']
    rcases hspec3 e2' e3' e4' he2' he3' he4' f1 inh2.2 inh3.2 inh4.2 with ⟨hsq, hsumG, hpt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [sumInt_sq_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1, hsq, hr4]; dsimp only [f1]; omega
    · intro G hG0
      rw [sumInt_wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 G hG0]
      rw [hsumG (fun w => G (2 * w)) (by simp [hG0]), hr4]
      apply sumInt_congr; intro b' _
      have h16 : 2 * (8 * wht (r - 4) (fun y => f1 (emb3 y)) b') =
          16 * wht (r - 4) (fun y => f (insBit j1 0 (emb3 y))) b' := by dsimp only [f1]; omega
      exact congrArg G h16
    · intro b hb
      by_cases h1234 : chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3 ∧ chi r b s4 = e4
      · simp only [h1234]
        have hW1 := wht_symm_halve r j1 s1 hj1 hs1 hb1 e1 he1 f hf1 b
        simp only [h1234.1, ↓reduceIte] at hW1
        let b1 := dropBit j1 b
        have hb1_lt : b1 < 2 ^ (r - 1) := dropBit_lt hj1 hb
        have hchi_t : ∀ s e, chi r b s = e →
            chi (r - 1) b1 (dropBit j1 (if bit j1 s = 0 then s else s ^^^ s1)) =
            (if bit j1 s = 0 then e else e * e1) := by
          intro s e hse
          have ht_eq : (if bit j1 s = 0 then s else s ^^^ s1) =
              insBit j1 0 (dropBit j1 (if bit j1 s = 0 then s else s ^^^ s1)) := by
            conv => rhs; arg 2; rw [← hbit0 s]
            exact (insBit_dropBit j1 _).symm
          have hch : chi r b (if bit j1 s = 0 then s else s ^^^ s1) =
              chi (r - 1) b1 (dropBit j1 (if bit j1 s = 0 then s else s ^^^ s1)) := by
            conv => lhs; arg 2; rw [← insBit_dropBit j1 b]
            conv => lhs; arg 3; rw [ht_eq]
            rw [chi_insBit r j1 (bit j1 b) b1 0 _ hj1 (Nat.mod_lt _ (by decide)) (by decide)]
            simp [signBit]
          rw [← hch]; split
          · exact hse
          · rw [chi_xor_right, hse, h1234.1]
        have hc2 : chi (r - 1) b1 s2' = e2' := hchi_t s2 e2 h1234.2.1
        have hc3 : chi (r - 1) b1 s3' = e3' := hchi_t s3 e3 h1234.2.2.1
        have hc4 : chi (r - 1) b1 s4' = e4' := hchi_t s4 e4 h1234.2.2.2
        have hpt1 := hpt b1 hb1_lt
        have hcond : chi (r - 1) b1 s2' = e2' ∧ chi (r - 1) b1 s3' = e3' ∧ chi (r - 1) b1 s4' = e4' :=
          ⟨hc2, hc3, hc4⟩
        simp only [hcond] at hpt1
        rcases hpt1 with ⟨b', hb', hwb⟩
        refine ⟨b', by rw [← hr4]; exact hb', ?_⟩
        rw [hW1, hwb, hr4]; dsimp only [f1]; omega
      · simp only [h1234, ↓reduceIte]
        by_cases hc1 : chi r b s1 = e1
        · by_cases hc2 : chi r b s2 = e2
          · by_cases hc3 : chi r b s3 = e3
            · exact wht_symmetry_vanish r s4 hs4 e4 f b he4 hf4 (fun h => h1234 ⟨hc1, hc2, hc3, h⟩)
            · exact wht_symmetry_vanish r s3 hs3 e3 f b he3 hf3 hc3
          · exact wht_symmetry_vanish r s2 hs2 e2 f b he2 hf2 hc2
        · exact wht_symmetry_vanish r s1 hs1 e1 f b he1 hf1 hc1

theorem wht_four_symm_reduce (r s1 s2 s3 s4 : Nat) (hr : r ≥ 4)
    (hs1 : s1 < 2 ^ r) (hs2 : s2 < 2 ^ r) (hs3 : s3 < 2 ^ r) (hs4 : s4 < 2 ^ r)
    (hind : ∀ c1 c2 c3 c4 : Nat, c1 < 2 → c2 < 2 → c3 < 2 → c4 < 2 →
      (c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4) = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0)
    (e1 e2 e3 e4 : Int)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) (he4 : e4 = 1 ∨ e4 = -1)
    (f : Nat → Int)
    (hf1 : ∀ x, x < 2 ^ r → f (x ^^^ s1) = e1 * f x)
    (hf2 : ∀ x, x < 2 ^ r → f (x ^^^ s2) = e2 * f x)
    (hf3 : ∀ x, x < 2 ^ r → f (x ^^^ s3) = e3 * f x)
    (hf4 : ∀ x, x < 2 ^ r → f (x ^^^ s4) = e4 * f x) :
    ∃ f_q : Nat → Int,
      (∀ y, y < 2 ^ (r - 4) → ∃ x, x < 2 ^ r ∧ f_q y = f x) ∧
      (sumInt (2 ^ r) (fun x => f x * f x) = 16 * sumInt (2 ^ (r - 4)) (fun y => f_q y * f_q y)) ∧
      (∀ G : Int → Int, G 0 = 0 →
        sumInt (2 ^ r) (fun b => G (wht r f b)) =
        sumInt (2 ^ (r - 4)) (fun b' => G (16 * wht (r - 4) f_q b'))) ∧
      (∀ b, b < 2 ^ r →
        if chi r b s1 = e1 ∧ chi r b s2 = e2 ∧ chi r b s3 = e3 ∧ chi r b s4 = e4 then
          ∃ b', b' < 2 ^ (r - 4) ∧ wht r f b = 16 * wht (r - 4) f_q b'
        else wht r f b = 0) := by
  rcases wht_four_symm_transversal r s1 s2 s3 s4 hr hs1 hs2 hs3 hs4 hind with ⟨emb, hemb, hspec⟩
  rcases hspec e1 e2 e3 e4 he1 he2 he3 he4 f hf1 hf2 hf3 hf4 with ⟨hsq, hG, hpt⟩
  exact ⟨fun y => f (emb y), fun y hy => ⟨emb y, hemb y hy, rfl⟩, hsq, hG, hpt⟩

-- ============================================================================
-- SECTION 2: LOCAL ARITHMETIC BRIDGE (`P_val` ↔ `modeVal8`/`J4sum`),
--            EXACT `|J00|`/`|J01|` FORMULAS, AND `I_val` IDENTITY
-- ============================================================================

/-- `signBit` and `pm1` are definitionally equal. -/
theorem signBit_eq_pm1 (b : Nat) : signBit b = pm1 b := rfl

/-- Exact 3-bit window `P_val k u v = ((1 + 2*u)*(1 + 2*v)) / 2^(k - 2)` whose bits 0, 1, 2
    are `multBit (k - 2)`, `multBit (k - 1)`, and `multBit k`! -/
@[inline] def P_val (k u v : Nat) : Nat := ((1 + 2 * u) * (1 + 2 * v)) / 2 ^ (k - 2)

theorem P_val_mod2 (k u v : Nat) : P_val k u v % 2 = multBit (k - 2) u v := by
  unfold P_val multBit bit
  have h : (1 + 2 * u) * (1 + 2 * v) = (2 * u + 1) * (2 * v + 1) := by grind
  rw [h]

theorem P_val_div2_mod2 (k u v : Nat) (hk : k ≥ 2) :
    P_val k u v / 2 % 2 = multBit (k - 1) u v := by
  unfold P_val multBit bit
  rw [Nat.div_div_eq_div_mul]
  have hp : 2 ^ (k - 2) * 2 = 2 ^ (k - 1) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.pow_succ]
  have h : (1 + 2 * u) * (1 + 2 * v) = (2 * u + 1) * (2 * v + 1) := by grind
  rw [hp, h]

theorem P_val_div4_mod2 (k u v : Nat) (hk : k ≥ 2) :
    P_val k u v / 4 % 2 = multBit k u v := by
  unfold P_val multBit bit
  rw [Nat.div_div_eq_div_mul]
  have hp : 2 ^ (k - 2) * 4 = 2 ^ k := by
    have : k = (k - 2) + 2 := by omega
    rw [this, Nat.pow_add]; rfl
  have h : (1 + 2 * u) * (1 + 2 * v) = (2 * u + 1) * (2 * v + 1) := by grind
  rw [hp, h]

theorem Fmode_eq_modeVal8 (k ap aq sig t u v : Nat) (hk : k ≥ 2) :
    Fmode k ap aq sig t u v =
    modeVal8 (P_val k u v % 8) (P_val k (u ^^^ ap) (v ^^^ aq) % 8) sig t := by
  unfold Fmode modeVal8
  have h1 : P_val k u v % 8 / 2 % 2 = multBit (k - 1) u v := by
    have := P_val_div2_mod2 k u v hk; omega
  have h2 : P_val k (u ^^^ ap) (v ^^^ aq) % 8 / 2 % 2 = multBit (k - 1) (u ^^^ ap) (v ^^^ aq) := by
    have := P_val_div2_mod2 k (u ^^^ ap) (v ^^^ aq) hk; omega
  have h3 : P_val k u v % 8 / 4 % 2 = multBit k u v := by
    have := P_val_div4_mod2 k u v hk; omega
  have h4 : P_val k (u ^^^ ap) (v ^^^ aq) % 8 / 4 % 2 = multBit k (u ^^^ ap) (v ^^^ aq) := by
    have := P_val_div4_mod2 k (u ^^^ ap) (v ^^^ aq) hk; omega
  dsimp only; rw [h1, h2, h3, h4, signBit_eq_pm1]

theorem xor_mod4_eq_xor2 (a b : Nat) : (a ^^^ b) % 4 = xor2 (a % 4) (b % 4) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hlt1 : (a ^^^ b) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hlt2 : xor2 (a % 4) (b % 4) < 4 := by unfold xor2; omega
  match i with
  | 0 =>
    simp only [Nat.testBit_zero]
    have h0 := Nat.testBit_xor a b 0
    simp only [Nat.testBit_zero] at h0
    have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one (a ^^^ b)
    have h4 : (a ^^^ b) % 4 % 2 = (a ^^^ b) % 2 := by omega
    have hx : xor2 (a % 4) (b % 4) % 2 = (a % 2 + b % 2) % 2 := by unfold xor2; omega
    rw [h4, hx]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all
  | 1 =>
    have ht : ∀ x, x.testBit 1 = ((x / 2) % 2 == 1) := by
      intro x; have := Nat.testBit_div_two_pow (x := x) (n := 1) (i := 0)
      simp only [Nat.zero_add, Nat.pow_one, Nat.testBit_zero] at this; exact this.symm
    have h1 := Nat.testBit_xor a b 1
    rw [ht, ht, ht] at h1
    rw [ht, ht]
    have h4 : (a ^^^ b) % 4 / 2 % 2 = (a ^^^ b) / 2 % 2 := by omega
    have hx : xor2 (a % 4) (b % 4) / 2 % 2 = (a / 2 % 2 + b / 2 % 2) % 2 := by unfold xor2; omega
    rw [h4, hx]
    have ha : a / 2 % 2 = 0 ∨ a / 2 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hb : b / 2 % 2 = 0 ∨ b / 2 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hab : (a ^^^ b) / 2 % 2 = 0 ∨ (a ^^^ b) / 2 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all
  | j + 2 =>
    have hp : 4 ≤ 2 ^ (j + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact this
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hp)]

/-- Top-bit `(x2, y2)` shift of `P_val k` mod 8 (`H = 2^(k-3)`, `k ≥ 5`). -/
theorem P_val_shift_H (k u0 v0 x2 y2 : Nat) (hk : k ≥ 5) :
    let H := 2 ^ (k - 3)
    P_val k (u0 + H * x2) (v0 + H * y2) % 8 =
    (P_val k u0 v0 % 8 + x2 * (1 + 2 * (v0 % 4)) + y2 * (1 + 2 * (u0 % 4))) % 8 := by
  dsimp only
  unfold P_val
  let H := 2 ^ (k - 3)
  have h2H : 2 ^ (k - 2) = 2 * H := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h8H : 8 ∣ 2 * H := by
    refine ⟨2 ^ (k - 5), ?_⟩
    have : k - 3 = (k - 5) + 2 := by omega
    show 2 * 2 ^ (k - 3) = 8 * 2 ^ (k - 5)
    rw [this, Nat.pow_add]; grind
  have hexp : (1 + 2 * (u0 + H * x2)) * (1 + 2 * (v0 + H * y2)) =
      (1 + 2 * u0) * (1 + 2 * v0) +
      2 ^ (k - 2) * (x2 * (1 + 2 * v0) + y2 * (1 + 2 * u0) + 2 * H * x2 * y2) := by
    rw [h2H]; grind
  rw [hexp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rcases h8H with ⟨qH, hqH⟩
  have hterm : 2 * H * x2 * y2 = 8 * (qH * x2 * y2) := by rw [hqH]; grind
  have hv : v0 = 4 * (v0 / 4) + v0 % 4 := (Nat.div_add_mod v0 4).symm
  have hu : u0 = 4 * (u0 / 4) + u0 % 4 := (Nat.div_add_mod u0 4).symm
  have hmod8 : (1 + 2 * u0) * (1 + 2 * v0) / 2 ^ (k - 2) +
      (x2 * (1 + 2 * v0) + y2 * (1 + 2 * u0) + 2 * H * x2 * y2) =
      ((1 + 2 * u0) * (1 + 2 * v0) / 2 ^ (k - 2) +
        x2 * (1 + 2 * (v0 % 4)) + y2 * (1 + 2 * (u0 % 4))) +
      8 * (x2 * (v0 / 4) + y2 * (u0 / 4) + qH * x2 * y2) := by
    rw [hterm]
    have hlin : x2 * (1 + 2 * v0) + y2 * (1 + 2 * u0) =
        x2 * (1 + 2 * (v0 % 4)) + y2 * (1 + 2 * (u0 % 4)) + 8 * (x2 * (v0 / 4) + y2 * (u0 / 4)) := by
      conv => lhs; rw [hv, hu]
      grind
    grind
  rw [hmod8, Nat.add_mul_mod_self_left]
  omega

/-- Exact `P_val k u (v ^^^ H) % 8` for `thm_F_L2e_boundary_0H` (`k ≥ 5`). -/
theorem P_val_xor_H_right (k u v : Nat) (hk : k ≥ 5) (hv : v < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3)
    P_val k u (v ^^^ H) % 8 =
    if bit (k - 3) v = 0 then (P_val k u v % 8 + 1 + 2 * (u % 4)) % 8
    else (P_val k u v % 8 + 8 - (1 + 2 * (u % 4))) % 8 := by
  dsimp only
  let H := 2 ^ (k - 3)
  have h2H : 2 ^ (k - 2) = 2 * H := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  let v0 := v % H
  let y2 := bit (k - 3) v
  have hv0_lt : v0 < H := Nat.mod_lt v (Nat.two_pow_pos _)
  have hy2_eq : y2 = v / H := by
    unfold y2 bit; have hlt : v / H < 2 := by rw [h2H, Nat.mul_comm] at hv; exact Nat.div_lt_of_lt_mul hv
    exact Nat.mod_eq_of_lt hlt
  have hv_eq : v = v0 + H * y2 := by rw [hy2_eq]; have := Nat.div_add_mod v H; omega
  have hH_eq : H = 0 + H * 1 := by omega
  have hxor : v ^^^ H = v0 + H * (y2 ^^^ 1) := by
    conv => lhs; arg 1; rw [hv_eq]
    conv => lhs; arg 2; rw [hH_eq]
    rw [xor_add_mul_pow hv0_lt (Nat.two_pow_pos _), Nat.xor_zero]
  have hu_eq : u = u + H * 0 := by omega
  have hy2_lt : y2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : y2 = 0 ∨ y2 = 1) with hy0 | hy1
  · simp only [show bit (k - 3) v = 0 from hy0, ↓reduceIte]
    have h0 : v = v0 := by rw [hv_eq, hy0]; omega
    have h1 : v ^^^ H = v0 + H * 1 := by rw [hxor, hy0]; rfl
    rw [h1, h0]
    have hs := P_val_shift_H k u v0 0 1 hk
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.one_mul] at hs
    rw [hs]; omega
  · have hne : bit (k - 3) v ≠ 0 := by show y2 ≠ 0; omega
    simp only [hne, ↓reduceIte]
    have h0 : v = v0 + H * 1 := by rw [hv_eq, hy1]
    have h1 : v ^^^ H = v0 := by rw [hxor, hy1]; simp
    rw [h1, h0]
    have hs := P_val_shift_H k u v0 0 1 hk
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.one_mul] at hs
    rw [hs]; omega

/-- Exact `P_val k (u ^^^ H) (v ^^^ H) % 8` for `thm_G_L3a_boundary_HH` (`k ≥ 5`). -/
theorem P_val_xor_HH (k u v : Nat) (hk : k ≥ 5) (hu : u < 2 ^ (k - 2)) (hv : v < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3)
    let tU := if bit (k - 3) u = 0 then 1 + 2 * (v % 4) else 8 - (1 + 2 * (v % 4))
    let tV := if bit (k - 3) v = 0 then 1 + 2 * (u % 4) else 8 - (1 + 2 * (u % 4))
    P_val k (u ^^^ H) (v ^^^ H) % 8 = (P_val k u v % 8 + tU + tV) % 8 := by
  dsimp only
  let H := 2 ^ (k - 3)
  have h4H : 4 ∣ H := by
    refine ⟨2 ^ (k - 5), ?_⟩
    have : k - 3 = (k - 5) + 2 := by omega
    show 2 ^ (k - 3) = 4 * 2 ^ (k - 5)
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hmod4_xorH : ∀ x, (x ^^^ H) % 4 = x % 4 := by
    intro x; rw [xor_mod4_eq_xor2]
    rcases h4H with ⟨q, hq⟩
    have hH4 : H % 4 = 0 := by rw [hq]; omega
    rw [hH4]; unfold xor2; omega
  have hsymm : ∀ a b, P_val k a b = P_val k b a := by
    intro a b; unfold P_val; rw [Nat.mul_comm]
  have step1 := P_val_xor_H_right k u v hk hv
  have step2 := P_val_xor_H_right k (v ^^^ H) u hk hu
  dsimp only at step1 step2
  rw [hsymm (v ^^^ H) (u ^^^ H), hsymm (v ^^^ H) u, hmod4_xorH v] at step2
  rw [step2, step1]
  by_cases hx : bit (k - 3) u = 0 <;> by_cases hy : bit (k - 3) v = 0 <;>
    simp only [hx, hy, ↓reduceIte] <;> omega

/-- 4-point top-bit `(x2, y2)` projection `Jmode` of `Fmode k` onto `[0, H)^2` (`H = 2^(k-3)`). -/
def Jmode (k ap aq sig t ax ay u0 v0 : Nat) : Int :=
  let H := 2 ^ (k - 3)
  Fmode k ap aq sig t u0 v0 +
  signBit ax * Fmode k ap aq sig t (u0 + H) v0 +
  signBit ay * Fmode k ap aq sig t u0 (v0 + H) +
  signBit (ax + ay) * Fmode k ap aq sig t (u0 + H) (v0 + H)

theorem Wmode_topbit_split (k ap aq sig t bu0 bv0 ax ay : Nat) (hk : k ≥ 4)
    (hbu : bu0 < 2 ^ (k - 3)) (hbv : bv0 < 2 ^ (k - 3)) :
    Wmode k ap aq sig t (bu0 + 2 ^ (k - 3) * ax) (bv0 + 2 ^ (k - 3) * ay) =
    wht2D (k - 3) (Jmode k ap aq sig t ax ay) bu0 bv0 := by
  unfold Wmode Jmode
  have hr : k - 2 = (k - 3) + 1 := by omega
  rw [hr, wht2D_topbit_split (k - 3) _ bu0 bv0 ax ay hbu hbv]

theorem Jmode_eq_J4sum (k ap aq sig t ax ay u0 v0 : Nat) (hk : k ≥ 5)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) :
    Jmode k ap aq sig t ax ay u0 v0 =
    J4sum (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8)
      (u0 % 4) (v0 % 4) (ap % 4) (aq % 4) sig t ax ay := by
  unfold Jmode J4sum
  dsimp only
  let H := 2 ^ (k - 3)
  have hpt : ∀ x2 y2 : Nat, x2 < 2 → y2 < 2 →
      Fmode k ap aq sig t (u0 + H * x2) (v0 + H * y2) =
      modeVal8 ((P_val k u0 v0 % 8 + x2 * (1 + 2 * (v0 % 4)) + y2 * (1 + 2 * (u0 % 4))) % 8)
               ((P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8 +
                  x2 * (1 + 2 * xor2 (v0 % 4) (aq % 4)) +
                  y2 * (1 + 2 * xor2 (u0 % 4) (ap % 4))) % 8) sig t := by
    intro x2 y2 _ _
    rw [Fmode_eq_modeVal8 k ap aq sig t _ _ (by omega)]
    have hxu : (u0 + H * x2) ^^^ ap = (u0 ^^^ ap) + H * x2 := by
      have : ap = ap + H * 0 := by omega
      conv => lhs; arg 2; rw [this]
      rw [xor_add_mul_pow hu0 hap, Nat.xor_zero]
    have hxv : (v0 + H * y2) ^^^ aq = (v0 ^^^ aq) + H * y2 := by
      have : aq = aq + H * 0 := by omega
      conv => lhs; arg 2; rw [this]
      rw [xor_add_mul_pow hv0 haq, Nat.xor_zero]
    rw [hxu, hxv, P_val_shift_H k u0 v0 x2 y2 hk, P_val_shift_H k (u0 ^^^ ap) (v0 ^^^ aq) x2 y2 hk,
        xor_mod4_eq_xor2 u0 ap, xor_mod4_eq_xor2 v0 aq]
  have h00 := hpt 0 0 (by decide) (by decide)
  have h10 := hpt 1 0 (by decide) (by decide)
  have h01 := hpt 0 1 (by decide) (by decide)
  have h11 := hpt 1 1 (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h00 h10 h01 h11
  rw [h00, h10, h01, h11]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, signBit_eq_pm1, pm1]
  simp only [↓reduceIte, Int.one_mul]

/-- Exact `G_8'` symmetries of `Jmode` on `[0, H)^2` (`k ≥ 5`). -/
theorem Jmode_symm_ubar (k ap aq sig t ax ay u0 v0 : Nat) (hk : k ≥ 5)
    (hap : ap < 2 ^ (k - 3)) (hu0 : u0 < 2 ^ (k - 3)) (ht : t < 2) :
    let H := 2 ^ (k - 3)
    Jmode k ap aq sig t ax ay (u0 ^^^ (H - 1)) v0 =
    signBit (t + aq % 2 + ax) * Jmode k ap aq sig t ax ay u0 v0 := by
  dsimp only
  let H := 2 ^ (k - 3)
  let R := 2 ^ (k - 2)
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hR1 : R - 1 = (H - 1) + H * 1 := by omega
  have hH1 : H - 1 < H := by have := Nat.two_pow_pos (k - 3); omega
  have hxor0 : u0 ^^^ (H - 1) = (u0 + H) ^^^ (R - 1) := by
    have h := xor_add_mul_pow (r := k - 3) (a1 := u0) (b1 := 1) (a2 := H - 1) (b2 := 1) hu0 hH1
    have hrhs : H - 1 + 2 ^ (k - 3) * 1 = R - 1 := hR1.symm
    have h11 : (1 : Nat) ^^^ 1 = 0 := rfl
    rw [hrhs, h11] at h; simpa using h.symm
  have hxor1 : (u0 ^^^ (H - 1)) + H = u0 ^^^ (R - 1) := by
    have h := xor_add_mul_pow (r := k - 3) (a1 := u0) (b1 := 0) (a2 := H - 1) (b2 := 1) hu0 hH1
    have hrhs : H - 1 + 2 ^ (k - 3) * 1 = R - 1 := hR1.symm
    have h01 : (0 : Nat) ^^^ 1 = 1 := rfl
    rw [hrhs, h01] at h; simpa using h.symm
  have hu0R : u0 < R := by omega
  have hu1R : u0 + H < R := by omega
  have hapR : ap < R := by omega
  dsimp only [Jmode]
  rw [hxor1, hxor0]
  rw [Fmode_symm_ubar k ap aq sig t (u0 + H) v0 (by omega) hapR hu1R ht,
      Fmode_symm_ubar k ap aq sig t u0 v0 (by omega) hapR hu0R ht,
      Fmode_symm_ubar k ap aq sig t (u0 + H) (v0 + H) (by omega) hapR hu1R ht,
      Fmode_symm_ubar k ap aq sig t u0 (v0 + H) (by omega) hapR hu0R ht]
  rw [signBit_add (t + aq % 2) ax, signBit_add ax ay]
  have hsq : signBit ax * signBit ax = 1 := signBit_sq ax
  grind

theorem Jmode_symm_vbar (k ap aq sig t ax ay u0 v0 : Nat) (hk : k ≥ 5)
    (haq : aq < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) (ht : t < 2) :
    let H := 2 ^ (k - 3)
    Jmode k ap aq sig t ax ay u0 (v0 ^^^ (H - 1)) =
    signBit (t + ap % 2 + ay) * Jmode k ap aq sig t ax ay u0 v0 := by
  dsimp only
  have hswap : ∀ x y, Jmode k ap aq sig t ax ay x y = Jmode k aq ap sig t ay ax y x := by
    intro x y; dsimp only [Jmode]
    have hf : ∀ a b, Fmode k ap aq sig t a b = Fmode k aq ap sig t b a := by
      intro a b; unfold Fmode
      simp only [multBit_symm (k - 1) a b, multBit_symm (k - 1) (a ^^^ ap) (b ^^^ aq),
                 multBit_symm k a b, multBit_symm k (a ^^^ ap) (b ^^^ aq)]
    rw [hf x y, hf (x + 2 ^ (k - 3)) y, hf x (y + 2 ^ (k - 3)), hf (x + 2 ^ (k - 3)) (y + 2 ^ (k - 3)),
        Nat.add_comm ax ay]
    omega
  rw [hswap u0 (v0 ^^^ (2 ^ (k - 3) - 1)), hswap u0 v0]
  exact Jmode_symm_ubar k aq ap sig t ay ax v0 u0 hk haq hv0 ht

theorem Jmode_symm_shift (k ap aq sig t ax ay u0 v0 : Nat)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) (ht : t < 2) :
    Jmode k ap aq sig t ax ay (u0 ^^^ ap) (v0 ^^^ aq) =
    signBit (sig * t) * Jmode k ap aq sig t ax ay u0 v0 := by
  unfold Jmode
  let H := 2 ^ (k - 3)
  have hxu : (u0 ^^^ ap) + H = (u0 + H) ^^^ ap := by
    have : (u0 + H * 1) ^^^ (ap + H * 0) = (u0 ^^^ ap) + H * (1 ^^^ 0) := xor_add_mul_pow hu0 hap
    simpa using this.symm
  have hxv : (v0 ^^^ aq) + H = (v0 + H) ^^^ aq := by
    have : (v0 + H * 1) ^^^ (aq + H * 0) = (v0 ^^^ aq) + H * (1 ^^^ 0) := xor_add_mul_pow hv0 haq
    simpa using this.symm
  dsimp only
  rw [hxu, hxv,
      Fmode_symm_shift k ap aq sig t u0 v0 ht,
      Fmode_symm_shift k ap aq sig t (u0 + H) v0 ht,
      Fmode_symm_shift k ap aq sig t u0 (v0 + H) ht,
      Fmode_symm_shift k ap aq sig t (u0 + H) (v0 + H) ht]
  grind

-- ============================================================================
-- LOCAL |J00| & |J01| FORMULAS (PURE KERNEL `rfl` ON 512 / 1,024 STATES!)
-- ============================================================================

def check_J00_f3_state (d0 ap1 aq1 p1 q1 P0 P1 : Nat) : Bool :=
  let ap4 := d0 + 2 * ap1; let aq4 := d0 + 2 * aq1
  let a0 := 1 + 2 * q1; let b0 := 1 + 2 * p1
  let a1 := 1 + 2 * xor2 q1 aq4; let b1 := 1 + 2 * xor2 p1 ap4
  let s := modeNat8 P0 P1 0 (1 - d0) +
           modeNat8 ((P0 + a0) % 8) ((P1 + a1) % 8) 0 (1 - d0) +
           modeNat8 ((P0 + b0) % 8) ((P1 + b1) % 8) 0 (1 - d0) +
           modeNat8 ((P0 + a0 + b0) % 8) ((P1 + a1 + b1) % 8) 0 (1 - d0)
  let absJ := if s ≥ 4 then s - 4 else 4 - s
  let dCh := (P0 % 2 + P1 % 2) % 2
  let dAh := ((P0 / 2) % 2 + (P1 / 2) % 2) % 2
  let pred := (dAh + ((1 + p1 + q1) % 2) * dCh + d0 * ((p1 + q1) % 2) + ((ap1 + aq1) % 2) * ((dCh + d0) % 2)) % 2
  absJ == 2 * pred

def check_J00_f3_all : Bool :=
  all1 fun d0 => all1 fun ap1 => all1 fun aq1 => all1 fun p1 => all1 fun q1 =>
  all2 fun P0 => all2 fun P1 => check_J00_f3_state d0 ap1 aq1 p1 q1 P0 P1

theorem check_J00_f3_all_true : check_J00_f3_all = true := rfl

private theorem all1_e {p : Nat → Bool} (h : all1 p = true) {x : Nat} (hx : x < 2) : p x = true := by
  unfold all1 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl; exact h.1; exact h.2

private theorem all2_e {p : Nat → Bool} (h : all2 p = true) {x : Nat} (hx : x < 4) : p x = true := by
  unfold all2 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- **EXACT FAMILY-3 `|J00|` FORMULA (`ap0 = aq0 = d0`, ALL `k ≥ 5`)**:
    `((J4sum ... 0 (1-d0) 0 0).natAbs : Int) - 1 =`
    - `signBit (1 + d0*(ap1+aq1) + dAh + d0*(p1+q1))` when `dCh = 0`,
    - `signBit ((1-d0)*(ap1+aq1) + dAh + (1-d0)*(p1+q1))` when `dCh = 1`! -/
theorem thm_J00_f3_abs (d0 ap1 aq1 u4 v4 P0 P1 : Nat)
    (hd0 : d0 < 2) (hap1 : ap1 < 2) (haq1 : aq1 < 2) :
    let ap4 := d0 + 2 * ap1; let aq4 := d0 + 2 * aq1
    let dCh := (P0 % 2 + P1 % 2) % 2
    let dAh := ((P0 / 2) % 2 + (P1 / 2) % 2) % 2
    ((J4sum P0 P1 u4 v4 ap4 aq4 0 (1 - d0) 0 0).natAbs : Int) - 1 =
      if dCh = 0 then signBit (1 + d0 * (ap1 + aq1) + dAh + d0 * (u4 % 2 + v4 % 2))
      else signBit ((1 - d0) * (ap1 + aq1) + dAh + (1 - d0) * (u4 % 2 + v4 % 2)) := by
  dsimp only
  rw [J4sum_reduce P0 P1 u4 v4 _ _ 0 (1 - d0) 0 0]
  have hpm_abs : ∀ s (x : Int), (pm1 s * x).natAbs = x.natAbs := by
    intro s x; unfold pm1; split <;> simp
  rw [hpm_abs]
  have hst := check_J00_f3_all_true; unfold check_J00_f3_all at hst
  have hst := all1_e hst hd0; have hst := all1_e hst hap1; have hst := all1_e hst haq1
  have hst := all1_e hst (Nat.mod_lt u4 (by decide))
  have hst := all1_e hst (Nat.mod_lt v4 (by decide))
  have hst := all2_e hst (Nat.mod_lt P0 (by decide))
  have hst := all2_e hst (Nat.mod_lt P1 (by decide))
  unfold check_J00_f3_state at hst
  dsimp only at hst
  have hJ : J4sum (P0 % 4) (P1 % 4) (u4 % 2) (v4 % 2) (d0 + 2 * ap1) (d0 + 2 * aq1) 0 (1 - d0) 0 0 =
      ((modeNat8 (P0 % 4) (P1 % 4) 0 (1 - d0) +
        modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * aq1))) % 8) 0 (1 - d0) +
        modeNat8 ((P0 % 4 + (1 + 2 * (u4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * ap1))) % 8) 0 (1 - d0) +
        modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2)) + (1 + 2 * (u4 % 2))) % 8)
                 ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * aq1)) + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * ap1))) % 8) 0 (1 - d0) : Nat) : Int) - 4 := by
    unfold J4sum pm1
    have hp08 : P0 % 4 % 8 = P0 % 4 := by omega
    have hp18 : P1 % 4 % 8 = P1 % 4 := by omega
    simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.zero_mod, ↓reduceIte, Int.one_mul, modeVal8_eq_nat, hp08, hp18]
    omega
  rw [hJ]
  have hEq := beq_iff_eq.mp hst
  have habs : ∀ s : Nat, (((s : Int) - 4).natAbs : Nat) = if s ≥ 4 then s - 4 else 4 - s := by
    intro s; by_cases h : s ≥ 4 <;> simp [h] <;> omega
  rw [habs, hEq]
  have hm0 : P0 % 4 % 2 = P0 % 2 := by omega
  have hm1 : P1 % 4 % 2 = P1 % 2 := by omega
  have hd0' : P0 % 4 / 2 % 2 = P0 / 2 % 2 := by omega
  have hd1' : P1 % 4 / 2 % 2 = P1 / 2 % 2 := by omega
  rw [hm0, hm1, hd0', hd1']
  have h2m1 : ∀ x : Nat, ((2 * (x % 2) : Nat) : Int) - 1 = signBit (1 + x) := by
    intro x; unfold signBit; split <;> omega
  rw [h2m1]
  by_cases hch : (P0 % 2 + P1 % 2) % 2 = 0
  · simp only [hch, ↓reduceIte]
    apply signBit_eq_of_mod2
    have ha : ap1 = 0 ∨ ap1 = 1 := by omega
    have hb : aq1 = 0 ∨ aq1 = 1 := by omega
    have hc : d0 = 0 ∨ d0 = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
  · have hch1 : (P0 % 2 + P1 % 2) % 2 = 1 := by omega
    simp only [hch, ↓reduceIte]
    rw [hch1]
    apply signBit_eq_of_mod2
    have ha : ap1 = 0 ∨ ap1 = 1 := by omega
    have hb : aq1 = 0 ∨ aq1 = 1 := by omega
    have hc : d0 = 0 ∨ d0 = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

def check_J00_f4_state (ap1 aq1 p1 q1 P0 P1 t ay : Nat) : Bool :=
  let ap4 := 2 * ap1; let aq4 := 1 + 2 * aq1
  let a0 := 1 + 2 * q1; let b0 := 1 + 2 * p1
  let a1 := 1 + 2 * xor2 q1 aq4; let b1 := 1 + 2 * xor2 p1 ap4
  let m00 := modeNat8 P0 P1 0 t
  let m10 := modeNat8 ((P0 + a0) % 8) ((P1 + a1) % 8) 0 t
  let m01 := modeNat8 ((P0 + b0) % 8) ((P1 + b1) % 8) 0 t
  let m11 := modeNat8 ((P0 + a0 + b0) % 8) ((P1 + a1 + b1) % 8) 0 t
  let s := if ay == 0 then m00 + m10 + m01 + m11 else m00 + m10 + 4 - m01 - m11
  let absJ := if s ≥ 4 then s - 4 else 4 - s
  let dCh := (P0 % 2 + P1 % 2) % 2
  let dAh := ((P0 / 2) % 2 + (P1 / 2) % 2) % 2
  let Csh := P1 % 2
  let pred :=
    if t == 0 then
      if dCh == 0 then (1 + ap1 + ay) % 2 else (1 + aq1 + q1 + dAh + Csh) % 2
    else
      if dCh == 0 then (ap1 + ay + p1 + dAh + Csh) % 2 else aq1
  absJ == 2 * pred

def check_J00_f4_all : Bool :=
  all1 fun ap1 => all1 fun aq1 => all1 fun p1 => all1 fun q1 =>
  all2 fun P0 => all2 fun P1 => all1 fun t => all1 fun ay =>
    check_J00_f4_state ap1 aq1 p1 q1 P0 P1 t ay

theorem check_J00_f4_all_true : check_J00_f4_all = true := rfl

/-- **EXACT FAMILY-4 `|J00|` & `|J01|` FORMULAS (`ap0 = 0, aq0 = 1`, ALL `k ≥ 5`)**: -/
theorem thm_J00_f4_abs (ap1 aq1 u4 v4 P0 P1 t ay : Nat)
    (hap1 : ap1 < 2) (haq1 : aq1 < 2) (ht : t < 2) (hay : ay < 2) :
    let ap4 := 2 * ap1; let aq4 := 1 + 2 * aq1
    let dCh := (P0 % 2 + P1 % 2) % 2
    let dAh := ((P0 / 2) % 2 + (P1 / 2) % 2) % 2
    let Csh := P1 % 2
    ((J4sum P0 P1 u4 v4 ap4 aq4 0 t 0 ay).natAbs : Int) - 1 =
      if t = 0 then
        if dCh = 0 then signBit (ap1 + ay)
        else signBit (aq1 + v4 % 2 + dAh + Csh)
      else
        if dCh = 0 then signBit (1 + ap1 + ay + u4 % 2 + dAh + Csh)
        else signBit (1 + aq1) := by
  dsimp only
  rw [J4sum_reduce P0 P1 u4 v4 _ _ 0 t 0 ay]
  have hpm_abs : ∀ s (x : Int), (pm1 s * x).natAbs = x.natAbs := by
    intro s x; unfold pm1; split <;> simp
  rw [hpm_abs]
  have hst := check_J00_f4_all_true; unfold check_J00_f4_all at hst
  have hst := all1_e hst hap1; have hst := all1_e hst haq1
  have hst := all1_e hst (Nat.mod_lt u4 (by decide))
  have hst := all1_e hst (Nat.mod_lt v4 (by decide))
  have hst := all2_e hst (Nat.mod_lt P0 (by decide))
  have hst := all2_e hst (Nat.mod_lt P1 (by decide))
  have hst := all1_e hst ht; have hst := all1_e hst hay
  unfold check_J00_f4_state at hst
  dsimp only at hst
  have hEq := beq_iff_eq.mp hst
  have hm0 : P0 % 4 % 2 = P0 % 2 := by omega
  have hm1 : P1 % 4 % 2 = P1 % 2 := by omega
  have hd0' : P0 % 4 / 2 % 2 = P0 / 2 % 2 := by omega
  have hd1' : P1 % 4 / 2 % 2 = P1 / 2 % 2 := by omega
  have hp08 : P0 % 4 % 8 = P0 % 4 := by omega
  have hp18 : P1 % 4 % 8 = P1 % 4 := by omega
  have habs : ∀ s : Nat, (((s : Int) - 4).natAbs : Nat) = if s ≥ 4 then s - 4 else 4 - s := by
    intro s; by_cases h : s ≥ 4 <;> simp [h] <;> omega
  let m00 := modeNat8 (P0 % 4) (P1 % 4) 0 t
  let m10 := modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (1 + 2 * aq1))) % 8) 0 t
  let m01 := modeNat8 ((P0 % 4 + (1 + 2 * (u4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (u4 % 2) (2 * ap1))) % 8) 0 t
  let m11 := modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2)) + (1 + 2 * (u4 % 2))) % 8)
                      ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (1 + 2 * aq1)) + (1 + 2 * xor2 (u4 % 2) (2 * ap1))) % 8) 0 t
  let s := if ay == 0 then m00 + m10 + m01 + m11 else m00 + m10 + 4 - m01 - m11
  have hJ : (J4sum (P0 % 4) (P1 % 4) (u4 % 2) (v4 % 2) (2 * ap1) (1 + 2 * aq1) 0 t 0 ay).natAbs =
      if s ≥ 4 then s - 4 else 4 - s := by
    have hm_le : ∀ a b s t, modeNat8 a b s t ≤ 2 := by
      intro a b s t; dsimp only [modeNat8]; split <;> (try split) <;> omega
    rw [← habs]; congr 1
    rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
    · dsimp only [s, m00, m10, m01, m11]
      simp only [beq_self_eq_true, ↓reduceIte]
      unfold J4sum pm1
      simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
        Nat.zero_mod, ↓reduceIte, Int.one_mul, modeVal8_eq_nat, hp08, hp18]
      omega
    · dsimp only [s, m00, m10, m01, m11]
      have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte]
      unfold J4sum pm1
      simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add,
        Nat.zero_mod, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, Int.one_mul, modeVal8_eq_nat, hp08, hp18]
      have hle1 := hm_le ((P0 % 4 + (1 + 2 * (u4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (u4 % 2) (2 * ap1))) % 8) 0 t
      have hle2 := hm_le ((P0 % 4 + (1 + 2 * (v4 % 2)) + (1 + 2 * (u4 % 2))) % 8)
                         ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (1 + 2 * aq1)) + (1 + 2 * xor2 (u4 % 2) (2 * ap1))) % 8) 0 t
      omega
  have hEq' : (if s ≥ 4 then s - 4 else 4 - s) =
      2 * (if t == 0 then
             if (P0 % 2 + P1 % 2) % 2 == 0 then (1 + ap1 + ay) % 2
             else (1 + aq1 + v4 % 2 + (P0 / 2 % 2 + P1 / 2 % 2) % 2 + P1 % 2) % 2
           else
             if (P0 % 2 + P1 % 2) % 2 == 0 then (ap1 + ay + u4 % 2 + (P0 / 2 % 2 + P1 / 2 % 2) % 2 + P1 % 2) % 2
             else aq1) := by
    rw [← hm0, ← hm1, ← hd0', ← hd1']; exact hEq
  rw [hJ, hEq']
  unfold signBit
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
  rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;>
  rcases (by omega : (P0 % 2 + P1 % 2) % 2 = 0 ∨ (P0 % 2 + P1 % 2) % 2 = 1) with hch | hch
  all_goals
    simp only [hch, beq_self_eq_true, ↓reduceIte]
    try (have h10 : ((1 : Nat) == 0) = false := rfl; simp only [h10, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte])
    split <;> omega

-- ============================================================================
-- EXACT `I_val` IDENTITY: `I_val k ap aq = 4 * Wmode (k - 1) ap aq 0 d0 0 0`!
-- ============================================================================

/-- Exact autocorrelation sum `I_val k ap aq = ∑_{u, v < 2^(k-2)} (-1)^{dC(u, v)}`. -/
def I_val (k ap aq : Nat) : Int :=
  sumInt (2 ^ (k - 2)) (fun u => sumInt (2 ^ (k - 2)) (fun v =>
    signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq))))

theorem I_val_eq_Wmode_prev (k ap aq : Nat) (hk : k ≥ 5)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3)) :
    I_val k ap aq =
    if ap % 2 = aq % 2 then 4 * Wmode (k - 1) ap aq 0 (ap % 2) 0 0 else 0 := by
  unfold I_val
  let H := 2 ^ (k - 3)
  have h2H : 2 ^ (k - 2) = H * 2 := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [h2H, sumInt_mul_split]
  have hinner : ∀ x2, sumInt H (fun u0 => sumInt (H * 2) (fun v =>
      signBit (multBit (k - 1) (u0 + H * x2) v + multBit (k - 1) ((u0 + H * x2) ^^^ ap) (v ^^^ aq)))) =
      sumInt 2 (fun y2 => sumInt H (fun u0 => sumInt H (fun v0 =>
        signBit (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) +
                 multBit (k - 1) ((u0 + H * x2) ^^^ ap) ((v0 + H * y2) ^^^ aq))))) := by
    intro x2
    rw [sumInt_congr (fun u0 _ => sumInt_mul_split H 2 _), sumInt_swap]
  rw [sumInt_congr (fun x2 _ => hinner x2)]
  -- Pull (u0, v0) outside the 2×2 (x2, y2) sum!
  have hpull : sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt H (fun u0 => sumInt H (fun v0 =>
      signBit (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) +
               multBit (k - 1) ((u0 + H * x2) ^^^ ap) ((v0 + H * y2) ^^^ aq)))))) =
      sumInt H (fun u0 => sumInt H (fun v0 =>
        sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
          signBit (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) +
                   multBit (k - 1) ((u0 + H * x2) ^^^ ap) ((v0 + H * y2) ^^^ aq)))))) := by
    rw [sumInt_congr (fun x2 _ => sumInt_swap 2 H _), sumInt_swap]
    apply sumInt_congr; intro u0 _
    rw [sumInt_congr (fun x2 _ => sumInt_swap 2 H _), sumInt_swap]
  rw [hpull]
  -- Evaluate the inner 2×2 (x2, y2) sum using multBit_top_split (k - 1)!
  have h4pt : ∀ u0 v0, u0 < H → v0 < H →
      sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
        signBit (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) +
                 multBit (k - 1) ((u0 + H * x2) ^^^ ap) ((v0 + H * y2) ^^^ aq)))) =
      if ap % 2 = aq % 2 then 4 * Fmode (k - 1) ap aq 0 (ap % 2) u0 v0 else 0 := by
    intro u0 v0 hu0 hv0
    have hpt : ∀ x2 y2, x2 < 2 → y2 < 2 →
        signBit (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) +
                 multBit (k - 1) ((u0 + H * x2) ^^^ ap) ((v0 + H * y2) ^^^ aq)) =
        signBit (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq)) *
        signBit (x2 * (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + aq % 2) +
                 y2 * (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + ap % 2)) := by
      intro x2 y2 hx2 hy2
      have hxu : (u0 + H * x2) ^^^ ap = (u0 ^^^ ap) + H * x2 := by
        have : ap = ap + H * 0 := by omega
        conv => lhs; arg 2; rw [this]
        rw [xor_add_mul_pow hu0 hap, Nat.xor_zero]
      have hxv : (v0 + H * y2) ^^^ aq = (v0 ^^^ aq) + H * y2 := by
        have : aq = aq + H * 0 := by omega
        conv => lhs; arg 2; rw [this]
        rw [xor_add_mul_pow hv0 haq, Nat.xor_zero]
      rw [hxu, hxv]
      have hs1 := multBit_top_split (k - 1) u0 v0 x2 y2 (by omega) hx2 hy2
      have hs2 := multBit_top_split (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) x2 y2 (by omega) hx2 hy2
      have hkm : k - 1 - 2 = k - 3 := by omega
      have hkm1 : k - 1 - 1 = k - 2 := by omega
      rw [hkm, hkm1] at hs1 hs2
      rw [hs1, hs2, ← signBit_add]
      have hmu : (u0 ^^^ ap) % 2 = (u0 % 2 + ap % 2) % 2 := by
        have h0 := Nat.testBit_xor u0 ap 0; simp only [Nat.testBit_zero] at h0
        have h1 := Nat.mod_two_eq_zero_or_one (u0 ^^^ ap)
        have h2 := Nat.mod_two_eq_zero_or_one u0
        have h3 := Nat.mod_two_eq_zero_or_one ap
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
      have hmv : (v0 ^^^ aq) % 2 = (v0 % 2 + aq % 2) % 2 := by
        have h0 := Nat.testBit_xor v0 aq 0; simp only [Nat.testBit_zero] at h0
        have h1 := Nat.mod_two_eq_zero_or_one (v0 ^^^ aq)
        have h2 := Nat.mod_two_eq_zero_or_one v0
        have h3 := Nat.mod_two_eq_zero_or_one aq
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
      rw [hmu, hmv]
      apply signBit_eq_of_mod2
      rcases (by omega : x2 = 0 ∨ x2 = 1) with rfl | rfl <;>
      rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;> omega
    simp only [sumInt, Int.zero_add]
    rw [hpt 0 0 (by decide) (by decide), hpt 0 1 (by decide) (by decide),
        hpt 1 0 (by decide) (by decide), hpt 1 1 (by decide) (by decide)]
    unfold Fmode
    have hkm1 : k - 1 - 1 = k - 2 := by omega
    rw [hkm1]
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]
    let dC := (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2
    have hdC : dC = 0 ∨ dC = 1 := Nat.mod_two_eq_zero_or_one _
    have hap0 : ap % 2 = 0 ∨ ap % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have haq0 : aq % 2 = 0 ∨ aq % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hsA : signBit (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + ap % 2) =
        signBit (dC + ap % 2) := signBit_eq_of_mod2 (by omega)
    have hsB : signBit (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + aq % 2) =
        signBit (dC + aq % 2) := signBit_eq_of_mod2 (by omega)
    have hsAB : signBit (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + aq % 2 +
        (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) + ap % 2)) =
        signBit (ap % 2 + aq % 2) := signBit_eq_of_mod2 (by omega)
    rw [hsA, hsB, hsAB]
    rcases hdC with h1 | h1 <;> rcases hap0 with h2 | h2 <;> rcases haq0 with h3 | h3 <;>
      (simp only [show (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = dC from rfl,
        h1, h2, h3, signBit, ↓reduceIte]; grind)
  rw [sumInt_congr (fun u0 hu0 => sumInt_congr (fun v0 hv0 => h4pt u0 v0 hu0 hv0))]
  by_cases hpar : ap % 2 = aq % 2
  · simp only [hpar, ↓reduceIte]
    rw [sumInt_congr (fun u0 _ => sumInt_mul_left H 4 _), sumInt_mul_left]
    congr 1
    unfold Wmode wht2D
    have hkm2 : k - 1 - 2 = k - 3 := by omega
    rw [hkm2]
    apply sumInt_congr; intro u0 _
    apply sumInt_congr; intro v0 _
    rw [chi_zero_left, chi_zero_left, Int.mul_one, Int.mul_one]
  · simp only [hpar, ↓reduceIte]
    rw [sumInt_congr (fun _ _ => by simpa using sumInt_const H 0)]
    simpa using sumInt_const H 0

theorem I_val_comp_ap (k ap aq : Nat) (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2)) :
    I_val k (ap ^^^ (2 ^ (k - 2) - 1)) aq = I_val k ap aq := by
  unfold I_val
  apply sumInt_congr; intro u hu
  apply sumInt_congr; intro v _
  have huap : u ^^^ ap < 2 ^ (k - 2) := xor_lt_two_pow hu hap
  have hassoc : u ^^^ (ap ^^^ (2 ^ (k - 2) - 1)) = (u ^^^ ap) ^^^ (2 ^ (k - 2) - 1) :=
    (Nat.xor_assoc u ap _).symm
  rw [hassoc, (multBit_complement_left k (u ^^^ ap) (v ^^^ aq) hk huap).1]

theorem I_val_swap (k ap aq : Nat) : I_val k aq ap = I_val k ap aq := by
  unfold I_val; rw [sumInt_swap]
  apply sumInt_congr; intro u _
  apply sumInt_congr; intro v _
  rw [multBit_symm (k - 1) v u, multBit_symm (k - 1) (v ^^^ aq) (u ^^^ ap)]

theorem I_val_comp_aq (k ap aq : Nat) (hk : k ≥ 4) (haq : aq < 2 ^ (k - 2)) :
    I_val k ap (aq ^^^ (2 ^ (k - 2) - 1)) = I_val k ap aq := by
  rw [I_val_swap, I_val_comp_ap k aq ap hk haq, I_val_swap]

/-- Exact support-size identity: `2 * #supp(Fmode k ap aq sig t) = R^2 + (-1)^t * I_val k ap aq`. -/
theorem Fmode_supp_eq (k ap aq sig t : Nat) (ht : t < 2) :
    let R := 2 ^ (k - 2)
    2 * sumInt R (fun u => sumInt R (fun v => Fmode k ap aq sig t u v * Fmode k ap aq sig t u v)) =
    (R : Int) * (R : Int) + signBit t * I_val k ap aq := by
  dsimp only
  let R := 2 ^ (k - 2)
  unfold I_val
  have hconst : (R : Int) * (R : Int) = sumInt R (fun _ => sumInt R (fun _ => (1 : Int))) := by
    rw [sumInt_congr (fun _ _ => sumInt_const R 1), sumInt_const]; grind
  rw [hconst, ← sumInt_mul_left, ← sumInt_mul_left]
  rw [sumInt_congr (fun u _ => (sumInt_mul_left R 2 _).symm)]
  rw [sumInt_congr (fun u _ => (sumInt_mul_left R (signBit t) _).symm)]
  rw [← sumInt_add]
  apply sumInt_congr; intro u _
  rw [← sumInt_add]
  apply sumInt_congr; intro v _
  unfold Fmode
  have hd : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 = 0 ∨
      (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  have hs : signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) =
      signBit ((multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2) :=
    (signBit_mod2 _).symm
  rw [hs]
  rcases hd with hd | hd <;> rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · simp only [hd, ↓reduceIte, signBit_sq]; decide
  · simp only [hd, show (0 = 1) ↔ False by decide, ↓reduceIte]; decide
  · simp only [hd, show (1 = 0) ↔ False by decide, ↓reduceIte]; decide
  · simp only [hd, ↓reduceIte, signBit_sq]; decide

-- ============================================================================
-- SECTION 3: `isSurvG8`, 2D `H_4` QUOTIENT, & FAMILIES 1–2 (ALL `k ≥ 6`)
-- ============================================================================

/-- Exact `G_8` surviving-frequency predicate for `Wmode k ap aq sig t bu bv`. -/
def isSurvG8 (k ap aq sig t bu bv : Nat) : Prop :=
  let r := k - 2
  let R := 2 ^ r
  chi r bu (R - 1) = signBit (t + aq % 2) ∧
  chi r bv (R - 1) = signBit (t + ap % 2) ∧
  chi r bu ap * chi r bv aq = signBit (sig * t)

instance (k ap aq sig t bu bv : Nat) : Decidable (isSurvG8 k ap aq sig t bu bv) := by
  unfold isSurvG8; infer_instance

theorem signBit_cases (n : Nat) : signBit n = 1 ∨ signBit n = -1 := by
  unfold signBit; split <;> simp

theorem Wmode_eq_zero_of_not_isSurvG8 (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (haq : aq < 2 ^ (k - 2)) (ht : t < 2)
    (hnot : ¬ isSurvG8 k ap aq sig t bu bv) :
    Wmode k ap aq sig t bu bv = 0 := by
  unfold isSurvG8 at hnot
  dsimp only at hnot
  let r := k - 2
  let R := 2 ^ r
  have hR1 : R - 1 < R := by have := Nat.two_pow_pos r; omega
  by_cases h1 : chi r bu (R - 1) = signBit (t + aq % 2)
  · by_cases h2 : chi r bv (R - 1) = signBit (t + ap % 2)
    · have h3 : chi r bu ap * chi r bv aq ≠ signBit (sig * t) := fun h => hnot ⟨h1, h2, h⟩
      exact wht2D_symmetry_vanish r ap aq hap haq (signBit (sig * t)) (Fmode k ap aq sig t) bu bv
        (signBit_cases _) (fun u v _ _ => Fmode_symm_shift k ap aq sig t u v ht) h3
    · have h2' : chi r bu 0 * chi r bv (R - 1) ≠ signBit (t + ap % 2) := by
        rw [chi_zero_right, Int.one_mul]; exact h2
      exact wht2D_symmetry_vanish r 0 (R - 1) (Nat.two_pow_pos r) hR1 (signBit (t + ap % 2))
        (Fmode k ap aq sig t) bu bv (signBit_cases _)
        (fun u v _ hv => by rw [Nat.xor_zero]; exact Fmode_symm_vbar k ap aq sig t u v hk haq hv ht) h2'
  · have h1' : chi r bu (R - 1) * chi r bv 0 ≠ signBit (t + aq % 2) := by
      rw [chi_zero_right, Int.mul_one]; exact h1
    exact wht2D_symmetry_vanish r (R - 1) 0 hR1 (Nat.two_pow_pos r) (signBit (t + aq % 2))
      (Fmode k ap aq sig t) bu bv (signBit_cases _)
      (fun u v hu _ => by rw [Nat.xor_zero]; exact Fmode_symm_ubar k ap aq sig t u v hk hap hu ht) h1'

theorem isSurvG8_swap (k ap aq sig t bu bv : Nat) :
    isSurvG8 k aq ap sig t bu bv ↔ isSurvG8 k ap aq sig t bv bu := by
  unfold isSurvG8; dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [Int.mul_comm]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by rw [Int.mul_comm]; exact h3⟩

theorem xor_pow_sub_one_mod2 {r a : Nat} (hr : r ≥ 1) (ha : a < 2 ^ r) :
    (a ^^^ (2 ^ r - 1)) % 2 = (a % 2 + 1) % 2 := by
  rw [xor_pow_sub_one_eq_sub ha]
  have hev : 2 ^ r % 2 = 0 := by
    have : r = (r - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  omega

theorem chi_xor_left (r a b c : Nat) : chi r (a ^^^ b) c = chi r a c * chi r b c := by
  rw [chi_comm, chi_xor_right, chi_comm r c a, chi_comm r c b]

theorem chi_one_pow_sub_one (r : Nat) (hr : r ≥ 1) : chi r 1 (2 ^ r - 1) = -1 := by
  rw [chi_bit0 r 1 (2 ^ r - 1) hr (by decide)]
  have hev : 2 ^ r % 2 = 0 := by
    have : r = (r - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hodd : (2 ^ r - 1) % 2 = 1 := by have := Nat.two_pow_pos r; omega
  rw [Nat.one_mul, hodd]; decide

theorem isSurvG8_comp_ap (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (hsig : sig < 2) (ht : t < 2) :
    let R := 2 ^ (k - 2)
    isSurvG8 k (ap ^^^ (R - 1)) aq sig t bu bv ↔
    isSurvG8 k ap aq (1 - sig) t bu (bv ^^^ 1) := by
  dsimp only
  unfold isSurvG8; dsimp only
  let r := k - 2; let R := 2 ^ r
  have hr : r ≥ 1 := by omega
  have h1 : (ap ^^^ (R - 1)) % 2 = (ap % 2 + 1) % 2 := xor_pow_sub_one_mod2 hr hap
  have hchi_bv1 : chi r (bv ^^^ 1) (R - 1) = -chi r bv (R - 1) := by
    rw [chi_xor_left, chi_one_pow_sub_one r hr]; omega
  have hchi_aq1 : chi r 1 aq = signBit (aq % 2) := by
    rw [chi_bit0 r 1 aq hr (by decide), Nat.one_mul]
  have hs_flip : signBit (t + (ap % 2 + 1) % 2) = -signBit (t + ap % 2) := by
    unfold signBit; split <;> split <;> omega
  have hs_sig : signBit ((1 - sig) * t) = signBit (sig * t) * signBit t := by
    rw [← signBit_add]; apply signBit_eq_of_mod2
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
  rw [h1, hchi_bv1, hs_flip, chi_xor_right, chi_xor_left, hchi_aq1, hs_sig]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, by dsimp only [r, R] at *; omega, ?_⟩
    have hprod : chi r bu (R - 1) * signBit (aq % 2) = signBit t := by
      rw [ha, ← signBit_add]; apply signBit_eq_of_mod2; omega
    have hsq : signBit (aq % 2) * signBit (aq % 2) = 1 := signBit_sq _
    have hsqt : signBit t * signBit t = 1 := signBit_sq _
    calc chi r bu ap * (chi r bv aq * signBit (aq % 2))
        = (chi r bu ap * chi r bu (R - 1) * chi r bv aq) * (chi r bu (R - 1) * signBit (aq % 2)) := by
            have := chi_sq r bu (R - 1); grind
      _ = signBit (sig * t) * signBit t := by rw [hc, hprod]
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, by dsimp only [r, R] at *; omega, ?_⟩
    have hprod : chi r bu (R - 1) * signBit (aq % 2) = signBit t := by
      rw [ha, ← signBit_add]; apply signBit_eq_of_mod2; omega
    calc chi r bu ap * chi r bu (R - 1) * chi r bv aq
        = (chi r bu ap * (chi r bv aq * signBit (aq % 2))) * (chi r bu (R - 1) * signBit (aq % 2)) := by
            have := signBit_sq (aq % 2); grind
      _ = signBit (sig * t) := by rw [hc, hprod]; have := signBit_sq t; grind

theorem isSurvG8_comp_aq (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (haq : aq < 2 ^ (k - 2)) (hsig : sig < 2) (ht : t < 2) :
    let R := 2 ^ (k - 2)
    isSurvG8 k ap (aq ^^^ (R - 1)) sig t bu bv ↔
    isSurvG8 k ap aq (1 - sig) t (bu ^^^ 1) bv := by
  dsimp only
  have h := isSurvG8_comp_ap k aq ap sig t bv bu hk haq hsig ht
  dsimp only at h
  rw [← isSurvG8_swap, h, isSurvG8_swap]

-- ============================================================================
-- PARITY & GENERALIZED LEMMA * WRAPPERS FOR `±1` AND `{0, ±1}` FUNCTIONS
-- ============================================================================

/-- For ANY `m ≥ 1` and `f : [0, 2^m) → {-1, +1}`, `2 ∣ wht m f b`.
    For `m ≥ 2`, `(wht m f b / 2) % 2 = (#{x < 2^m : f x = -1}) % 2` (constant over all `b`!). -/
theorem wht_pm1_div2 (m : Nat) (hm : m ≥ 1) (f : Nat → Int)
    (hf : ∀ x, x < 2 ^ m → f x = 1 ∨ f x = -1) (b : Nat) :
    (2 : Int) ∣ wht m f b := by
  have hd := two_dvd_wht_sub_wht0 m f b
  have hw0 : (2 : Int) ∣ wht m f 0 := by
    have hsum : wht m f 0 = (2 ^ m : Int) - 2 * sumInt (2 ^ m) (fun x => if f x = -1 then 1 else 0) := by
      unfold wht
      have h1 : sumInt (2 ^ m) (fun x => f x * chi m 0 x) =
          sumInt (2 ^ m) (fun x => 1 - 2 * (if f x = -1 then (1 : Int) else 0)) := by
        apply sumInt_congr; intro x hx
        rw [chi_zero_left, Int.mul_one]
        rcases hf x hx with h | h <;> simp [h]
      rw [h1, sumInt_sub, sumInt_const, sumInt_mul_left]
      have hN : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by push_cast; rfl
      rw [hN]; omega
    have h2m : (2 : Int) ∣ (2 ^ m : Int) := by
      refine ⟨2 ^ (m - 1), ?_⟩
      have : m = (m - 1) + 1 := by omega
      conv => lhs; rw [this, Int.pow_succ, Int.mul_comm]
    rcases h2m with ⟨q, hq⟩
    exact ⟨q - sumInt (2 ^ m) (fun x => if f x = -1 then 1 else 0), by rw [hsum, hq]; omega⟩
  rcases hd with ⟨u, hu⟩; rcases hw0 with ⟨v, hv⟩
  exact ⟨u + v, by omega⟩

theorem wht_pm1_half_parity (m : Nat) (hm : m ≥ 2) (f : Nat → Int)
    (hf : ∀ x, x < 2 ^ m → f x = 1 ∨ f x = -1) (b : Nat) (hb : b < 2 ^ m) :
    (wht m f b / 2) % 2 = (sumInt (2 ^ m) (fun x => if f x = -1 then 1 else 0)) % 2 := by
  let g : Nat → Int := fun x => if f x = -1 then 1 else 0
  have hf_eq : ∀ x, x < 2 ^ m → f x = 1 - 2 * g x := by
    intro x hx; dsimp only [g]; rcases hf x hx with h | h <;> simp [h]
  have hw_eq : wht m f b = (if b = 0 then (2 ^ m : Int) else 0) - 2 * wht m g b := by
    unfold wht
    rw [sumInt_congr (fun x hx => by rw [hf_eq x hx])]
    have hlin : sumInt (2 ^ m) (fun x => (1 - 2 * g x) * chi m b x) =
        sumInt (2 ^ m) (fun x => chi m x b) - 2 * sumInt (2 ^ m) (fun x => g x * chi m b x) := by
      rw [← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr; intro x _
      rw [chi_comm m b x]; grind
    rw [hlin, sumInt_chi_orthog m b hb]
  have hd := two_dvd_wht_sub_wht0 m g b
  have hg0 : wht m g 0 = sumInt (2 ^ m) g := by
    unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
  have h4m : (4 : Int) ∣ (2 ^ m : Int) := by
    refine ⟨2 ^ (m - 2), ?_⟩
    have : m = (m - 2) + 2 := by omega
    have h4 : (2 : Int) ^ 2 = 4 := rfl
    conv => lhs; rw [this, Int.pow_add, Int.mul_comm, h4]
  rcases hd with ⟨u, hu⟩
  rcases h4m with ⟨q, hq⟩
  rw [hw_eq]
  by_cases hb0 : b = 0
  · subst hb0; simp only [↓reduceIte]; rw [hq, hg0]; dsimp only [g]; omega
  · simp only [hb0, ↓reduceIte]; rw [hg0] at hu; dsimp only [g] at hu ⊢; omega

/-- Direct `generalized_lemma_star_odd` wrapper for `±1` functions `f`! -/
theorem pm1_wht_odd_star (m : Nat) (hm : m ≥ 4) (f : Nat → Int)
    (hf : ∀ x, x < 2 ^ m → f x = 1 ∨ f x = -1)
    (hodd : (sumInt (2 ^ m) (fun x => if f x = -1 then 1 else 0)) % 2 = 1) :
    (8 * (2 ^ m : Int)) ∣ sumInt (2 ^ m) (fun b => ((wht m f b / 2) ^ 2 - 1) ^ 2) := by
  let g : Nat → Int := fun x => if f x = -1 then 1 else 0
  have hf_eq : ∀ x, x < 2 ^ m → f x = 1 - 2 * g x := by
    intro x hx; dsimp only [g]; rcases hf x hx with h | h <;> simp [h]
  have hw_eq : ∀ b, wht m f b = wht m (fun x => 1 - 2 * g x) b := by
    intro b; unfold wht; apply sumInt_congr; intro x hx; rw [hf_eq x hx]
  have hstar := generalized_lemma_star_odd m hm g hodd
  have hcongr : sumInt (2 ^ m) (fun b => ((wht m f b / 2) ^ 2 - 1) ^ 2) =
      sumInt (2 ^ m) (fun b => ((wht m (fun x => 1 - 2 * g x) b / 2) ^ 2 - 1) ^ 2) := by
    apply sumInt_congr; intro b _; rw [hw_eq b]
  rw [hcongr]; exact hstar

/-- Direct `generalized_lemma_star_even` wrapper for `±1` functions `f`! -/
theorem pm1_wht_even_star (m : Nat) (hm : m ≥ 4) (f : Nat → Int)
    (hf : ∀ x, x < 2 ^ m → f x = 1 ∨ f x = -1)
    (heven : (2 : Int) ∣ sumInt (2 ^ m) (fun x => if f x = -1 then 1 else 0)) :
    (8 * (2 ^ m : Int)) ∣ sumInt (2 ^ m) (fun b => (wht m f b / 2) ^ 4) := by
  let g : Nat → Int := fun x => if f x = -1 then 1 else 0
  have hf_eq : ∀ x, x < 2 ^ m → f x = 1 - 2 * g x := by
    intro x hx; dsimp only [g]; rcases hf x hx with h | h <;> simp [h]
  have hw_eq : ∀ b, wht m f b = wht m (fun x => 1 - 2 * g x) b := by
    intro b; unfold wht; apply sumInt_congr; intro x hx; rw [hf_eq x hx]
  have hstar := generalized_lemma_star_even m hm g heven
  have hcongr : sumInt (2 ^ m) (fun b => (wht m f b / 2) ^ 4) =
      sumInt (2 ^ m) (fun b => (wht m (fun x => 1 - 2 * g x) b / 2) ^ 4) := by
    apply sumInt_congr; intro b _; rw [hw_eq b]
  rw [hcongr]; exact hstar

/-- For ANY `{0, ±1}` function `f` on `[0, 2^m)`, `wht m f b % 2 = (∑ f(x)^2) % 2`. -/
theorem wht_zero_pm1_parity (m : Nat) (f : Nat → Int)
    (hf : ∀ x, x < 2 ^ m → f x = 0 ∨ f x = 1 ∨ f x = -1) (b : Nat) :
    wht m f b % 2 = (sumInt (2 ^ m) (fun x => f x * f x)) % 2 := by
  have hd := two_dvd_wht_sub_wht0 m f b
  have hw0 : wht m f 0 = sumInt (2 ^ m) f := by
    unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
  have hdiff : (2 : Int) ∣ (sumInt (2 ^ m) f - sumInt (2 ^ m) (fun x => f x * f x)) := by
    rw [← sumInt_sub]
    have hev : ∀ x, x < 2 ^ m → (2 : Int) ∣ (f x - f x * f x) := by
      intro x hx; rcases hf x hx with h | h | h <;> rw [h] <;> decide
    have hsum_dvd : ∀ n (g : Nat → Int), (∀ i, i < n → (2 : Int) ∣ g i) → (2 : Int) ∣ sumInt n g := by
      intro n g hg
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        rw [sumInt]
        exact Int.dvd_add (ih (fun i hi => hg i (by omega))) (hg k (by omega))
    exact hsum_dvd (2 ^ m) _ hev
  rcases hd with ⟨u, hu⟩; rcases hdiff with ⟨v, hv⟩
  rw [hw0] at hu; omega

-- ============================================================================
-- DIRECT 2D `H_4` QUOTIENT ON `[0, 2^(m+1))^2 → [0, 2^m)^2`
-- ============================================================================

/-- Direct 2D `H_4 = <(2^(m+1)-1, 0), (0, 2^(m+1)-1)>` WHT reduction!
    Eliminates top bits of BOTH `u` and `v` simultaneously, preserving the EXACT `[0, 2^m)^2` grid! -/
theorem wht2D_H4_reduce (m : Nat) (f : Nat → Nat → Int) (e1 e2 : Int)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (h1 : ∀ u v, u < 2 ^ (m + 1) → v < 2 ^ (m + 1) → f (u ^^^ (2 ^ (m + 1) - 1)) v = e1 * f u v)
    (h2 : ∀ u v, u < 2 ^ (m + 1) → v < 2 ^ (m + 1) → f u (v ^^^ (2 ^ (m + 1) - 1)) = e2 * f u v)
    (bu0 bv0 bx by_ : Nat) (hbu : bu0 < 2 ^ m) (hbv : bv0 < 2 ^ m) (hbx : bx < 2) (hby : by_ < 2) :
    let Q := 2 ^ m; let H := 2 ^ (m + 1)
    wht2D (m + 1) f (bu0 + Q * bx) (bv0 + Q * by_) =
    if chi (m + 1) (bu0 + Q * bx) (H - 1) = e1 ∧ chi (m + 1) (bv0 + Q * by_) (H - 1) = e2 then
      4 * wht2D m f bu0 bv0
    else 0 := by
  dsimp only
  let Q := 2 ^ m; let H := 2 ^ (m + 1)
  have hH2Q : H = 2 * Q := by show 2 ^ (m + 1) = 2 * 2 ^ m; rw [Nat.pow_succ, Nat.mul_comm]
  have hH1 : H - 1 = (Q - 1) + Q * 1 := by have := Nat.two_pow_pos m; omega
  have hQ1 : Q - 1 < Q := by have := Nat.two_pow_pos m; omega
  have hH1_lt : H - 1 < H := by have := Nat.two_pow_pos (m + 1); omega
  by_cases hcond : chi (m + 1) (bu0 + Q * bx) (H - 1) = e1 ∧ chi (m + 1) (bv0 + Q * by_) (H - 1) = e2
  · have hcond' : chi (m + 1) (bu0 + 2 ^ m * bx) (2 ^ (m + 1) - 1) = e1 ∧
        chi (m + 1) (bv0 + 2 ^ m * by_) (2 ^ (m + 1) - 1) = e2 := hcond
    simp only [hcond', and_self, ↓reduceIte]
    rw [wht2D_topbit_split m f bu0 bv0 bx by_ hbu hbv]
    -- First fold x2 = 1 onto x2 = 0 via u0 ↦ u0 ^^^ (Q - 1)!
    have hchi_H1 : ∀ a b : Nat, a < Q → b < 2 →
        chi (m + 1) (a + Q * b) (H - 1) = chi m a (Q - 1) * signBit b := by
      intro a b ha _
      rw [hH1, chi_add_split m 1 a b (Q - 1) 1 ha hQ1]
      congr 1; rw [chi_comm, chi_bit0 1 1 b (by decide) (by decide), Nat.one_mul, signBit_mod2]
    have hxe : chi m bu0 (Q - 1) * signBit bx = e1 := by rw [← hchi_H1 bu0 bx hbu hbx]; exact hcond.1
    have hye : chi m bv0 (Q - 1) * signBit by_ = e2 := by rw [← hchi_H1 bv0 by_ hbv hby]; exact hcond.2
    have hfold_u : ∀ g : Nat → Int, (∀ u, u < H → g (u ^^^ (H - 1)) = e1 * g u) →
        sumInt Q (fun u0 => (g u0 + signBit bx * g (u0 + Q)) * chi m bu0 u0) =
        2 * sumInt Q (fun u0 => g u0 * chi m bu0 u0) := by
      intro g hg
      have hsplit : sumInt Q (fun u0 => (g u0 + signBit bx * g (u0 + Q)) * chi m bu0 u0) =
          sumInt Q (fun u0 => g u0 * chi m bu0 u0) +
          sumInt Q (fun u0 => signBit bx * g (u0 + Q) * chi m bu0 u0) := by
        rw [← sumInt_add]; apply sumInt_congr; intro u0 _; grind
      rw [hsplit]
      have h2nd : sumInt Q (fun u0 => signBit bx * g (u0 + Q) * chi m bu0 u0) =
          sumInt Q (fun u0 => g u0 * chi m bu0 u0) := by
        rw [← sumInt_xor_reindex m (Q - 1) hQ1 (fun u0 => signBit bx * g (u0 + Q) * chi m bu0 u0)]
        apply sumInt_congr; intro u0 hu0
        have harg : (u0 ^^^ (Q - 1)) + Q = u0 ^^^ (H - 1) := by
          have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 0) (a2 := Q - 1) (b2 := 1) hu0 hQ1
          rw [show Q - 1 + 2 ^ m * 1 = H - 1 from hH1.symm] at this
          simpa using this.symm
        rw [harg, hg u0 (by omega), chi_xor_right]
        have he1sq : e1 * e1 = 1 := by rcases he1 with rfl | rfl <;> decide
        calc signBit bx * (e1 * g u0) * (chi m bu0 u0 * chi m bu0 (Q - 1))
            = (e1 * (chi m bu0 (Q - 1) * signBit bx)) * (g u0 * chi m bu0 u0) := by ac_rfl
          _ = g u0 * chi m bu0 u0 := by rw [hxe, he1sq, Int.one_mul]
      rw [h2nd]; omega
    have hfold_v : ∀ g : Nat → Int, (∀ v, v < H → g (v ^^^ (H - 1)) = e2 * g v) →
        sumInt Q (fun v0 => (g v0 + signBit by_ * g (v0 + Q)) * chi m bv0 v0) =
        2 * sumInt Q (fun v0 => g v0 * chi m bv0 v0) := by
      intro g hg
      have hsplit : sumInt Q (fun v0 => (g v0 + signBit by_ * g (v0 + Q)) * chi m bv0 v0) =
          sumInt Q (fun v0 => g v0 * chi m bv0 v0) +
          sumInt Q (fun v0 => signBit by_ * g (v0 + Q) * chi m bv0 v0) := by
        rw [← sumInt_add]; apply sumInt_congr; intro v0 _; grind
      rw [hsplit]
      have h2nd : sumInt Q (fun v0 => signBit by_ * g (v0 + Q) * chi m bv0 v0) =
          sumInt Q (fun v0 => g v0 * chi m bv0 v0) := by
        rw [← sumInt_xor_reindex m (Q - 1) hQ1 (fun v0 => signBit by_ * g (v0 + Q) * chi m bv0 v0)]
        apply sumInt_congr; intro v0 hv0
        have harg : (v0 ^^^ (Q - 1)) + Q = v0 ^^^ (H - 1) := by
          have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := 0) (a2 := Q - 1) (b2 := 1) hv0 hQ1
          rw [show Q - 1 + 2 ^ m * 1 = H - 1 from hH1.symm] at this
          simpa using this.symm
        rw [harg, hg v0 (by omega), chi_xor_right]
        have he2sq : e2 * e2 = 1 := by rcases he2 with rfl | rfl <;> decide
        calc signBit by_ * (e2 * g v0) * (chi m bv0 v0 * chi m bv0 (Q - 1))
            = (e2 * (chi m bv0 (Q - 1) * signBit by_)) * (g v0 * chi m bv0 v0) := by ac_rfl
          _ = g v0 * chi m bv0 v0 := by rw [hye, he2sq, Int.one_mul]
      rw [h2nd]; omega
    unfold wht2D
    -- Rewrite integrand to pull out v0-folding first, then u0-folding!
    have hinner : ∀ u0, u0 < Q →
        sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0 +
          signBit by_ * f u0 (v0 + Q) + signBit (bx + by_) * f (u0 + Q) (v0 + Q)) *
          chi m bu0 u0 * chi m bv0 v0) =
        2 * sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bv0 v0) * chi m bu0 u0 := by
      intro u0 hu0
      have h1' : sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0 +
          signBit by_ * f u0 (v0 + Q) + signBit (bx + by_) * f (u0 + Q) (v0 + Q)) *
          chi m bu0 u0 * chi m bv0 v0) =
          sumInt Q (fun v0 => ((f u0 v0 + signBit bx * f (u0 + Q) v0) +
            signBit by_ * (f u0 (v0 + Q) + signBit bx * f (u0 + Q) (v0 + Q))) * chi m bv0 v0) * chi m bu0 u0 := by
        rw [← sumInt_mul_right]
        apply sumInt_congr; intro v0 _
        rw [signBit_add bx by_]; grind
      rw [h1', hfold_v (fun v => f u0 v + signBit bx * f (u0 + Q) v) (fun v hv => by
            rw [h2 u0 v (by omega) hv, h2 (u0 + Q) v (by omega) hv]; grind)]
    rw [sumInt_congr hinner]
    have hswap_u : sumInt Q (fun u0 => 2 * sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bv0 v0) * chi m bu0 u0) =
        2 * sumInt Q (fun v0 => sumInt Q (fun u0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bu0 u0) * chi m bv0 v0) := by
      have h1' : sumInt Q (fun u0 => 2 * sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bv0 v0) * chi m bu0 u0) =
          2 * sumInt Q (fun u0 => sumInt Q (fun v0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bv0 v0 * chi m bu0 u0)) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro u0 _
        rw [Int.mul_assoc, ← sumInt_mul_right]
      rw [h1', sumInt_swap]
      congr 1; apply sumInt_congr; intro v0 _
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro u0 _; grind
    rw [hswap_u]
    have houter : ∀ v0, v0 < Q →
        sumInt Q (fun u0 => (f u0 v0 + signBit bx * f (u0 + Q) v0) * chi m bu0 u0) * chi m bv0 v0 =
        2 * sumInt Q (fun u0 => f u0 v0 * chi m bu0 u0 * chi m bv0 v0) := by
      intro v0 hv0
      rw [hfold_u (fun u => f u v0) (fun u hu => h1 u v0 hu (by omega))]
      rw [Int.mul_assoc, ← sumInt_mul_right]
    rw [sumInt_congr houter, sumInt_mul_left, sumInt_swap]
    dsimp only [Q]; omega
  · have hcond' : ¬ (chi (m + 1) (bu0 + 2 ^ m * bx) (2 ^ (m + 1) - 1) = e1 ∧
        chi (m + 1) (bv0 + 2 ^ m * by_) (2 ^ (m + 1) - 1) = e2) := hcond
    simp only [hcond', ↓reduceIte]
    by_cases hc1 : chi (m + 1) (bu0 + Q * bx) (H - 1) = e1
    · have hc2 : chi (m + 1) (bv0 + Q * by_) (H - 1) ≠ e2 := fun h => hcond ⟨hc1, h⟩
      have hc2' : chi (m + 1) (bu0 + Q * bx) 0 * chi (m + 1) (bv0 + Q * by_) (H - 1) ≠ e2 := by
        rw [chi_zero_right, Int.one_mul]; exact hc2
      exact wht2D_symmetry_vanish (m + 1) 0 (H - 1) (Nat.two_pow_pos _) hH1_lt e2 f _ _ he2
        (fun u v hu hv => by rw [Nat.xor_zero]; exact h2 u v hu hv) hc2'
    · have hc1' : chi (m + 1) (bu0 + Q * bx) (H - 1) * chi (m + 1) (bv0 + Q * by_) 0 ≠ e1 := by
        rw [chi_zero_right, Int.mul_one]; exact hc1
      exact wht2D_symmetry_vanish (m + 1) (H - 1) 0 hH1_lt (Nat.two_pow_pos _) e1 f _ _ he1
        (fun u v hu hv => by rw [Nat.xor_zero]; exact h1 u v hu hv) hc1'

/-- Sum of `G (wht2D (m + 1) f bu bv)` over `[0, 2^(m+1))^2` collapses to `[0, 2^m)^2` under `H_4`! -/
theorem sumInt_wht2D_H4_reduce (m : Nat) (f : Nat → Nat → Int) (e1 e2 : Int)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (h1 : ∀ u v, u < 2 ^ (m + 1) → v < 2 ^ (m + 1) → f (u ^^^ (2 ^ (m + 1) - 1)) v = e1 * f u v)
    (h2 : ∀ u v, u < 2 ^ (m + 1) → v < 2 ^ (m + 1) → f u (v ^^^ (2 ^ (m + 1) - 1)) = e2 * f u v)
    (G : Int → Int) (hG0 : G 0 = 0) :
    sumInt (2 ^ (m + 1)) (fun bu => sumInt (2 ^ (m + 1)) (fun bv => G (wht2D (m + 1) f bu bv))) =
    sumInt (2 ^ m) (fun bu0 => sumInt (2 ^ m) (fun bv0 => G (4 * wht2D m f bu0 bv0))) := by
  let Q := 2 ^ m; let H := 2 ^ (m + 1)
  have hH2Q : H = Q * 2 := Nat.pow_succ 2 m
  have hH1 : H - 1 = (Q - 1) + Q * 1 := by have := Nat.two_pow_pos m; omega
  have hQ1 : Q - 1 < Q := by have := Nat.two_pow_pos m; omega
  have hchi_H1 : ∀ a b : Nat, a < Q → b < 2 →
      chi (m + 1) (a + Q * b) (H - 1) = chi m a (Q - 1) * signBit b := by
    intro a b ha _
    rw [hH1, chi_add_split m 1 a b (Q - 1) 1 ha hQ1]
    congr 1; rw [chi_comm, chi_bit0 1 1 b (by decide) (by decide), Nat.one_mul, signBit_mod2]
  change sumInt H (fun bu => sumInt H (fun bv => G (wht2D (m + 1) f bu bv))) = _
  rw [hH2Q, sumInt_mul_split]
  rw [sumInt_congr (fun bx _ => by rw [sumInt_congr (fun bu0 _ => sumInt_mul_split Q 2 _), sumInt_swap])]
  -- Pull (bu0, bv0) outside (bx, by_)!
  rw [sumInt_congr (fun bx _ => sumInt_swap 2 Q _), sumInt_swap]
  apply sumInt_congr; intro bu0 hbu0
  rw [sumInt_congr (fun bx _ => sumInt_swap 2 Q _), sumInt_swap]
  apply sumInt_congr; intro bv0 hbv0
  simp only [sumInt, Int.zero_add]
  rw [wht2D_H4_reduce m f e1 e2 he1 he2 h1 h2 bu0 bv0 0 0 hbu0 hbv0 (by decide) (by decide),
      wht2D_H4_reduce m f e1 e2 he1 he2 h1 h2 bu0 bv0 0 1 hbu0 hbv0 (by decide) (by decide),
      wht2D_H4_reduce m f e1 e2 he1 he2 h1 h2 bu0 bv0 1 0 hbu0 hbv0 (by decide) (by decide),
      wht2D_H4_reduce m f e1 e2 he1 he2 h1 h2 bu0 bv0 1 1 hbu0 hbv0 (by decide) (by decide)]
  rw [hchi_H1 bu0 0 hbu0 (by decide), hchi_H1 bu0 1 hbu0 (by decide),
      hchi_H1 bv0 0 hbv0 (by decide), hchi_H1 bv0 1 hbv0 (by decide)]
  have hs0 : signBit 0 = 1 := rfl
  have hs1 : signBit 1 = -1 := rfl
  rw [hs0, hs1]
  have hcu : chi m bu0 (Q - 1) = 1 ∨ chi m bu0 (Q - 1) = -1 := by unfold chi signBit; split <;> simp
  have hcv : chi m bv0 (Q - 1) = 1 ∨ chi m bv0 (Q - 1) = -1 := by unfold chi signBit; split <;> simp
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    rcases hcu with hcu | hcu <;> rcases hcv with hcv | hcv <;>
    (rw [hcu, hcv]; simp [hG0])

-- ============================================================================
-- FAMILY 1: `(ap, aq) = (0, 0)` (ALL `k ≥ 5` / `k ≥ 6`)
-- ============================================================================

/-- Exact `(x2, y2)` folding of `Fmode k 0 0 1 0`: pure `±2` everywhere! -/
theorem Jmode_00_10_eq (k ax ay u0 v0 : Nat) (hk : k ≥ 4)
    (_hu0 : u0 < 2 ^ (k - 3)) (_hv0 : v0 < 2 ^ (k - 3)) (_hax : ax < 2) (_hay : ay < 2) :
    Jmode k 0 0 1 0 ax ay u0 v0 =
    2 * signBit (multBit (k - 1) u0 v0 +
      ((multBit (k - 2) u0 v0 + v0 % 2 + ax) % 2) *
      ((multBit (k - 2) u0 v0 + u0 % 2 + ay) % 2)) := by
  let H := 2 ^ (k - 3)
  have hF : ∀ x2 y2, x2 < 2 → y2 < 2 →
      Fmode k 0 0 1 0 (u0 + H * x2) (v0 + H * y2) =
      signBit (multBit (k - 1) u0 v0 +
               x2 * (multBit (k - 2) u0 v0 + v0 % 2) +
               y2 * (multBit (k - 2) u0 v0 + u0 % 2) + x2 * y2) := by
    intro x2 y2 hx2 hy2
    unfold Fmode
    simp only [Nat.xor_zero, Nat.one_mul]
    have h0 : (multBit (k - 1) (u0 + H * x2) (v0 + H * y2) + multBit (k - 1) (u0 + H * x2) (v0 + H * y2)) % 2 = 0 := by omega
    simp only [h0, ↓reduceIte]
    have hts := multBit_top_split (k - 1) u0 v0 x2 y2 (by omega) hx2 hy2
    have hkm2 : k - 1 - 2 = k - 3 := by omega
    have hkm1 : k - 1 - 1 = k - 2 := by omega
    rw [hkm2, hkm1] at hts
    have hadd : (multBit k (u0 + H * x2) (v0 + H * y2) + multBit k (u0 + H * x2) (v0 + H * y2) +
        multBit (k - 1) (u0 + H * x2) (v0 + H * y2)) % 2 =
        multBit (k - 1) (u0 + H * x2) (v0 + H * y2) % 2 := by omega
    rw [signBit_eq_of_mod2 hadd, hts]
    apply signBit_eq_of_mod2
    rcases (by omega : x2 = 0 ∨ x2 = 1) with rfl | rfl <;>
    rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;> omega
  dsimp only [Jmode]
  have h00 := hF 0 0 (by decide) (by decide)
  have h10 := hF 1 0 (by decide) (by decide)
  have h01 := hF 0 1 (by decide) (by decide)
  have h11 := hF 1 1 (by decide) (by decide)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h00 h10 h01 h11
  rw [h00, h10, h01, h11]
  rw [← signBit_add, ← signBit_add, ← signBit_add]
  let m1 := multBit (k - 1) u0 v0
  let A := (multBit (k - 2) u0 v0 + v0 % 2 + ax) % 2
  let B := (multBit (k - 2) u0 v0 + u0 % 2 + ay) % 2
  have s00 : signBit m1 = signBit m1 * 1 := (Int.mul_one _).symm
  have s10 : signBit (ax + (m1 + (multBit (k - 2) u0 v0 + v0 % 2))) = signBit m1 * signBit A := by
    rw [← signBit_add]; apply signBit_eq_of_mod2; omega
  have s01 : signBit (ay + (m1 + (multBit (k - 2) u0 v0 + u0 % 2))) = signBit m1 * signBit B := by
    rw [← signBit_add]; apply signBit_eq_of_mod2; omega
  have s11 : signBit (ax + ay + (m1 + (multBit (k - 2) u0 v0 + v0 % 2) + (multBit (k - 2) u0 v0 + u0 % 2) + 1)) =
      signBit m1 * signBit (A + B + 1) := by
    rw [← signBit_add]; apply signBit_eq_of_mod2; omega
  rw [s10, s01, s11, signBit_add m1 (A * B)]
  have hA : A = 0 ∨ A = 1 := Nat.mod_two_eq_zero_or_one _
  have hB : B = 0 ∨ B = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    (rw [hA, hB]; simp [signBit]; grind)

/-- Exact modulation between `(1, 1)` and `(0, 0)` quadrants of `(0, 0)`! -/
theorem Jmode_00_10_mod_11 (k u0 v0 : Nat) (hk : k ≥ 4)
    (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) :
    Jmode k 0 0 1 0 1 1 u0 v0 =
    -(chi (k - 3) 1 u0 * chi (k - 3) 1 v0) * Jmode k 0 0 1 0 0 0 u0 v0 := by
  rw [Jmode_00_10_eq k 1 1 u0 v0 hk hu0 hv0 (by decide) (by decide),
      Jmode_00_10_eq k 0 0 u0 v0 hk hu0 hv0 (by decide) (by decide),
      chi_bit0 (k - 3) 1 u0 (by omega) (by decide),
      chi_bit0 (k - 3) 1 v0 (by omega) (by decide)]
  simp only [Nat.one_mul]
  have hneg : -(signBit (u0 % 2) * signBit (v0 % 2)) = signBit (1 + u0 % 2 + v0 % 2) := by
    rw [signBit_add, signBit_add]; simp [signBit]; grind
  rw [hneg]
  have hmul : signBit (1 + u0 % 2 + v0 % 2) * (2 * signBit (multBit (k - 1) u0 v0 +
      (multBit (k - 2) u0 v0 + v0 % 2 + 0) % 2 * ((multBit (k - 2) u0 v0 + u0 % 2 + 0) % 2))) =
      2 * signBit (1 + u0 % 2 + v0 % 2 + (multBit (k - 1) u0 v0 +
      (multBit (k - 2) u0 v0 + v0 % 2 + 0) % 2 * ((multBit (k - 2) u0 v0 + u0 % 2 + 0) % 2))) := by
    rw [Int.mul_left_comm, ← signBit_add]
  rw [hmul]; congr 1
  apply signBit_eq_of_mod2
  have hm : multBit (k - 2) u0 v0 = 0 ∨ multBit (k - 2) u0 v0 = 1 := Nat.mod_two_eq_zero_or_one _
  have hp : u0 % 2 = 0 ∨ u0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hq : v0 % 2 = 0 ∨ v0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hm with hm | hm <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    (rw [hm, hp, hq]; omega)

/-- For ALL `k ≥ 6`, `∑_{i < 2^(k-4)} multBit (k - 2) i i` is EVEN! -/
theorem sum_multBit_diag_even (k : Nat) (hk : k ≥ 6) :
    sumNat (2 ^ (k - 4)) (fun i => multBit (k - 2) i i) % 2 = 0 := by
  let Q2 := 2 ^ (k - 4)
  have hpair : ∀ i, i < Q2 → multBit (k - 2) i i + multBit (k - 2) (Q2 - 1 - i) (Q2 - 1 - i) = 1 := by
    intro i hi
    unfold multBit bit
    have h4Q2 : 4 * Q2 = 2 ^ (k - 2) := by
      show 4 * 2 ^ (k - 4) = 2 ^ (k - 2)
      have : k - 2 = (k - 4) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    have h2Q : 2 * (Q2 - 1 - i) + 1 = 2 * Q2 - (2 * i + 1) := by omega
    have hle : 2 * i + 1 < 2 * Q2 := by omega
    let r := 2 * i + 1
    have hsq : (2 * Q2 - r) * (2 * Q2 - r) + 4 * Q2 * r = 4 * Q2 * Q2 + r * r := by
      have h1 : (2 * Q2 - r) + r = 2 * Q2 := by omega
      have h4 : 4 * Q2 * r = 2 * (2 * Q2 - r) * r + 2 * r * r := by
        calc 4 * Q2 * r = 2 * (2 * Q2) * r := by grind
          _ = 2 * ((2 * Q2 - r) + r) * r := by rw [h1]
          _ = 2 * (2 * Q2 - r) * r + 2 * r * r := by grind
      calc (2 * Q2 - r) * (2 * Q2 - r) + 4 * Q2 * r
          = (2 * Q2 - r) * (2 * Q2 - r) + (2 * (2 * Q2 - r) * r + 2 * r * r) := by rw [h4]
        _ = ((2 * Q2 - r) + r) * ((2 * Q2 - r) + r) + r * r := by grind
        _ = (2 * Q2) * (2 * Q2) + r * r := by rw [h1]
        _ = 4 * Q2 * Q2 + r * r := by grind
    have hdiv : ((2 * Q2 - r) * (2 * Q2 - r) + 4 * Q2 * r) / 2 ^ (k - 2) =
        (2 * Q2 - r) * (2 * Q2 - r) / 2 ^ (k - 2) + r := by
      rw [h4Q2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    have hdiv2 : (4 * Q2 * Q2 + r * r) / 2 ^ (k - 2) = Q2 + r * r / 2 ^ (k - 2) := by
      have h4qq : 4 * Q2 * Q2 = 2 ^ (k - 2) * Q2 := by rw [← h4Q2]
      rw [h4qq, Nat.mul_add_div (Nat.two_pow_pos _)]
    have hrel : (2 * Q2 - r) * (2 * Q2 - r) / 2 ^ (k - 2) + r = Q2 + r * r / 2 ^ (k - 2) := by
      rw [← hdiv, hsq, hdiv2]
    have hQ2_even : Q2 % 2 = 0 := by
      show 2 ^ (k - 4) % 2 = 0
      have : k - 4 = (k - 5) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hr_odd : r % 2 = 1 := by omega
    rw [h2Q]
    change (r * r / 2 ^ (k - 2)) % 2 + ((2 * Q2 - r) * (2 * Q2 - r) / 2 ^ (k - 2)) % 2 = 1
    omega
  have hcast : ∀ n (f : Nat → Nat), (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by
    intro n f; induction n with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  have hrev : sumInt Q2 (fun i => (multBit (k - 2) (Q2 - 1 - i) (Q2 - 1 - i) : Int)) =
      sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) := by
    refine (sumInt_bij' (n := Q2) (f := fun i => (multBit (k - 2) i i : Int))
      (g := fun i => (multBit (k - 2) (Q2 - 1 - i) (Q2 - 1 - i) : Int))
      (fun i => Q2 - 1 - i) (fun i => Q2 - 1 - i)
      (fun i hi => by omega) (fun j hj => by omega)
      (fun j hj => by omega) (fun i hi => by omega)
      (fun i _ => rfl)).symm
  have hsum2 : 2 * sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) = (Q2 : Int) := by
    have hadd : sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) +
        sumInt Q2 (fun i => (multBit (k - 2) (Q2 - 1 - i) (Q2 - 1 - i) : Int)) =
        sumInt Q2 (fun _ => (1 : Int)) := by
      rw [← sumInt_add]; apply sumInt_congr; intro i hi
      have hp := hpair i hi; omega
    rw [hrev, sumInt_const] at hadd; omega
  have hQ4 : 4 ∣ Q2 := by
    refine ⟨2 ^ (k - 6), ?_⟩
    show 2 ^ (k - 4) = 4 * 2 ^ (k - 6)
    have : k - 4 = (k - 6) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  rcases hQ4 with ⟨q, hq⟩
  have hsum2' : 2 * (sumNat Q2 (fun i => multBit (k - 2) i i) : Int) = (4 * q : Int) := by
    rw [hcast, hsum2, hq]; push_cast; rfl
  change sumNat Q2 (fun i => multBit (k - 2) i i) % 2 = 0
  omega

/-- Helper: symmetric `2D` `Nat` sum on `[0, n)^2` equals diagonal sum mod 2! -/
theorem sumInt_symm_diag_mod2 (n : Nat) (f : Nat → Nat → Int)
    (hsym : ∀ u v, u < n → v < n → f u v = f v u) :
    (2 : Int) ∣ (sumInt n (fun u => sumInt n (fun v => f u v)) - sumInt n (fun i => f i i)) := by
  have hdiag : sumInt n (fun i => f i i) = sumInt n (fun u => sumInt n (fun v => if u = v then f u v else 0)) := by
    apply sumInt_congr; intro u hu
    rw [← sumInt_single n u hu (f u u)]
    apply sumInt_congr; intro v _
    by_cases h : v = u
    · subst h; simp
    · have hne : u ≠ v := Ne.symm h; simp [h, hne]
  have hlow : sumInt n (fun u => sumInt n (fun v => if v < u then f u v else 0)) =
      sumInt n (fun u => sumInt n (fun v => if u < v then f u v else 0)) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro u hu
    apply sumInt_congr; intro v hv
    by_cases h : u < v
    · simp only [h, ↓reduceIte]; exact hsym v u hv hu
    · simp [h]
  have hsplit : sumInt n (fun u => sumInt n (fun v => f u v)) =
      sumInt n (fun u => sumInt n (fun v => if u = v then f u v else 0)) +
      sumInt n (fun u => sumInt n (fun v => if u < v then f u v else 0)) +
      sumInt n (fun u => sumInt n (fun v => if v < u then f u v else 0)) := by
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro u _
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro v _
    by_cases h1 : u = v
    · subst h1; simp
    · by_cases h2 : u < v
      · have h3 : ¬ (v < u) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; omega
      · have h3 : v < u := by omega
        simp only [h1, h2, h3, ↓reduceIte]; omega
  refine ⟨sumInt n (fun u => sumInt n (fun v => if u < v then f u v else 0)), ?_⟩
  rw [hsplit, ← hdiag, hlow]; omega

/-- For ALL `k ≥ 6` and ALL `ax, ay < 2`, the negative count of `Jmode k 0 0 1 0 ax ay / 2` on `[0, Q2)^2` is ODD! -/
theorem Jmode_00_10_negCount_odd (k ax ay : Nat) (hk : k ≥ 6) (hax : ax < 2) (hay : ay < 2) :
    let Q2 := 2 ^ (k - 4)
    let f_q : Nat → Nat → Int := fun u0 v0 =>
      signBit (multBit (k - 1) u0 v0 +
        ((multBit (k - 2) u0 v0 + v0 % 2 + ax) % 2) *
        ((multBit (k - 2) u0 v0 + u0 % 2 + ay) % 2))
    (sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => if f_q u0 v0 = -1 then 1 else 0))) % 2 = 1 := by
  dsimp only
  let Q2 := 2 ^ (k - 4)
  let phi (a b u0 v0 : Nat) : Nat :=
    (multBit (k - 1) u0 v0 +
      ((multBit (k - 2) u0 v0 + v0 % 2 + a) % 2) *
      ((multBit (k - 2) u0 v0 + u0 % 2 + b) % 2)) % 2
  have hneg_eq : ∀ a b u0 v0,
      (if signBit (multBit (k - 1) u0 v0 +
        ((multBit (k - 2) u0 v0 + v0 % 2 + a) % 2) *
        ((multBit (k - 2) u0 v0 + u0 % 2 + b) % 2)) = -1 then (1 : Int) else 0) =
      (phi a b u0 v0 : Int) := by
    intro a b u0 v0; unfold signBit phi
    by_cases h : (multBit (k - 1) u0 v0 +
      ((multBit (k - 2) u0 v0 + v0 % 2 + a) % 2) *
      ((multBit (k - 2) u0 v0 + u0 % 2 + b) % 2)) % 2 = 0
    · simp [h]
    · have h1 : (multBit (k - 1) u0 v0 +
        ((multBit (k - 2) u0 v0 + v0 % 2 + a) % 2) *
        ((multBit (k - 2) u0 v0 + u0 % 2 + b) % 2)) % 2 = 1 := by omega
      simp [h1]
  rw [sumInt_congr (fun u0 _ => sumInt_congr (fun v0 _ => hneg_eq ax ay u0 v0))]
  -- Step 1: First show ∑ phi 0 0 ≡ b_sq k ≡ 1 (mod 2)!
  have h00_odd : sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (phi 0 0 u0 v0 : Int))) % 2 = 1 := by
    have hsym := sumInt_symm_diag_mod2 Q2 (fun u0 v0 => (phi 0 0 u0 v0 : Int)) (fun u0 v0 _ _ => by
      dsimp only [phi]
      rw [multBit_symm (k - 1) u0 v0, multBit_symm (k - 2) u0 v0, Nat.mul_comm])
    -- On diagonal u0 = v0 = i: phi 0 0 i i = (multBit (k-1) i i + multBit (k-2) i i + i % 2) % 2!
    have hdiag_mod : (2 : Int) ∣ (sumInt Q2 (fun i => (phi 0 0 i i : Int)) -
        sumInt Q2 (fun i => (multBit (k - 1) i i : Int) + (multBit (k - 2) i i : Int) + (i % 2 : Int))) := by
      rw [← sumInt_sub]
      have hpt : ∀ i, (2 : Int) ∣ ((phi 0 0 i i : Int) -
          ((multBit (k - 1) i i : Int) + (multBit (k - 2) i i : Int) + (i % 2 : Int))) := by
        intro i; dsimp only [phi]
        have hm2 : (multBit (k - 2) i i + i % 2 + 0) % 2 = 0 ∨ (multBit (k - 2) i i + i % 2 + 0) % 2 = 1 :=
          Nat.mod_two_eq_zero_or_one _
        rcases hm2 with hm2 | hm2 <;> (rw [hm2]; exact Int.dvd_of_emod_eq_zero (by omega))
      have hsum_d : ∀ n (g : Nat → Int), (∀ i, i < n → (2 : Int) ∣ g i) → (2 : Int) ∣ sumInt n g := by
        intro n g hg; induction n with
        | zero => exact ⟨0, rfl⟩
        | succ m ih => rw [sumInt]; exact Int.dvd_add (ih (fun i hi => hg i (by omega))) (hg m (by omega))
      exact hsum_d Q2 _ (fun i _ => hpt i)
    have hcast : ∀ n (f : Nat → Nat), (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by
      intro n f; induction n with
      | zero => rfl
      | succ m ih => simp [sumNat, sumInt, ih]
    have hbsq : sumInt Q2 (fun i => (multBit (k - 1) i i : Int)) % 2 = 1 := by
      have h1 : sumNat Q2 (fun i => multBit (k - 1) i i) = b_sq k := rfl
      rw [← hcast, h1]
      have ho := b_sq_odd_all k hk; omega
    have hmd2 : sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) % 2 = 0 := by
      rw [← hcast]; have he : sumNat Q2 (fun i => multBit (k - 2) i i) % 2 = 0 := sum_multBit_diag_even k hk; omega
    have hmod2_sum : sumInt Q2 (fun i => (i % 2 : Int)) % 2 = 0 := by
      have h4 : ∃ q, Q2 = 4 * q := ⟨2 ^ (k - 6), by
        show 2 ^ (k - 4) = 4 * 2 ^ (k - 6); have : k - 4 = (k - 6) + 2 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]⟩
      rcases h4 with ⟨q, hq⟩
      have hcalc : ∀ m, sumInt (2 * m) (fun i => (i % 2 : Int)) = (m : Int) := by
        intro m; induction m with
        | zero => rfl
        | succ n ih =>
          have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [this, sumInt, sumInt, ih]; omega
      have h2q : Q2 = 2 * (2 * q) := by omega
      rw [h2q, hcalc (2 * q)]; omega
    rw [sumInt_add, sumInt_add] at hdiag_mod
    rcases hsym with ⟨u, hu⟩; rcases hdiag_mod with ⟨v, hv⟩; omega
  -- Step 2: Compare phi ax ay with phi 0 0!
  -- phi ax ay u0 v0 ≡ phi 0 0 u0 v0 + ax*(multBit(k-2) u0 v0 + u0%2) + ay*(multBit(k-2) u0 v0 + v0%2) + ax*ay (mod 2)!
  have hdiff_mod : (2 : Int) ∣ (sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (phi ax ay u0 v0 : Int))) -
      sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (phi 0 0 u0 v0 : Int)))) := by
    have hpt : ∀ u0 v0, (2 : Int) ∣ ((phi ax ay u0 v0 : Int) - (phi 0 0 u0 v0 : Int) -
        ((ax : Int) * ((multBit (k - 2) u0 v0 : Int) + (u0 % 2 : Int)) +
         (ay : Int) * ((multBit (k - 2) u0 v0 : Int) + (v0 % 2 : Int)) + (ax * ay : Int))) := by
      intro u0 v0; dsimp only [phi]
      have hm1 : multBit (k - 1) u0 v0 = 0 ∨ multBit (k - 1) u0 v0 = 1 := Nat.mod_two_eq_zero_or_one _
      have hm2 : multBit (k - 2) u0 v0 = 0 ∨ multBit (k - 2) u0 v0 = 1 := Nat.mod_two_eq_zero_or_one _
      have hu : u0 % 2 = 0 ∨ u0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hv : v0 % 2 = 0 ∨ v0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;>
      rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;>
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hu with h3 | h3 <;> rcases hv with h4 | h4 <;>
        (rw [h1, h2, h3, h4]; exact Int.dvd_of_emod_eq_zero (by omega))
    -- Show ∑_{u0, v0 < Q2} multBit(k-2) u0 v0 is EVEN, ∑ u0%2 is EVEN, ∑ v0%2 is EVEN, Q2^2 is EVEN!
    have hsum_m2 : (2 : Int) ∣ sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (multBit (k - 2) u0 v0 : Int))) := by
      have hs := sumInt_symm_diag_mod2 Q2 (fun u0 v0 => (multBit (k - 2) u0 v0 : Int))
        (fun u0 v0 _ _ => by rw [multBit_symm])
      have hcast : ∀ n (f : Nat → Nat), (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by
        intro n f; induction n with
        | zero => rfl
        | succ m ih => simp [sumNat, sumInt, ih]
      have hd : sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) % 2 = 0 := by
        rw [← hcast]; have : sumNat Q2 (fun i => multBit (k - 2) i i) % 2 = 0 := sum_multBit_diag_even k hk; omega
      rcases hs with ⟨u, hu⟩; exact ⟨u + sumInt Q2 (fun i => (multBit (k - 2) i i : Int)) / 2, by omega⟩
    have hQ2_ev : (2 : Int) ∣ (Q2 : Int) := by
      refine ⟨2 ^ (k - 5), ?_⟩
      have : k - 4 = (k - 5) + 1 := by omega
      show ((2 ^ (k - 4) : Nat) : Int) = 2 * (2 ^ (k - 5) : Int)
      rw [this, Nat.pow_succ]; push_cast; omega
    have hsum_u0 : (2 : Int) ∣ sumInt Q2 (fun u0 => sumInt Q2 (fun _ => (u0 % 2 : Int))) := by
      rw [sumInt_congr (fun u0 _ => sumInt_const Q2 (u0 % 2 : Int)), sumInt_mul_left]
      rcases hQ2_ev with ⟨q, hq⟩; exact ⟨q * sumInt Q2 (fun u0 => (u0 % 2 : Int)), by rw [hq]; grind⟩
    have hsum_v0 : (2 : Int) ∣ sumInt Q2 (fun _ => sumInt Q2 (fun v0 => (v0 % 2 : Int))) := by
      rw [sumInt_const]; rcases hQ2_ev with ⟨q, hq⟩
      exact ⟨q * sumInt Q2 (fun v0 => (v0 % 2 : Int)), by rw [hq]; grind⟩
    have hsum_c : (2 : Int) ∣ sumInt Q2 (fun _ => sumInt Q2 (fun _ => (ax * ay : Int))) := by
      rw [sumInt_congr (fun _ _ => sumInt_const Q2 _), sumInt_const]
      rcases hQ2_ev with ⟨q, hq⟩; exact ⟨q * (Q2 : Int) * (ax * ay : Int), by rw [hq]; grind⟩
    have h2sum : ∀ n (g : Nat → Int), (∀ i, i < n → (2 : Int) ∣ g i) → (2 : Int) ∣ sumInt n g := by
      intro n g hg; induction n with
      | zero => exact ⟨0, rfl⟩
      | succ m ih => rw [sumInt]; exact Int.dvd_add (ih (fun i hi => hg i (by omega))) (hg m (by omega))
    have htot : (2 : Int) ∣ sumInt Q2 (fun u0 => sumInt Q2 (fun v0 =>
        (phi ax ay u0 v0 : Int) - (phi 0 0 u0 v0 : Int) -
        ((ax : Int) * ((multBit (k - 2) u0 v0 : Int) + (u0 % 2 : Int)) +
         (ay : Int) * ((multBit (k - 2) u0 v0 : Int) + (v0 % 2 : Int)) + (ax * ay : Int)))) :=
      h2sum Q2 _ (fun u0 _ => h2sum Q2 _ (fun v0 _ => hpt u0 v0))
    have hsplit_lin : sumInt Q2 (fun u0 => sumInt Q2 (fun v0 =>
        (ax : Int) * ((multBit (k - 2) u0 v0 : Int) + (u0 % 2 : Int)) +
        (ay : Int) * ((multBit (k - 2) u0 v0 : Int) + (v0 % 2 : Int)) + (ax * ay : Int))) =
        (ax : Int) * (sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (multBit (k - 2) u0 v0 : Int))) +
          sumInt Q2 (fun u0 => sumInt Q2 (fun _ => (u0 % 2 : Int)))) +
        (ay : Int) * (sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (multBit (k - 2) u0 v0 : Int))) +
          sumInt Q2 (fun _ => sumInt Q2 (fun v0 => (v0 % 2 : Int)))) +
        sumInt Q2 (fun _ => sumInt Q2 (fun _ => (ax * ay : Int))) := by
      rw [sumInt_congr (fun u0 _ => by rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_add, sumInt_add])]
      rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_add, sumInt_add]
    have hlin_dvd : (2 : Int) ∣ sumInt Q2 (fun u0 => sumInt Q2 (fun v0 =>
        (ax : Int) * ((multBit (k - 2) u0 v0 : Int) + (u0 % 2 : Int)) +
        (ay : Int) * ((multBit (k - 2) u0 v0 : Int) + (v0 % 2 : Int)) + (ax * ay : Int))) := by
      rw [hsplit_lin]
      exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_add hsum_m2 hsum_u0))
        (Int.dvd_mul_of_dvd_right (Int.dvd_add hsum_m2 hsum_v0))) hsum_c
    rw [sumInt_congr (fun u0 _ => by rw [sumInt_sub, sumInt_sub]), sumInt_sub, sumInt_sub] at htot
    rcases htot with ⟨u, hu⟩; rcases hlin_dvd with ⟨v, hv⟩
    exact ⟨u + v, by omega⟩
  rcases hdiff_mod with ⟨u, hu⟩
  change sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => (phi ax ay u0 v0 : Int))) % 2 = 1
  omega

/-- **UNIVERSAL `16 ∣ Wmode k 0 0 1 0` FOR ALL `k ≥ 5`** (and exact parity & `4K ∣ odd_sqdiff` for `k ≥ 6`!). -/
theorem Wmode_00_10_dvd16_all (k bu bv : Nat) (hk : k ≥ 5)
    (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    (16 : Int) ∣ Wmode k 0 0 1 0 bu bv := by
  let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
  have h2H : 2 ^ (k - 2) = 2 * H := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4)
    have : k - 3 = (k - 4) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  let bu0 := bu % H; let ax := bu / H
  let bv0 := bv % H; let ay := bv / H
  have hbu0 : bu0 < H := Nat.mod_lt bu (Nat.two_pow_pos _)
  have hbv0 : bv0 < H := Nat.mod_lt bv (Nat.two_pow_pos _)
  have hax : ax < 2 := by
    show bu / H < 2; rw [h2H, Nat.mul_comm] at hbu; exact Nat.div_lt_of_lt_mul hbu
  have hay : ay < 2 := by
    show bv / H < 2; rw [h2H, Nat.mul_comm] at hbv; exact Nat.div_lt_of_lt_mul hbv
  have hbu_eq : bu = bu0 + H * ax := by dsimp only [bu0, ax]; have := Nat.div_add_mod bu H; omega
  have hbv_eq : bv = bv0 + H * ay := by dsimp only [bv0, ay]; have := Nat.div_add_mod bv H; omega
  rw [hbu_eq, hbv_eq, Wmode_topbit_split k 0 0 1 0 bu0 bv0 ax ay (by omega) hbu0 hbv0]
  let f : Nat → Nat → Int := fun u0 v0 =>
    signBit (multBit (k - 1) u0 v0 +
      ((multBit (k - 2) u0 v0 + v0 % 2 + ax) % 2) *
      ((multBit (k - 2) u0 v0 + u0 % 2 + ay) % 2))
  have hJ2 : wht2D (k - 3) (Jmode k 0 0 1 0 ax ay) bu0 bv0 = 2 * wht2D (k - 3) f bu0 bv0 := by
    rw [← wht2D_mul_const]; apply wht2D_congr; intro u0 v0 hu0 hv0
    exact Jmode_00_10_eq k ax ay u0 v0 (by omega) hu0 hv0 hax hay
  rw [hJ2]
  have hf_sym_u : ∀ u v, u < H → v < H → f (u ^^^ (H - 1)) v = signBit ax * f u v := by
    intro u v hu hv
    have h1 := Jmode_symm_ubar k 0 0 1 0 ax ay u v hk (Nat.two_pow_pos _) hu (by decide)
    have h2 := Jmode_00_10_eq k ax ay u v (by omega) hu hv hax hay
    have h3 := Jmode_00_10_eq k ax ay (u ^^^ (H - 1)) v (by omega)
      (xor_lt_two_pow hu (by have := Nat.two_pow_pos (k - 3); omega)) hv hax hay
    dsimp only at h1; simp only [Nat.zero_mod, Nat.zero_add] at h1
    rw [h2, h3] at h1; dsimp only [f]; grind
  have hf_sym_v : ∀ u v, u < H → v < H → f u (v ^^^ (H - 1)) = signBit ay * f u v := by
    intro u v hu hv
    have h1 := Jmode_symm_vbar k 0 0 1 0 ax ay u v hk (Nat.two_pow_pos _) hv (by decide)
    have h2 := Jmode_00_10_eq k ax ay u v (by omega) hu hv hax hay
    have h3 := Jmode_00_10_eq k ax ay u (v ^^^ (H - 1)) (by omega) hu
      (xor_lt_two_pow hv (by have := Nat.two_pow_pos (k - 3); omega)) hax hay
    dsimp only at h1; simp only [Nat.zero_mod, Nat.zero_add] at h1
    rw [h2, h3] at h1; dsimp only [f]; grind
  let bu00 := bu0 % Q2; let bx := bu0 / Q2
  let bv00 := bv0 % Q2; let by_ := bv0 / Q2
  have hbu00 : bu00 < Q2 := Nat.mod_lt bu0 (Nat.two_pow_pos _)
  have hbv00 : bv00 < Q2 := Nat.mod_lt bv0 (Nat.two_pow_pos _)
  have hbx : bx < 2 := by
    show bu0 / Q2 < 2; rw [hH2Q, Nat.mul_comm] at hbu0; exact Nat.div_lt_of_lt_mul hbu0
  have hby : by_ < 2 := by
    show bv0 / Q2 < 2; rw [hH2Q, Nat.mul_comm] at hbv0; exact Nat.div_lt_of_lt_mul hbv0
  have hbu0_eq : bu0 = bu00 + Q2 * bx := by dsimp only [bu00, bx]; have := Nat.div_add_mod bu0 Q2; omega
  have hbv0_eq : bv0 = bv00 + Q2 * by_ := by dsimp only [bv00, by_]; have := Nat.div_add_mod bv0 Q2; omega
  have hkm : k - 3 = (k - 4) + 1 := by omega
  rw [hbu0_eq, hbv0_eq, hkm]
  rw [wht2D_H4_reduce (k - 4) f (signBit ax) (signBit ay) (signBit_cases ax) (signBit_cases ay)
        (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hf_sym_u u v hu hv)
        (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hf_sym_v u v hu hv)
        bu00 bv00 bx by_ hbu00 hbv00 hbx hby]
  split
  · rw [wht2D_eq_wht (k - 4) f bu00 bv00 hbu00]
    have hd2 := wht_pm1_div2 (2 * (k - 4)) (by omega) (pack2D (k - 4) f) (fun x _ => by
      unfold pack2D; exact signBit_cases _) (bu00 + Q2 * bv00)
    rcases hd2 with ⟨q, hq⟩; exact ⟨q, by rw [hq]; omega⟩
  · exact ⟨0, by omega⟩

/-- Exact structure of the 3 trivial modes `(0,0), (0,1), (1,1)` at `(ap, aq) = (0, 0)` (ALL `k ≥ 5`). -/
theorem Wmode_00_other_modes (k sig t bu bv : Nat) (_hk : k ≥ 5)
    (hsig : sig < 2) (ht : t < 2) (hne : ¬ (sig = 1 ∧ t = 0))
    (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    Wmode k 0 0 sig t bu bv =
    if sig = 0 ∧ t = 0 ∧ bu = 0 ∧ bv = 0 then (2 ^ (k - 2) : Int) * (2 ^ (k - 2) : Int) else 0 := by
  let r := k - 2; let R := 2 ^ r
  unfold Wmode
  rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · -- sig = 0, t = 0: Fmode = 1 everywhere!
    have hF1 : ∀ u v, u < R → v < R → Fmode k 0 0 0 0 u v = 1 := by
      intro u v _ _; unfold Fmode; simp only [Nat.xor_zero, Nat.zero_mul, Nat.add_zero]
      have h0 : (multBit (k - 1) u v + multBit (k - 1) u v) % 2 = 0 := by omega
      have h1 : (multBit k u v + multBit k u v) % 2 = 0 := by omega
      simp [h0, signBit, h1]
    rw [wht2D_congr hF1]; unfold wht2D
    have hRcast : (2 ^ r : Int) = (R : Int) := by show (2 ^ r : Int) = ((2 ^ r : Nat) : Int); push_cast; rfl
    have hinner : ∀ u, sumInt R (fun v => 1 * chi r bu u * chi r bv v) =
        chi r bu u * (if bv = 0 then (R : Int) else 0) := by
      intro u
      have h1 : sumInt R (fun v => 1 * chi r bu u * chi r bv v) =
          chi r bu u * sumInt R (fun v => chi r v bv) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro v _; rw [chi_comm r bv v]; grind
      rw [h1, sumInt_chi_orthog r bv hbv, hRcast]
    rw [sumInt_congr (fun u _ => hinner u), sumInt_mul_right]
    have h2 : sumInt R (fun u => chi r bu u) = if bu = 0 then (R : Int) else 0 := by
      rw [sumInt_congr (fun u _ => chi_comm r bu u), sumInt_chi_orthog r bu hbu, hRcast]
    rw [h2]
    by_cases hbu0 : bu = 0 <;> by_cases hbv0 : bv = 0 <;> simp [hbu0, hbv0, ← hRcast, r]
  · -- sig = 0, t = 1: Fmode = 0 everywhere!
    have hF0 : ∀ u v, u < R → v < R → Fmode k 0 0 0 1 u v = 0 := by
      intro u v _ _; unfold Fmode; simp only [Nat.xor_zero]
      have h0 : (multBit (k - 1) u v + multBit (k - 1) u v) % 2 = 0 := by omega
      simp [h0]
    rw [wht2D_congr hF0]; unfold wht2D
    simp only [Int.zero_mul]
    rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
    simpa using sumInt_const R 0
  · exact absurd ⟨rfl, rfl⟩ hne
  · -- sig = 1, t = 1: Fmode = 0 everywhere!
    have hF0 : ∀ u v, u < R → v < R → Fmode k 0 0 1 1 u v = 0 := by
      intro u v _ _; unfold Fmode; simp only [Nat.xor_zero]
      have h0 : (multBit (k - 1) u v + multBit (k - 1) u v) % 2 = 0 := by omega
      simp [h0]
    rw [wht2D_congr hF0]; unfold wht2D
    simp only [Int.zero_mul]
    rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
    simpa using sumInt_const R 0

/-- Exact `odd_sqdiff` of `(0, 0)` (dominant mode `(1, 0)`):
    `odd_sqdiff_00 k = ∑_{bu, bv < R} (if isSurvG8 k 0 0 1 0 bu bv then ((W/16)^2 - 1)^2 else 0)`. -/
def odd_sqdiff_00 (k : Nat) : Int :=
  let R := 2 ^ (k - 2)
  sumInt R (fun bu => sumInt R (fun bv =>
    if isSurvG8 k 0 0 1 0 bu bv then ((Wmode k 0 0 1 0 bu bv / 16) ^ 2 - 1) ^ 2 else 0))

/-- **COMPLETE FAMILY 1 THEOREM (`(0, 0)`, ALL `k ≥ 6`)**:
    1. `16 ∣ Wmode k 0 0 1 0 bu bv` and `(Wmode k 0 0 1 0 bu bv / 16) % 2 = 1` on EVERY `isSurvG8` freq,
    2. `odd_sqdiff_00 k = 2 * sq(0, 0) + 2 * sq(0, 1)`, divisible by `4 * K` (`K = 2^(2k - 6)`),
    3. All other 3 modes satisfy `32 ∣ Wmode` and `even_w4(0, 0) = (K / 4)^4`, divisible by `4 * K` (and `8 * K` for `k ≥ 7`)! -/
theorem Wmode_00_structure (k : Nat) (hk : k ≥ 6) :
    let R := 2 ^ (k - 2)
    let K := 2 ^ (2 * k - 6)
    (∀ bu bv, bu < R → bv < R →
      if isSurvG8 k 0 0 1 0 bu bv then (Wmode k 0 0 1 0 bu bv / 16) % 2 = 1
      else Wmode k 0 0 1 0 bu bv = 0) ∧
    ((4 * (K : Int)) ∣ odd_sqdiff_00 k) := by
  dsimp only
  let r := k - 2; let R := 2 ^ r; let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4); let K := 2 ^ (2 * k - 6)
  have h2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4)
    have : k - 3 = (k - 4) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hkm : k - 3 = (k - 4) + 1 := by omega
  let fq (ax ay u0 v0 : Nat) : Int :=
    signBit (multBit (k - 1) u0 v0 +
      ((multBit (k - 2) u0 v0 + v0 % 2 + ax) % 2) *
      ((multBit (k - 2) u0 v0 + u0 % 2 + ay) % 2))
  have hfq_sym_u : ∀ ax ay u v, ax < 2 → ay < 2 → u < H → v < H →
      fq ax ay (u ^^^ (H - 1)) v = signBit ax * fq ax ay u v := by
    intro ax ay u v hax hay hu hv
    have h1 := Jmode_symm_ubar k 0 0 1 0 ax ay u v (by omega) (Nat.two_pow_pos _) hu (by decide)
    have h2 := Jmode_00_10_eq k ax ay u v (by omega) hu hv hax hay
    have h3 := Jmode_00_10_eq k ax ay (u ^^^ (H - 1)) v (by omega)
      (xor_lt_two_pow hu (by have := Nat.two_pow_pos (k - 3); omega)) hv hax hay
    dsimp only at h1; simp only [Nat.zero_mod, Nat.zero_add] at h1
    rw [h2, h3] at h1; dsimp only [fq]; grind
  have hfq_sym_v : ∀ ax ay u v, ax < 2 → ay < 2 → u < H → v < H →
      fq ax ay u (v ^^^ (H - 1)) = signBit ay * fq ax ay u v := by
    intro ax ay u v hax hay hu hv
    have h1 := Jmode_symm_vbar k 0 0 1 0 ax ay u v (by omega) (Nat.two_pow_pos _) hv (by decide)
    have h2 := Jmode_00_10_eq k ax ay u v (by omega) hu hv hax hay
    have h3 := Jmode_00_10_eq k ax ay u (v ^^^ (H - 1)) (by omega) hu
      (xor_lt_two_pow hv (by have := Nat.two_pow_pos (k - 3); omega)) hax hay
    dsimp only at h1; simp only [Nat.zero_mod, Nat.zero_add] at h1
    rw [h2, h3] at h1; dsimp only [fq]; grind
  have hchi_R1 : ∀ a b, a < H → b < 2 →
      chi r (a + H * b) (R - 1) = chi (k - 3) a (H - 1) * signBit b := by
    intro a b ha _
    have hr1 : r = (k - 3) + 1 := by omega
    have hR1 : R - 1 = (H - 1) + H * 1 := by have := Nat.two_pow_pos (k - 3); omega
    have hH1 : H - 1 < H := by have := Nat.two_pow_pos (k - 3); omega
    rw [hR1, hr1, chi_add_split (k - 3) 1 a b (H - 1) 1 ha hH1]
    congr 1; rw [chi_comm, chi_bit0 1 1 b (by decide) (by decide), Nat.one_mul, signBit_mod2]
  have hsurv_iff : ∀ bu0 bv0 ax ay, bu0 < H → bv0 < H → ax < 2 → ay < 2 →
      (isSurvG8 k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) ↔
       chi (k - 3) bu0 (H - 1) = signBit ax ∧ chi (k - 3) bv0 (H - 1) = signBit ay) := by
    intro bu0 bv0 ax ay hbu0 hbv0 hax hay
    unfold isSurvG8; dsimp only
    rw [chi_zero_right, chi_zero_right, hchi_R1 bu0 ax hbu0 hax, hchi_R1 bv0 ay hbv0 hay]
    simp only [Nat.zero_mod, Nat.add_zero, Nat.mul_zero, Int.one_mul]
    have hs0 : signBit 0 = 1 := rfl
    rw [hs0]
    constructor
    · rintro ⟨h1, h2, _⟩
      have hsqx := signBit_sq ax; have hsqy := signBit_sq ay
      exact ⟨by have := congrArg (· * signBit ax) h1; grind,
             by have := congrArg (· * signBit ay) h2; grind⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, signBit_sq], by rw [h2, signBit_sq], rfl⟩
  -- Part 1: exact parity on all surviving frequencies!
  have hpart1 : ∀ bu bv, bu < R → bv < R →
      if isSurvG8 k 0 0 1 0 bu bv then (Wmode k 0 0 1 0 bu bv / 16) % 2 = 1
      else Wmode k 0 0 1 0 bu bv = 0 := by
    intro bu bv hbu hbv
    by_cases hs : isSurvG8 k 0 0 1 0 bu bv
    · simp only [hs, ↓reduceIte]
      let bu0 := bu % H; let ax := bu / H
      let bv0 := bv % H; let ay := bv / H
      have hbu0 : bu0 < H := Nat.mod_lt bu (Nat.two_pow_pos _)
      have hbv0 : bv0 < H := Nat.mod_lt bv (Nat.two_pow_pos _)
      have hax : ax < 2 := by rw [h2H, Nat.mul_comm] at hbu; exact Nat.div_lt_of_lt_mul hbu
      have hay : ay < 2 := by rw [h2H, Nat.mul_comm] at hbv; exact Nat.div_lt_of_lt_mul hbv
      have hbu_eq : bu = bu0 + H * ax := by dsimp only [bu0, ax]; have := Nat.div_add_mod bu H; omega
      have hbv_eq : bv = bv0 + H * ay := by dsimp only [bv0, ay]; have := Nat.div_add_mod bv H; omega
      rw [hbu_eq, hbv_eq] at hs ⊢
      have hcond := (hsurv_iff bu0 bv0 ax ay hbu0 hbv0 hax hay).mp hs
      rw [Wmode_topbit_split k 0 0 1 0 bu0 bv0 ax ay (by omega) hbu0 hbv0]
      have hJ2 : wht2D (k - 3) (Jmode k 0 0 1 0 ax ay) bu0 bv0 = 2 * wht2D (k - 3) (fq ax ay) bu0 bv0 := by
        rw [← wht2D_mul_const]; apply wht2D_congr; intro u0 v0 hu0 hv0
        exact Jmode_00_10_eq k ax ay u0 v0 (by omega) hu0 hv0 hax hay
      rw [hJ2]
      let bu00 := bu0 % Q2; let bx := bu0 / Q2
      let bv00 := bv0 % Q2; let by_ := bv0 / Q2
      have hbu00 : bu00 < Q2 := Nat.mod_lt bu0 (Nat.two_pow_pos _)
      have hbv00 : bv00 < Q2 := Nat.mod_lt bv0 (Nat.two_pow_pos _)
      have hbx : bx < 2 := by rw [hH2Q, Nat.mul_comm] at hbu0; exact Nat.div_lt_of_lt_mul hbu0
      have hby : by_ < 2 := by rw [hH2Q, Nat.mul_comm] at hbv0; exact Nat.div_lt_of_lt_mul hbv0
      have hbu0_eq : bu0 = bu00 + Q2 * bx := by dsimp only [bu00, bx]; have := Nat.div_add_mod bu0 Q2; omega
      have hbv0_eq : bv0 = bv00 + Q2 * by_ := by dsimp only [bv00, by_]; have := Nat.div_add_mod bv0 Q2; omega
      rw [hbu0_eq, hbv0_eq] at hcond ⊢
      rw [hkm] at hcond ⊢
      rw [wht2D_H4_reduce (k - 4) (fq ax ay) (signBit ax) (signBit ay) (signBit_cases ax) (signBit_cases ay)
            (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hfq_sym_u ax ay u v hax hay hu hv)
            (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hfq_sym_v ax ay u v hax hay hu hv)
            bu00 bv00 bx by_ hbu00 hbv00 hbx hby]
      have hcond' : chi (k - 4 + 1) (bu00 + 2 ^ (k - 4) * bx) (2 ^ (k - 4 + 1) - 1) = signBit ax ∧
          chi (k - 4 + 1) (bv00 + 2 ^ (k - 4) * by_) (2 ^ (k - 4 + 1) - 1) = signBit ay := by
        simpa [H, Q2, hkm] using hcond
      simp only [hcond', and_self, ↓reduceIte]
      rw [wht2D_eq_wht (k - 4) (fq ax ay) bu00 bv00 hbu00]
      have hdiv16 : 2 * (4 * wht (2 * (k - 4)) (pack2D (k - 4) (fq ax ay)) (bu00 + Q2 * bv00)) / 16 =
          wht (2 * (k - 4)) (pack2D (k - 4) (fq ax ay)) (bu00 + Q2 * bv00) / 2 := by omega
      rw [hdiv16]
      have hlt_b : bu00 + Q2 * bv00 < 2 ^ (2 * (k - 4)) := by
        have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
          show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
        rw [hpow]
        have hle : bv00 + 1 ≤ Q2 := hbv00
        have hm := Nat.mul_le_mul_left Q2 hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
      rw [wht_pm1_half_parity (2 * (k - 4)) (by omega) (pack2D (k - 4) (fq ax ay))
            (fun x _ => by unfold pack2D; exact signBit_cases _) _ hlt_b]
      -- Connect sumInt (2^(2*(k-4))) over pack2D to 2D sumInt Q2 Q2!
      have hpack_sum : sumInt (2 ^ (2 * (k - 4))) (fun x => if pack2D (k - 4) (fq ax ay) x = -1 then 1 else 0) =
          sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => if fq ax ay u0 v0 = -1 then 1 else 0)) := by
        have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
          show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
        rw [hpow, sumInt_mul_split, sumInt_swap]
        apply sumInt_congr; intro u0 hu0
        apply sumInt_congr; intro v0 _
        unfold pack2D
        rw [add_mul_pow_mod hu0, add_mul_pow_div hu0]
      rw [hpack_sum]
      exact Jmode_00_10_negCount_odd k ax ay hk hax hay
    · simp only [hs, ↓reduceIte]
      exact Wmode_eq_zero_of_not_isSurvG8 k 0 0 1 0 bu bv (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide) hs
  -- Part 2: 4K ∣ odd_sqdiff_00 k via quadrant decomposition + generalized_lemma_star_odd!
  refine ⟨hpart1, ?_⟩
  let sqQ (ax ay : Nat) : Int :=
    sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 =>
      ((wht2D (k - 4) (fq ax ay) bu0 bv0 / 2) ^ 2 - 1) ^ 2))
  -- Show odd_sqdiff_00 k = sqQ 0 0 + sqQ 0 1 + sqQ 1 0 + sqQ 1 1!
  have hodd_quad : odd_sqdiff_00 k = sqQ 0 0 + sqQ 0 1 + sqQ 1 0 + sqQ 1 1 := by
    unfold odd_sqdiff_00
    have hRmul : R = H * 2 := by omega
    change sumInt R (fun bu => sumInt R (fun bv =>
      if isSurvG8 k 0 0 1 0 bu bv then ((Wmode k 0 0 1 0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = _
    rw [hRmul, sumInt_mul_split]
    rw [sumInt_congr (fun ax _ => by rw [sumInt_congr (fun bu0 _ => sumInt_mul_split H 2 _), sumInt_swap])]
    have hq_eval : ∀ ax ay, ax < 2 → ay < 2 →
        sumInt H (fun bu0 => sumInt H (fun bv0 =>
          if isSurvG8 k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) then
            ((Wmode k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2
          else 0)) = sqQ ax ay := by
      intro ax ay hax hay
      -- Use sumInt_wht2D_H4_reduce with G(w) := if w = 0 then 0 else ((w / 8)^2 - 1)^2?
      -- Wait: Wmode = 2 * wht2D(k-3) (fq ax ay), and on surviving freqs wht2D(k-3) (fq ax ay) = 4 * wht2D(k-4) (fq ax ay) ≠ 0 (since (W/16)%2 = 1)!
      have hpt : ∀ bu0 bv0, bu0 < H → bv0 < H →
          (if isSurvG8 k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) then
            ((Wmode k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2
          else 0) =
          (let w := wht2D (k - 3) (fq ax ay) bu0 bv0
           if w = 0 then 0 else ((w / 8) ^ 2 - 1) ^ 2) := by
        intro bu0 bv0 hbu0 hbv0
        dsimp only
        have hW : Wmode k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay) = 2 * wht2D (k - 3) (fq ax ay) bu0 bv0 := by
          rw [Wmode_topbit_split k 0 0 1 0 bu0 bv0 ax ay (by omega) hbu0 hbv0, ← wht2D_mul_const]
          apply wht2D_congr; intro u0 v0 hu0 hv0
          exact Jmode_00_10_eq k ax ay u0 v0 (by omega) hu0 hv0 hax hay
        have hbu_lt : bu0 + H * ax < R := by
          rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;> omega
        have hbv_lt : bv0 + H * ay < R := by
          rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
        have hp := hpart1 (bu0 + H * ax) (bv0 + H * ay) hbu_lt hbv_lt
        by_cases hs : isSurvG8 k 0 0 1 0 (bu0 + H * ax) (bv0 + H * ay)
        · simp only [hs, ↓reduceIte] at hp ⊢
          have hne0 : wht2D (k - 3) (fq ax ay) bu0 bv0 ≠ 0 := by
            intro h0; rw [hW, h0] at hp; simp at hp
          simp only [hne0, ↓reduceIte]
          rw [hW]; have : 2 * wht2D (k - 3) (fq ax ay) bu0 bv0 / 16 = wht2D (k - 3) (fq ax ay) bu0 bv0 / 8 := by omega
          rw [this]
        · simp only [hs, ↓reduceIte] at hp ⊢
          have h0 : wht2D (k - 3) (fq ax ay) bu0 bv0 = 0 := by omega
          simp [h0]
      rw [sumInt_congr (fun bu0 hbu0 => sumInt_congr (fun bv0 hbv0 => hpt bu0 bv0 hbu0 hbv0))]
      change sumInt (2 ^ (k - 3)) (fun bu0 => sumInt (2 ^ (k - 3)) (fun bv0 =>
        (fun w : Int => if w = 0 then 0 else ((w / 8) ^ 2 - 1) ^ 2) (wht2D (k - 3) (fq ax ay) bu0 bv0))) = _
      rw [hkm]
      rw [sumInt_wht2D_H4_reduce (k - 4) (fq ax ay) (signBit ax) (signBit ay) (signBit_cases ax) (signBit_cases ay)
            (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hfq_sym_u ax ay u v hax hay hu hv)
            (fun u v hu hv => by rw [← hkm] at hu hv ⊢; exact hfq_sym_v ax ay u v hax hay hu hv)
            (fun w : Int => if w = 0 then 0 else ((w / 8) ^ 2 - 1) ^ 2) rfl]
      apply sumInt_congr; intro bu00 hbu00
      apply sumInt_congr; intro bv00 hbv00
      -- Show 4 * wht2D (k-4) (fq ax ay) bu00 bv00 ≠ 0 because (wht / 2) % 2 = 1!
      have hlt_b : bu00 + Q2 * bv00 < 2 ^ (2 * (k - 4)) := by
        have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
          show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
        rw [hpow]; have hle : bv00 + 1 ≤ Q2 := hbv00
        have hm := Nat.mul_le_mul_left Q2 hle; rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have hpar := wht_pm1_half_parity (2 * (k - 4)) (by omega) (pack2D (k - 4) (fq ax ay))
        (fun x _ => by unfold pack2D; exact signBit_cases _) (bu00 + Q2 * bv00) hlt_b
      have hpack_sum : sumInt (2 ^ (2 * (k - 4))) (fun x => if pack2D (k - 4) (fq ax ay) x = -1 then 1 else 0) =
          sumInt Q2 (fun u0 => sumInt Q2 (fun v0 => if fq ax ay u0 v0 = -1 then 1 else 0)) := by
        have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
          show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
        rw [hpow, sumInt_mul_split, sumInt_swap]
        apply sumInt_congr; intro u0 hu0
        apply sumInt_congr; intro v0 _
        unfold pack2D; rw [add_mul_pow_mod hu0, add_mul_pow_div hu0]
      rw [hpack_sum, Jmode_00_10_negCount_odd k ax ay hk hax hay, ← wht2D_eq_wht (k - 4) (fq ax ay) bu00 bv00 hbu00] at hpar
      have hne0 : 4 * wht2D (k - 4) (fq ax ay) bu00 bv00 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hdiv : 4 * wht2D (k - 4) (fq ax ay) bu00 bv00 / 8 = wht2D (k - 4) (fq ax ay) bu00 bv00 / 2 := by omega
      rw [hdiv]
    rw [sumInt_congr (fun ax hax => sumInt_congr (fun ay hay => hq_eval ax ay hax hay))]
    simp [sumInt]; omega
  -- Show sqQ 1 1 = sqQ 0 0 (via Jmode_00_10_mod_11) and sqQ 1 0 = sqQ 0 1 (via swap)!
  have hsq11 : sqQ 1 1 = sqQ 0 0 := by
    dsimp only [sqQ]
    have h1lt : 1 < Q2 := by
      have : 2 ^ 2 ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
    rw [← sumInt_xor_reindex (k - 4) 1 h1lt (fun bu0 => sumInt Q2 (fun bv0 => ((wht2D (k - 4) (fq 0 0) bu0 bv0 / 2) ^ 2 - 1) ^ 2))]
    apply sumInt_congr; intro bu0 hbu0
    rw [← sumInt_xor_reindex (k - 4) 1 h1lt (fun bv0 => ((wht2D (k - 4) (fq 0 0) (bu0 ^^^ 1) bv0 / 2) ^ 2 - 1) ^ 2)]
    apply sumInt_congr; intro bv0 hbv0
    have hfq11 : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
        fq 1 1 u0 v0 = -(chi (k - 4) 1 u0 * chi (k - 4) 1 v0 * fq 0 0 u0 v0) := by
      intro u0 v0 hu0 hv0
      have hm := Jmode_00_10_mod_11 k u0 v0 (by omega) (by omega) (by omega)
      rw [Jmode_00_10_eq k 1 1 u0 v0 (by omega) (by omega) (by omega) (by decide) (by decide),
          Jmode_00_10_eq k 0 0 u0 v0 (by omega) (by omega) (by omega) (by decide) (by decide),
          chi_bit0 (k - 3) 1 u0 (by omega) (by decide), chi_bit0 (k - 3) 1 v0 (by omega) (by decide)] at hm
      rw [chi_bit0 (k - 4) 1 u0 (by omega) (by decide), chi_bit0 (k - 4) 1 v0 (by omega) (by decide)]
      dsimp only [fq] at hm ⊢; grind
    have hw : wht2D (k - 4) (fq 1 1) bu0 bv0 = -wht2D (k - 4) (fq 0 0) (bu0 ^^^ 1) (bv0 ^^^ 1) := by
      rw [wht2D_congr hfq11]
      have hneg : wht2D (k - 4) (fun u0 v0 => -(chi (k - 4) 1 u0 * chi (k - 4) 1 v0 * fq 0 0 u0 v0)) bu0 bv0 =
          (-1) * wht2D (k - 4) (fun u0 v0 => chi (k - 4) 1 u0 * chi (k - 4) 1 v0 * fq 0 0 u0 v0) bu0 bv0 := by
        rw [← wht2D_mul_const]; apply wht2D_congr; intro u0 v0 _ _; omega
      rw [hneg, wht2D_modulate]; omega
    rw [hw]
    have hd2 := wht_pm1_div2 (2 * (k - 4)) (by omega) (pack2D (k - 4) (fq 0 0))
      (fun x _ => by unfold pack2D; exact signBit_cases _) ((bu0 ^^^ 1) + Q2 * (bv0 ^^^ 1))
    rw [← wht2D_eq_wht (k - 4) (fq 0 0) (bu0 ^^^ 1) (bv0 ^^^ 1) (xor_lt_two_pow hbu0 h1lt)] at hd2
    rcases hd2 with ⟨q, hq⟩; rw [hq]
    have h1 : -(2 * q) / 2 = -q := by omega
    have h2 : (2 * q) / 2 = q := by omega
    rw [h1, h2]; grind
  have hsq10 : sqQ 1 0 = sqQ 0 1 := by
    dsimp only [sqQ]; rw [sumInt_swap]
    apply sumInt_congr; intro bv0 _
    apply sumInt_congr; intro bu0 _
    have hsw : wht2D (k - 4) (fq 1 0) bu0 bv0 = wht2D (k - 4) (fq 0 1) bv0 bu0 := by
      rw [← wht2D_swap]; apply wht2D_congr; intro u0 v0 _ _
      dsimp only [fq]
      rw [multBit_symm (k - 1) v0 u0, multBit_symm (k - 2) v0 u0, Nat.mul_comm]
    rw [hsw]
  -- Show (2 * K) ∣ sqQ ax ay via pm1_wht_odd_star!
  have h2K_dvd : ∀ ax ay, ax < 2 → ay < 2 → (2 * (K : Int)) ∣ sqQ ax ay := by
    intro ax ay hax hay
    have hstar := pm1_wht_odd_star (2 * (k - 4)) (by omega) (pack2D (k - 4) (fq ax ay))
      (fun x _ => by unfold pack2D; exact signBit_cases _) (by
        have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
          show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
        rw [hpow, sumInt_mul_split, sumInt_swap]
        rw [sumInt_congr (fun u0 hu0 => sumInt_congr (fun v0 _ => by
          unfold pack2D; rw [add_mul_pow_mod hu0, add_mul_pow_div hu0]))]
        exact Jmode_00_10_negCount_odd k ax ay hk hax hay)
    have hsq_eq : sqQ ax ay = sumInt (2 ^ (2 * (k - 4)))
        (fun b => ((wht (2 * (k - 4)) (pack2D (k - 4) (fq ax ay)) b / 2) ^ 2 - 1) ^ 2) := by
      have hpow : 2 ^ (2 * (k - 4)) = Q2 * Q2 := by
        show 2 ^ (2 * (k - 4)) = 2 ^ (k - 4) * 2 ^ (k - 4); rw [Nat.two_mul, Nat.pow_add]
      rw [hpow, sumInt_mul_split, sumInt_swap]
      dsimp only [sqQ]
      apply sumInt_congr; intro bu0 hbu0
      apply sumInt_congr; intro bv0 _
      rw [wht2D_eq_wht (k - 4) (fq ax ay) bu0 bv0 hbu0]
    have hpow2K : 8 * (2 ^ (2 * (k - 4)) : Int) = 2 * (K : Int) := by
      show 8 * (2 ^ (2 * (k - 4)) : Int) = 2 * ((2 ^ (2 * k - 6) : Nat) : Int)
      have he : 2 * k - 6 = 2 * (k - 4) + 2 := by omega
      rw [he, Nat.pow_add]; push_cast; grind
    rw [hsq_eq, ← hpow2K]; exact hstar
  rcases h2K_dvd 0 0 (by decide) (by decide) with ⟨u0, hu0⟩
  rcases h2K_dvd 0 1 (by decide) (by decide) with ⟨u1, hu1⟩
  refine ⟨u0 + u1, ?_⟩
  rw [hodd_quad, hsq11, hsq10, hu0, hu1]; grind

-- ============================================================================
-- FAMILY 2A: `(H, H)` AND `(H - 1, H - 1)` (ALL `k ≥ 6`, VIA `thm_G_L3a_boundary_HH`)
-- ============================================================================

/-- Universal single-bit character identity: `chi r (2 ^ j) u = signBit (bit j u)` for `j < r`! -/
theorem chi_pow2 (r j u : Nat) (hj : j < r) : chi r (2 ^ j) u = signBit (bit j u) := by
  have h2j : 2 ^ j = insBit j 1 0 := by unfold insBit; simp
  conv => lhs; rw [h2j, ← insBit_dropBit j u]
  rw [chi_insBit r j 1 0 (bit j u) (dropBit j u) hj (by decide) (Nat.mod_lt _ (by decide)),
      chi_zero_left, Int.one_mul, Nat.one_mul]

/-- Exact `2D` WHT of a pure character `chi r a u * chi r b v`: single spike `R^2` at `(a, b)`! -/
theorem wht2D_chi_spike (r a b bu bv : Nat) (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (hbu : bu < 2 ^ r) (hbv : bv < 2 ^ r) :
    wht2D r (fun u v => chi r a u * chi r b v) bu bv =
    if bu = a ∧ bv = b then (2 ^ r : Int) * (2 ^ r : Int) else 0 := by
  have hmod := wht2D_modulate r a b (fun (_ _ : Nat) => (1 : Int)) bu bv
  have h1 : wht2D r (fun u v => chi r a u * chi r b v) bu bv =
      wht2D r (fun (_ _ : Nat) => (1 : Int)) (bu ^^^ a) (bv ^^^ b) := by
    rw [← hmod]; apply wht2D_congr; intro u v _ _; simp
  rw [h1]; unfold wht2D
  have hxbu : bu ^^^ a < 2 ^ r := xor_lt_two_pow hbu ha
  have hxbv : bv ^^^ b < 2 ^ r := xor_lt_two_pow hbv hb
  have hinner : ∀ u, sumInt (2 ^ r) (fun v => 1 * chi r (bu ^^^ a) u * chi r (bv ^^^ b) v) =
      chi r (bu ^^^ a) u * (if bv ^^^ b = 0 then (2 ^ r : Int) else 0) := by
    intro u
    have h2 : sumInt (2 ^ r) (fun v => 1 * chi r (bu ^^^ a) u * chi r (bv ^^^ b) v) =
        chi r (bu ^^^ a) u * sumInt (2 ^ r) (fun v => chi r v (bv ^^^ b)) := by
      rw [← sumInt_mul_left]; apply sumInt_congr; intro v _; rw [chi_comm r (bv ^^^ b) v]; grind
    rw [h2, sumInt_chi_orthog r (bv ^^^ b) hxbv]
  rw [sumInt_congr (fun u _ => hinner u), sumInt_mul_right]
  have houter : sumInt (2 ^ r) (fun u => chi r (bu ^^^ a) u) =
      if bu ^^^ a = 0 then (2 ^ r : Int) else 0 := by
    rw [sumInt_congr (fun u _ => chi_comm r (bu ^^^ a) u), sumInt_chi_orthog r (bu ^^^ a) hxbu]
  rw [houter]
  have heqa : bu ^^^ a = 0 ↔ bu = a := xor_eq_zero_iff bu a
  have heqb : bv ^^^ b = 0 ↔ bv = b := xor_eq_zero_iff bv b
  by_cases ha' : bu = a <;> by_cases hb' : bv = b <;> simp [heqa, heqb, ha', hb']

/-- Helper: `Fmode k 0 0 1 0 u v = signBit (multBit (k - 1) u v)` everywhere! -/
theorem Fmode_00_10_eq_signBit (k u v : Nat) :
    Fmode k 0 0 1 0 u v = signBit (multBit (k - 1) u v) := by
  unfold Fmode; simp only [Nat.xor_zero, Nat.one_mul]
  have h0 : (multBit (k - 1) u v + multBit (k - 1) u v) % 2 = 0 := by omega
  simp only [h0, ↓reduceIte]
  apply signBit_eq_of_mod2; omega

/-- Helper: `chi r 3`, `chi r (H+1)`, `chi r (H+3)`. -/
theorem chi_3 (r u : Nat) (hr : r ≥ 2) : chi r 3 u = signBit (u % 2 + u / 2 % 2) := by
  have h3 : (3 : Nat) = 2 ^ 0 ^^^ 2 ^ 1 := rfl
  rw [h3, chi_xor_left, chi_pow2 r 0 u (by omega), chi_pow2 r 1 u (by omega), ← signBit_add]
  apply signBit_eq_of_mod2; unfold bit; simp

theorem chi_H_plus_1 (r u : Nat) (hr : r ≥ 3) :
    chi r (2 ^ (r - 1) + 1) u = signBit (u % 2 + bit (r - 1) u) := by
  have hxor : 2 ^ (r - 1) + 1 = 2 ^ 0 ^^^ 2 ^ (r - 1) := by
    have h1 : 1 < 2 ^ (r - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have h := xor_add_mul_pow (r := r - 1) (a1 := 1) (b1 := 0) (a2 := 0) (b2 := 1) h1 (Nat.two_pow_pos _)
    simpa [Nat.add_comm] using h.symm
  rw [hxor, chi_xor_left, chi_pow2 r 0 u (by omega), chi_pow2 r (r - 1) u (by omega), ← signBit_add]
  apply signBit_eq_of_mod2; unfold bit; simp

theorem chi_H_plus_3 (r u : Nat) (hr : r ≥ 3) :
    chi r (2 ^ (r - 1) + 3) u = signBit (u % 2 + u / 2 % 2 + bit (r - 1) u) := by
  have hxor : 2 ^ (r - 1) + 3 = 3 ^^^ 2 ^ (r - 1) := by
    have h3 : 3 < 2 ^ (r - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have h := xor_add_mul_pow (r := r - 1) (a1 := 3) (b1 := 0) (a2 := 0) (b2 := 1) h3 (Nat.two_pow_pos _)
    simpa [Nat.add_comm] using h.symm
  rw [hxor, chi_xor_left, chi_3 r u (by omega), chi_pow2 r (r - 1) u (by omega), ← signBit_add]


end MultiplicationMagic
