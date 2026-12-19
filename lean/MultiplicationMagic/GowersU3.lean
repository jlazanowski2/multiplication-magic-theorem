/-
  MultiplicationMagic/GowersU3.lean
  Exact equivalence between `pauli4Sum m f`, the Gowers `U^3` 3-cube sum `gowers3Sum m f`,
  and the odd-parallelepiped count `N_odd m f`, plus affine-bijection invariance of `pauli4Sum`.

  Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import MultiplicationMagic.Column4Ignition

namespace MultiplicationMagic

/-- 2-cube Gowers `U^2` integer sum `∑_{x, h1, h2 < 2^m} ∏_{ε ∈ {0,1}^2} F(x ^^^ ε·h)`. -/
def gowers2Int (m : Nat) (F : Nat → Int) : Int :=
  sumInt (2 ^ m) (fun x =>
    sumInt (2 ^ m) (fun h1 =>
      sumInt (2 ^ m) (fun h2 =>
        F x * F (x ^^^ h1) * F (x ^^^ h2) * F (x ^^^ h1 ^^^ h2))))

/-- Boolean 2-cube Gowers `U^2` sum for `F x = signBit (f x)`. -/
def gowers2Sum (m : Nat) (f : Nat → Nat) : Int :=
  gowers2Int m (fun x => signBit (f x))

/-- 3-cube Gowers `U^3` integer sum `∑_{x, h1, h2, h3 < 2^m} ∏_{ε ∈ {0,1}^3} signBit (f (x ^^^ ε·h))`. -/
def gowers3Sum (m : Nat) (f : Nat → Nat) : Int :=
  sumInt (2 ^ m) (fun x =>
    sumInt (2 ^ m) (fun h1 =>
      sumInt (2 ^ m) (fun h2 =>
        sumInt (2 ^ m) (fun h3 =>
          signBit (f x) * signBit (f (x ^^^ h1)) *
          signBit (f (x ^^^ h2)) * signBit (f (x ^^^ h1 ^^^ h2)) *
          signBit (f (x ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h3)) *
          signBit (f (x ^^^ h2 ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h2 ^^^ h3))))))

/-- Third-order discrete derivative `D_{h1} D_{h2} D_{h3} f(x)` mod 2. -/
@[inline] def deriv3 (f : Nat → Nat) (x h1 h2 h3 : Nat) : Nat :=
  (f x + f (x ^^^ h1) + f (x ^^^ h2) + f (x ^^^ h1 ^^^ h2) +
   f (x ^^^ h3) + f (x ^^^ h1 ^^^ h3) + f (x ^^^ h2 ^^^ h3) + f (x ^^^ h1 ^^^ h2 ^^^ h3)) % 2

/-- Count `N_odd m f` of 3-cubes `(x, h1, h2, h3) ∈ [0, 2^m)^4` where `D_{h1} D_{h2} D_{h3} f(x) = 1`. -/
def N_odd (m : Nat) (f : Nat → Nat) : Nat :=
  sumNat (2 ^ m) (fun x =>
    sumNat (2 ^ m) (fun h1 =>
      sumNat (2 ^ m) (fun h2 =>
        sumNat (2 ^ m) (fun h3 => deriv3 f x h1 h2 h3))))

private theorem sumInt_mul_right_g (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    change sumInt k (fun i => f i * c) + f k * c = (sumInt k f + f k) * c
    rw [ih]; grind

private theorem natCast_two_pow_g (m : Nat) : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl

private theorem sumNat_to_sumInt_g (n : Nat) (f : Nat → Nat) :
    ((sumNat n f : Nat) : Int) = sumInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ((sumNat k f + f k : Nat) : Int) = sumInt k (fun i => (f i : Int)) + (f k : Int)
    rw [Int.natCast_add, ih]

/-- Exact 4th-moment Parseval / Gowers `U^2` identity:
    `∑_{b < 2^m} (wht m F b)^4 = 2^m * gowers2Int m F`. -/
theorem sum_wht_fourth_eq_gowers2 (m : Nat) (F : Nat → Int) :
    sumInt (2 ^ m) (fun b => (wht m F b) ^ 4) = (2 : Int) ^ m * gowers2Int m F := by
  -- Expand `(wht m F b)^4` into a 4-fold sum over `x, y, z, w < 2^m`
  have hexp : ∀ b, b < 2 ^ m →
      (wht m F b) ^ 4 =
      sumInt (2 ^ m) (fun x =>
        sumInt (2 ^ m) (fun y =>
          sumInt (2 ^ m) (fun z =>
            sumInt (2 ^ m) (fun w =>
              F x * F y * F z * F w * chi m (x ^^^ y ^^^ z ^^^ w) b)))) := by
    intro b _
    have h4 : (wht m F b) ^ 4 = ((wht m F b * wht m F b) * wht m F b) * wht m F b := by
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    rw [h4]
    unfold wht
    -- Pull inner sums out one by one
    have h2 : sumInt (2 ^ m) (fun x => F x * chi m b x) * sumInt (2 ^ m) (fun y => F y * chi m b y) =
        sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => F x * F y * chi m (x ^^^ y) b)) := by
      rw [← sumInt_mul_right_g]
      apply sumInt_congr; intro x _
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro y _
      have hc : chi m b x * chi m b y = chi m (x ^^^ y) b := by
        rw [← chi_xor_right, chi_comm]
      grind
    rw [h2, ← sumInt_mul_right_g]
    have h3 : sumInt (2 ^ m) (fun x =>
          sumInt (2 ^ m) (fun y => F x * F y * chi m (x ^^^ y) b) *
          sumInt (2 ^ m) (fun z => F z * chi m b z)) =
        sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z =>
          F x * F y * F z * chi m (x ^^^ y ^^^ z) b))) := by
      apply sumInt_congr; intro x _
      rw [← sumInt_mul_right_g]
      apply sumInt_congr; intro y _
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro z _
      have hc : chi m (x ^^^ y) b * chi m b z = chi m (x ^^^ y ^^^ z) b := by
        rw [chi_comm m (x ^^^ y) b, ← chi_xor_right, chi_comm]
      grind
    rw [h3, ← sumInt_mul_right_g]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_right_g]
    apply sumInt_congr; intro y _
    rw [← sumInt_mul_right_g]
    apply sumInt_congr; intro z _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro w _
    have hc : chi m (x ^^^ y ^^^ z) b * chi m b w = chi m (x ^^^ y ^^^ z ^^^ w) b := by
      rw [chi_comm m (x ^^^ y ^^^ z) b, ← chi_xor_right, chi_comm]
    grind
  rw [sumInt_congr hexp]
  -- Swap `b` inside all 4 sums!
  rw [sumInt_swap]
  have hs1 : ∀ x, x < 2 ^ m →
      sumInt (2 ^ m) (fun b =>
        sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z => sumInt (2 ^ m) (fun w =>
          F x * F y * F z * F w * chi m (x ^^^ y ^^^ z ^^^ w) b)))) =
      sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z => sumInt (2 ^ m) (fun w =>
        F x * F y * F z * F w * sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b)))) := by
    intro x _
    rw [sumInt_swap]; apply sumInt_congr; intro y _
    rw [sumInt_swap]; apply sumInt_congr; intro z _
    rw [sumInt_swap]; apply sumInt_congr; intro w _
    rw [sumInt_mul_left]
  rw [sumInt_congr hs1]
  -- Evaluate `∑_b chi m (x ^^^ y ^^^ z ^^^ w) b = if w = x ^^^ y ^^^ z then 2^m else 0`!
  have hcollapse : ∀ x, x < 2 ^ m →
      sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z => sumInt (2 ^ m) (fun w =>
        F x * F y * F z * F w * sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b)))) =
      (2 : Int) ^ m * sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
        F x * F (x ^^^ h1) * F (x ^^^ h2) * F (x ^^^ h1 ^^^ h2))) := by
    intro x hx
    have hinner : ∀ y, y < 2 ^ m → ∀ z, z < 2 ^ m →
        sumInt (2 ^ m) (fun w =>
          F x * F y * F z * F w * sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b)) =
        (2 : Int) ^ m * (F x * F y * F z * F (x ^^^ y ^^^ z)) := by
      intro y hy z hz
      have hxyz : x ^^^ y ^^^ z < 2 ^ m := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy) hz
      have hterm : ∀ w, w < 2 ^ m →
          F x * F y * F z * F w * sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b) =
          if w = x ^^^ y ^^^ z then (2 : Int) ^ m * (F x * F y * F z * F (x ^^^ y ^^^ z)) else 0 := by
        intro w hw
        have hlt : x ^^^ y ^^^ z ^^^ w < 2 ^ m := Nat.xor_lt_two_pow hxyz hw
        have hch : sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b) =
            sumInt (2 ^ m) (fun b => chi m b (x ^^^ y ^^^ z ^^^ w)) :=
          sumInt_congr (fun b _ => chi_comm m _ b)
        rw [hch, sumInt_chi_orthog m (x ^^^ y ^^^ z ^^^ w) hlt]
        by_cases heq : w = x ^^^ y ^^^ z
        · subst heq
          have h0 : x ^^^ y ^^^ z ^^^ (x ^^^ y ^^^ z) = 0 := Nat.xor_self _
          simp only [h0, ↓reduceIte]; grind
        · have hne0 : x ^^^ y ^^^ z ^^^ w ≠ 0 := by
            intro hc
            apply heq
            have h1 := congrArg (fun t => (x ^^^ y ^^^ z) ^^^ t) hc
            simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h1
            exact h1
          simp [hne0, heq]
      rw [sumInt_congr hterm]
      exact sumInt_single (2 ^ m) (x ^^^ y ^^^ z) hxyz _
    have hpull : sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z =>
          sumInt (2 ^ m) (fun w =>
            F x * F y * F z * F w * sumInt (2 ^ m) (fun b => chi m (x ^^^ y ^^^ z ^^^ w) b)))) =
        (2 : Int) ^ m * sumInt (2 ^ m) (fun y => sumInt (2 ^ m) (fun z =>
          F x * F y * F z * F (x ^^^ y ^^^ z))) := by
      rw [← sumInt_mul_left]; apply sumInt_congr; intro y hy
      rw [← sumInt_mul_left]; apply sumInt_congr; intro z hz
      exact hinner y hy z hz
    rw [hpull]; congr 1
    -- Reindex `y = h1 ^^^ x`, `z = h2 ^^^ x`!
    rw [← sumInt_xor_reindex m x hx]
    apply sumInt_congr; intro h1 _
    rw [← sumInt_xor_reindex m x hx]
    apply sumInt_congr; intro h2 _
    have hx1 : h1 ^^^ x = x ^^^ h1 := Nat.xor_comm h1 x
    have hx2 : h2 ^^^ x = x ^^^ h2 := Nat.xor_comm h2 x
    have hx3 : x ^^^ (x ^^^ h1) ^^^ (x ^^^ h2) = x ^^^ h1 ^^^ h2 := by
      have h1' : x ^^^ (x ^^^ h1) = h1 := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [h1', Nat.xor_comm h1 (x ^^^ h2), Nat.xor_assoc, Nat.xor_comm h2 h1, ← Nat.xor_assoc]
    rw [hx1, hx2, hx3]
  rw [sumInt_congr hcollapse, sumInt_mul_left]
  rfl

/-- **EXACT GOWERS `U^3` IDENTITY**:
    `pauli4Sum m f = 2^m * gowers3Sum m f` (i.e. `2^{-M_2(f)} = ||(-1)^f||_{U^3}^8`). -/
theorem pauli4Sum_eq_two_pow_mul_gowers3 (m : Nat) (f : Nat → Nat) :
    pauli4Sum m f = (2 : Int) ^ m * gowers3Sum m f := by
  unfold pauli4Sum gowers3Sum
  have h1 : ∀ a, a < 2 ^ m →
      sumInt (2 ^ m) (fun b => (wht m (fun x => signBit (f x) * signBit (f (x ^^^ a))) b) ^ 4) =
      (2 : Int) ^ m * gowers2Int m (fun x => signBit (f x) * signBit (f (x ^^^ a))) := by
    intro a _; exact sum_wht_fourth_eq_gowers2 m _
  rw [sumInt_congr h1, sumInt_mul_left]; congr 1
  unfold gowers2Int
  -- Move `a` (which becomes `h3`) inside `(x, h1, h2)`
  rw [sumInt_swap]; apply sumInt_congr; intro x _
  rw [sumInt_swap]; apply sumInt_congr; intro h1 _
  rw [sumInt_swap]; apply sumInt_congr; intro h2 _
  apply sumInt_congr; intro h3 _
  have ha1 : (x ^^^ h1) ^^^ h3 = x ^^^ h1 ^^^ h3 := rfl
  have ha2 : (x ^^^ h2) ^^^ h3 = x ^^^ h2 ^^^ h3 := rfl
  have ha3 : (x ^^^ h1 ^^^ h2) ^^^ h3 = x ^^^ h1 ^^^ h2 ^^^ h3 := rfl
  rw [ha1, ha2, ha3]; grind

/-- **EXACT `N_odd` PARALLELEPIPED REFORMULATION**:
    `pauli4Sum m f = 2^m * (2^(4*m) - 2 * N_odd m f)`. -/
theorem pauli4Sum_eq_N_odd (m : Nat) (f : Nat → Nat) :
    pauli4Sum m f = (2 : Int) ^ m * ((2 : Int) ^ (4 * m) - 2 * (N_odd m f : Int)) := by
  rw [pauli4Sum_eq_two_pow_mul_gowers3]
  congr 1
  -- Show `gowers3Sum m f = 2^(4*m) - 2 * N_odd m f` via `signBit d = 1 - 2 * (d % 2)`!
  have hsgn : ∀ x h1 h2 h3,
      signBit (f x) * signBit (f (x ^^^ h1)) *
      signBit (f (x ^^^ h2)) * signBit (f (x ^^^ h1 ^^^ h2)) *
      signBit (f (x ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h3)) *
      signBit (f (x ^^^ h2 ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h2 ^^^ h3)) =
      1 - 2 * (deriv3 f x h1 h2 h3 : Int) := by
    intro x h1 h2 h3
    have hprod :
        signBit (f x) * signBit (f (x ^^^ h1)) *
        signBit (f (x ^^^ h2)) * signBit (f (x ^^^ h1 ^^^ h2)) *
        signBit (f (x ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h3)) *
        signBit (f (x ^^^ h2 ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h2 ^^^ h3)) =
        signBit (deriv3 f x h1 h2 h3) := by
      unfold deriv3
      rw [signBit_mod2]
      simp only [signBit_add]
    rw [hprod]
    have hd : deriv3 f x h1 h2 h3 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : deriv3 f x h1 h2 h3 = 0 ∨ deriv3 f x h1 h2 h3 = 1) with h0 | h1'
    · simp [signBit, h0]
    · simp [signBit, h1']
  unfold gowers3Sum N_odd
  simp only [sumNat_to_sumInt_g]
  have hsub : ∀ n (g : Nat → Int), sumInt n (fun i => 1 - 2 * g i) = (n : Int) - 2 * sumInt n g := by
    intro n g
    induction n with
    | zero => simp [sumInt]
    | succ k ih =>
      change sumInt k (fun i => 1 - 2 * g i) + (1 - 2 * g k) = ((k + 1 : Nat) : Int) - 2 * (sumInt k g + g k)
      rw [ih]; omega
  have hsub_gen : ∀ n (c : Int) (g : Nat → Int),
      sumInt n (fun i => c - 2 * g i) = (n : Int) * c - 2 * sumInt n g := by
    intro n c g
    induction n with
    | zero => simp [sumInt]
    | succ k ih =>
      change sumInt k (fun i => c - 2 * g i) + (c - 2 * g k) = ((k + 1 : Nat) : Int) * c - 2 * (sumInt k g + g k)
      rw [ih]; grind
  have hbody : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
      sumInt (2 ^ m) (fun h3 =>
        signBit (f x) * signBit (f (x ^^^ h1)) *
        signBit (f (x ^^^ h2)) * signBit (f (x ^^^ h1 ^^^ h2)) *
        signBit (f (x ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h3)) *
        signBit (f (x ^^^ h2 ^^^ h3)) * signBit (f (x ^^^ h1 ^^^ h2 ^^^ h3)))))) =
      sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 =>
        sumInt (2 ^ m) (fun h3 => 1 - 2 * (deriv3 f x h1 h2 h3 : Int))))) := by
    apply sumInt_congr; intro x _; apply sumInt_congr; intro h1 _
    apply sumInt_congr; intro h2 _; apply sumInt_congr; intro h3 _
    exact hsgn x h1 h2 h3
  rw [hbody]
  simp only [hsub, hsub_gen, natCast_two_pow_g]
  have h4m : (2 : Int) ^ (4 * m) = (2 : Int) ^ m * ((2 : Int) ^ m * ((2 : Int) ^ m * (2 : Int) ^ m)) := by
    have h : 4 * m = m + (m + (m + m)) := by omega
    rw [h, Int.pow_add, Int.pow_add, Int.pow_add]
  rw [h4m]

/-- **AFFINE-BIJECTION INVARIANCE OF `pauli4Sum` (NO TRANSPOSE REQUIRED!)**:
    For ANY invertible XOR-linear map `L : [0, 2^m) → [0, 2^m)` and ANY constant shift `c < 2^m`,
    `pauli4Sum m (fun x => f (L x ^^^ c)) = pauli4Sum m f`. -/
theorem pauli4Sum_affine_bij (m : Nat) (L Linv : Nat → Nat) (c : Nat) (hc : c < 2 ^ m)
    (hL_lt : ∀ x, x < 2 ^ m → L x < 2 ^ m)
    (hLinv_lt : ∀ y, y < 2 ^ m → Linv y < 2 ^ m)
    (hLinvL : ∀ x, x < 2 ^ m → Linv (L x) = x)
    (hLLinv : ∀ y, y < 2 ^ m → L (Linv y) = y)
    (hL_xor : ∀ x y, x < 2 ^ m → y < 2 ^ m → L (x ^^^ y) = L x ^^^ L y)
    (f : Nat → Nat) :
    pauli4Sum m (fun x => f (L x ^^^ c)) = pauli4Sum m f := by
  rw [pauli4Sum_eq_two_pow_mul_gowers3, pauli4Sum_eq_two_pow_mul_gowers3]
  congr 1
  unfold gowers3Sum
  have hstep : ∀ x, x < 2 ^ m → ∀ h1, h1 < 2 ^ m → ∀ h2, h2 < 2 ^ m → ∀ h3, h3 < 2 ^ m →
      L (x ^^^ h1) ^^^ c = (L x ^^^ c) ^^^ L h1 ∧
      L (x ^^^ h2) ^^^ c = (L x ^^^ c) ^^^ L h2 ∧
      L (x ^^^ h1 ^^^ h2) ^^^ c = (L x ^^^ c) ^^^ L h1 ^^^ L h2 ∧
      L (x ^^^ h3) ^^^ c = (L x ^^^ c) ^^^ L h3 ∧
      L (x ^^^ h1 ^^^ h3) ^^^ c = (L x ^^^ c) ^^^ L h1 ^^^ L h3 ∧
      L (x ^^^ h2 ^^^ h3) ^^^ c = (L x ^^^ c) ^^^ L h2 ^^^ L h3 ∧
      L (x ^^^ h1 ^^^ h2 ^^^ h3) ^^^ c = (L x ^^^ c) ^^^ L h1 ^^^ L h2 ^^^ L h3 := by
    intro x hx h1 hh1 h2 hh2 h3 hh3
    have h12 : x ^^^ h1 < 2 ^ m := Nat.xor_lt_two_pow hx hh1
    have h23 : x ^^^ h2 < 2 ^ m := Nat.xor_lt_two_pow hx hh2
    have h123 : x ^^^ h1 ^^^ h2 < 2 ^ m := Nat.xor_lt_two_pow h12 hh2
    simp only [hL_xor _ _ hx hh1, hL_xor _ _ hx hh2, hL_xor _ _ h12 hh2,
               hL_xor _ _ hx hh3, hL_xor _ _ h12 hh3, hL_xor _ _ h23 hh3, hL_xor _ _ h123 hh3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.xor_assoc, Nat.xor_comm (L h1) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc, Nat.xor_comm (L h2) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc (L x) (L h1), Nat.xor_assoc (L x), Nat.xor_comm (L h1 ^^^ L h2) c,
          ← Nat.xor_assoc (L x) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc, Nat.xor_comm (L h3) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc (L x) (L h1), Nat.xor_assoc (L x), Nat.xor_comm (L h1 ^^^ L h3) c,
          ← Nat.xor_assoc (L x) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc (L x) (L h2), Nat.xor_assoc (L x), Nat.xor_comm (L h2 ^^^ L h3) c,
          ← Nat.xor_assoc (L x) c, ← Nat.xor_assoc]
    · rw [Nat.xor_assoc (L x ^^^ L h1) (L h2), Nat.xor_assoc (L x) (L h1), Nat.xor_assoc (L x),
          Nat.xor_comm (L h1 ^^^ (L h2 ^^^ L h3)) c, ← Nat.xor_assoc (L x) c,
          ← Nat.xor_assoc (L x ^^^ c), ← Nat.xor_assoc]
  have hbody : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f (L x ^^^ c)) * signBit (f (L (x ^^^ h1) ^^^ c)) *
        signBit (f (L (x ^^^ h2) ^^^ c)) * signBit (f (L (x ^^^ h1 ^^^ h2) ^^^ c)) *
        signBit (f (L (x ^^^ h3) ^^^ c)) * signBit (f (L (x ^^^ h1 ^^^ h3) ^^^ c)) *
        signBit (f (L (x ^^^ h2 ^^^ h3) ^^^ c)) * signBit (f (L (x ^^^ h1 ^^^ h2 ^^^ h3) ^^^ c)))))) =
      sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f (L x ^^^ c)) * signBit (f ((L x ^^^ c) ^^^ L h1)) *
        signBit (f ((L x ^^^ c) ^^^ L h2)) * signBit (f ((L x ^^^ c) ^^^ L h1 ^^^ L h2)) *
        signBit (f ((L x ^^^ c) ^^^ L h3)) * signBit (f ((L x ^^^ c) ^^^ L h1 ^^^ L h3)) *
        signBit (f ((L x ^^^ c) ^^^ L h2 ^^^ L h3)) * signBit (f ((L x ^^^ c) ^^^ L h1 ^^^ L h2 ^^^ L h3)))))) := by
    apply sumInt_congr; intro x hx; apply sumInt_congr; intro h1 hh1
    apply sumInt_congr; intro h2 hh2; apply sumInt_congr; intro h3 hh3
    rcases hstep x hx h1 hh1 h2 hh2 h3 hh3 with ⟨e1, e2, e3, e4, e5, e6, e7⟩
    rw [e1, e2, e3, e4, e5, e6, e7]
  rw [hbody]
  -- Reindex `h3`, `h2`, `h1` by `L`, and `x` by `x ↦ L x ^^^ c`!
  have hL_c_lt : ∀ x, x < 2 ^ m → L x ^^^ c < 2 ^ m := fun x hx => Nat.xor_lt_two_pow (hL_lt x hx) hc
  have hLinv_c_lt : ∀ y, y < 2 ^ m → Linv (y ^^^ c) < 2 ^ m :=
    fun y hy => hLinv_lt _ (Nat.xor_lt_two_pow hy hc)
  have hLinv_c_L : ∀ x, x < 2 ^ m → Linv ((L x ^^^ c) ^^^ c) = x := by
    intro x hx; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hLinvL x hx]
  have hL_c_Linv : ∀ y, y < 2 ^ m → L (Linv (y ^^^ c)) ^^^ c = y := by
    intro y hy; rw [hLLinv _ (Nat.xor_lt_two_pow hy hc), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hinner : ∀ y, y < 2 ^ m →
      sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f y) * signBit (f (y ^^^ L h1)) *
        signBit (f (y ^^^ L h2)) * signBit (f (y ^^^ L h1 ^^^ L h2)) *
        signBit (f (y ^^^ L h3)) * signBit (f (y ^^^ L h1 ^^^ L h3)) *
        signBit (f (y ^^^ L h2 ^^^ L h3)) * signBit (f (y ^^^ L h1 ^^^ L h2 ^^^ L h3))))) =
      sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f y) * signBit (f (y ^^^ h1)) *
        signBit (f (y ^^^ h2)) * signBit (f (y ^^^ h1 ^^^ h2)) *
        signBit (f (y ^^^ h3)) * signBit (f (y ^^^ h1 ^^^ h3)) *
        signBit (f (y ^^^ h2 ^^^ h3)) * signBit (f (y ^^^ h1 ^^^ h2 ^^^ h3))))) := by
    intro y _
    have hb1 := sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
      (fun u1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f y) * signBit (f (y ^^^ u1)) *
        signBit (f (y ^^^ L h2)) * signBit (f (y ^^^ u1 ^^^ L h2)) *
        signBit (f (y ^^^ L h3)) * signBit (f (y ^^^ u1 ^^^ L h3)) *
        signBit (f (y ^^^ L h2 ^^^ L h3)) * signBit (f (y ^^^ u1 ^^^ L h2 ^^^ L h3)))))
    rw [hb1]
    apply sumInt_congr; intro h1 _
    have hb2 := sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
      (fun u2 => sumInt (2 ^ m) (fun h3 =>
        signBit (f y) * signBit (f (y ^^^ h1)) *
        signBit (f (y ^^^ u2)) * signBit (f (y ^^^ h1 ^^^ u2)) *
        signBit (f (y ^^^ L h3)) * signBit (f (y ^^^ h1 ^^^ L h3)) *
        signBit (f (y ^^^ u2 ^^^ L h3)) * signBit (f (y ^^^ h1 ^^^ u2 ^^^ L h3))))
    rw [hb2]
    apply sumInt_congr; intro h2 _
    exact sumInt_bij (2 ^ m) L Linv hL_lt hLinv_lt hLinvL hLLinv
      (fun u3 =>
        signBit (f y) * signBit (f (y ^^^ h1)) *
        signBit (f (y ^^^ h2)) * signBit (f (y ^^^ h1 ^^^ h2)) *
        signBit (f (y ^^^ u3)) * signBit (f (y ^^^ h1 ^^^ u3)) *
        signBit (f (y ^^^ h2 ^^^ u3)) * signBit (f (y ^^^ h1 ^^^ h2 ^^^ u3)))
  have houter := sumInt_bij (2 ^ m) (fun x => L x ^^^ c) (fun y => Linv (y ^^^ c))
    hL_c_lt hLinv_c_lt hLinv_c_L hL_c_Linv
    (fun y => sumInt (2 ^ m) (fun h1 => sumInt (2 ^ m) (fun h2 => sumInt (2 ^ m) (fun h3 =>
      signBit (f y) * signBit (f (y ^^^ L h1)) *
      signBit (f (y ^^^ L h2)) * signBit (f (y ^^^ L h1 ^^^ L h2)) *
      signBit (f (y ^^^ L h3)) * signBit (f (y ^^^ L h1 ^^^ L h3)) *
      signBit (f (y ^^^ L h2 ^^^ L h3)) * signBit (f (y ^^^ L h1 ^^^ L h2 ^^^ L h3))))))
  rw [houter]
  exact sumInt_congr hinner

end MultiplicationMagic
