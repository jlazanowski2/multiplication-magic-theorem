/-
  MultiplicationMagic/Fourier2D.lean
  GLOBAL 2D WALSH-HADAMARD INFRASTRUCTURE, UNIVERSAL ARITHMETIC-FOURIER LEMMAS,
  THEOREM A (EXACT PAULI-4 REDUCTION `pauli4Sum = 512 * T4_total`), AND
  THEOREM C (EXACT D_4 ORBIT COLLAPSE) — ALL IN PURE LEAN 4 (ZERO MATHLIB, ZERO `sorry`)!

  Every theorem holds universally for ALL `k ≥ 4` (or ALL `r ≥ 1, 4 → ∞`).
-/
import MultiplicationMagic.Basic
import MultiplicationMagic.LemmaStar
import MultiplicationMagic.Column4Ignition

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: BITWISE PACKING, 1D AUTOCORRELATION, & WIENER-KHINCHIN
-- ============================================================================

/-- 1D autocorrelation of `f : Nat → Int` on `{0, ..., 2^r - 1}`:
    `auto1D r f c = ∑_{x < 2^r} f(x) * f(x ^^^ c)`. -/
def auto1D (r : Nat) (f : Nat → Int) (c : Nat) : Int :=
  sumInt (2 ^ r) (fun x => f x * f (x ^^^ c))

/-- Reindexing `sumInt n` by a general bijection `σ` with explicit inverse `τ`. -/
theorem sumInt_bij' {n : Nat} {f g : Nat → Int} (σ τ : Nat → Nat)
    (hσ_lt : ∀ i, i < n → σ i < n)
    (hτ_lt : ∀ j, j < n → τ j < n)
    (hστ : ∀ j, j < n → σ (τ j) = j)
    (hτσ : ∀ i, i < n → τ (σ i) = i)
    (hfg : ∀ i, i < n → f (σ i) = g i) :
    sumInt n f = sumInt n g := by
  have h1 : sumInt n f = sumInt n (fun i => sumInt n (fun j => if j = σ i then f j else 0)) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro j hj
    have hinner : sumInt n (fun i => if j = σ i then f j else 0) =
        sumInt n (fun i => if i = τ j then f j else 0) := by
      apply sumInt_congr; intro i hi
      by_cases hij : i = τ j
      · subst hij; simp [hστ j hj]
      · have hne : j ≠ σ i := by
          intro heq; apply hij
          have := congrArg τ heq; rw [hτσ i hi] at this; exact this.symm
        simp [hij, hne]
    rw [hinner, sumInt_single n (τ j) (hτ_lt j hj)]
  rw [h1]
  apply sumInt_congr; intro i hi
  have hsingle : sumInt n (fun j => if j = σ i then f j else 0) =
      sumInt n (fun j => if j = σ i then f (σ i) else 0) := by
    apply sumInt_congr; intro j _; by_cases hj : j = σ i <;> simp [hj]
  rw [hsingle, sumInt_single n (σ i) (hσ_lt i hi), hfg i hi]

/-- Splitting a sum of size `a * b` into nested sums `∑_{y < b} ∑_{x < a} f(x + a * y)`. -/
theorem sumInt_mul_split (a b : Nat) (f : Nat → Int) :
    sumInt (a * b) f = sumInt b (fun y => sumInt a (fun x => f (x + a * y))) := by
  induction b with
  | zero => simp [sumInt]
  | succ m ih =>
    have hmul : a * (m + 1) = a * m + a := Nat.mul_succ a m
    rw [hmul, sumInt_split_add, ih, sumInt_succ]
    congr 1
    apply sumInt_congr; intro x _
    congr 1; omega

/-- Helper: `(a + 2^r * b) % 2^r = a` and `(a + 2^r * b) / 2^r = b` for `a < 2^r`. -/
theorem add_mul_pow_mod {r a b : Nat} (ha : a < 2 ^ r) :
    (a + 2 ^ r * b) % 2 ^ r = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem add_mul_pow_div {r a b : Nat} (ha : a < 2 ^ r) :
    (a + 2 ^ r * b) / 2 ^ r = b := by
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Helper: XOR commutes with block packing `a + 2^r * b` when `a1, a2 < 2^r`. -/
theorem xor_add_mul_pow {r a1 b1 a2 b2 : Nat} (ha1 : a1 < 2 ^ r) (ha2 : a2 < 2 ^ r) :
    (a1 + 2 ^ r * b1) ^^^ (a2 + 2 ^ r * b2) = (a1 ^^^ a2) + 2 ^ r * (b1 ^^^ b2) := by
  apply Nat.eq_of_testBit_eq; intro i
  have htb : ∀ a b, a < 2 ^ r → (a + 2 ^ r * b).testBit i =
      if i < r then a.testBit i else b.testBit (i - r) := by
    intro a b ha
    by_cases hir : i < r
    · simp only [hir, ↓reduceIte]
      have h1 : (a + 2 ^ r * b) % 2 ^ r = a := add_mul_pow_mod ha
      have h2 := Nat.testBit_mod_two_pow (a + 2 ^ r * b) r i
      rw [h1] at h2
      simp only [hir, decide_true, Bool.true_and] at h2
      exact h2.symm
    · simp only [hir, ↓reduceIte]
      have hge : r ≤ i := by omega
      have h1 : (a + 2 ^ r * b) / 2 ^ r = b := add_mul_pow_div ha
      have h2 := Nat.testBit_div_two_pow (x := a + 2 ^ r * b) (n := r) (i := i - r)
      rw [h1] at h2
      have hadd : i - r + r = i := by omega
      rw [hadd] at h2
      exact h2.symm
  rw [Nat.testBit_xor, htb a1 b1 ha1, htb a2 b2 ha2, htb (a1 ^^^ a2) (b1 ^^^ b2) (xor_lt_two_pow ha1 ha2)]
  split
  · rw [Nat.testBit_xor]
  · rw [Nat.testBit_xor]

/-- Helper: `dot2 (r + s)` splits across `a + 2^r * b` when `a1, a2 < 2^r`. -/
theorem dot2_add_split (r s a1 b1 a2 b2 : Nat) (ha1 : a1 < 2 ^ r) (ha2 : a2 < 2 ^ r) :
    dot2 (r + s) (a1 + 2 ^ r * b1) (a2 + 2 ^ r * b2) =
    (dot2 r a1 a2 + dot2 s b1 b2) % 2 := by
  induction r generalizing a1 a2 with
  | zero =>
    have h1 : a1 = 0 := by omega
    have h2 : a2 = 0 := by omega
    subst h1; subst h2
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, dot2]
    cases s with
    | zero => rfl
    | succ s' =>
      simp only [dot2]
      omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hadd : (m + 1) + s = (m + s) + 1 := by omega
    rw [hadd, dot2, dot2]
    have ha1d : a1 / 2 < 2 ^ m := by rw [hpow] at ha1; omega
    have ha2d : a2 / 2 < 2 ^ m := by rw [hpow] at ha2; omega
    have hd1 : (a1 + 2 ^ (m + 1) * b1) / 2 = a1 / 2 + 2 ^ m * b1 := by rw [hpow, Nat.mul_assoc]; omega
    have hd2 : (a2 + 2 ^ (m + 1) * b2) / 2 = a2 / 2 + 2 ^ m * b2 := by rw [hpow, Nat.mul_assoc]; omega
    have hm1 : (a1 + 2 ^ (m + 1) * b1) % 2 = a1 % 2 := by rw [hpow, Nat.mul_assoc]; omega
    have hm2 : (a2 + 2 ^ (m + 1) * b2) % 2 = a2 % 2 := by rw [hpow, Nat.mul_assoc]; omega
    rw [hd1, hd2, hm1, hm2, ih (a1 / 2) (a2 / 2) ha1d ha2d]
    omega

theorem chi_add_split (r s a1 b1 a2 b2 : Nat) (ha1 : a1 < 2 ^ r) (ha2 : a2 < 2 ^ r) :
    chi (r + s) (a1 + 2 ^ r * b1) (a2 + 2 ^ r * b2) = chi r a1 a2 * chi s b1 b2 := by
  simp only [chi, dot2_add_split r s a1 b1 a2 b2 ha1 ha2, signBit_mod2, signBit_add]

/-- Helper: `dot2` only depends on the bottom `r` bits (`% 2^r`). -/
theorem dot2_mod_right (r a b : Nat) : dot2 r a (b % 2 ^ r) = dot2 r a b := by
  induction r generalizing a b with
  | zero => rfl
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [dot2]
    have hdiv : b % 2 ^ (m + 1) / 2 = (b / 2) % 2 ^ m := by
      rw [hpow, Nat.mul_comm, Nat.mod_mul_left_div_self]
    have hmod : (b % 2 ^ (m + 1)) % 2 = b % 2 := by
      rw [hpow]
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have h2 : 2 ∣ 2 * 2 ^ m := Nat.dvd_mul_right 2 (2 ^ m)
      exact Nat.mod_mod_of_dvd b h2
    rw [hdiv, hmod, ih (a / 2) (b / 2)]

theorem dot2_mod_left (r a b : Nat) : dot2 r (a % 2 ^ r) b = dot2 r a b := by
  rw [dot2_comm, dot2_mod_right, dot2_comm]

theorem chi_mod_right (r a b : Nat) : chi r a (b % 2 ^ r) = chi r a b := by
  simp only [chi, dot2_mod_right]

theorem chi_mod_left (r a b : Nat) : chi r (a % 2 ^ r) b = chi r a b := by
  simp only [chi, dot2_mod_left]

/-- **1D WIENER-KHINCHIN IDENTITY (`ALL r ≥ 0`, `ALL f : Nat → Int`)**:
    `∑_{b < 2^r} (wht r f b)^4 = 2^r * ∑_{c < 2^r} (auto1D r f c)^2`. -/
theorem sum_wht_fourth_eq_auto_sq (r : Nat) (f : Nat → Int) :
    sumInt (2 ^ r) (fun b => wht r f b ^ 4) =
    (2 ^ r : Int) * sumInt (2 ^ r) (fun c => auto1D r f c ^ 2) := by
  rw [sum_wht_fourth]
  congr 1
  -- Reindex x2 -> x1 ^^^ c in the inner sum!
  have h1 : sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x2 => sumInt (2 ^ r) (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) =
      sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun c => sumInt (2 ^ r) (fun x3 =>
      f x1 * f (x1 ^^^ c) * f x3 * f (x3 ^^^ c)))) := by
    apply sumInt_congr; intro x1 hx1
    rw [← sumInt_xor_reindex r x1 hx1 (fun x2 => sumInt (2 ^ r) (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))]
    apply sumInt_congr; intro c _
    apply sumInt_congr; intro x3 _
    have hxor : x1 ^^^ (c ^^^ x1) ^^^ x3 = x3 ^^^ c := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases x1.testBit i <;> cases c.testBit i <;> cases x3.testBit i <;> rfl
    rw [hxor, Nat.xor_comm c x1]
  rw [h1, sumInt_swap]
  apply sumInt_congr; intro c _
  unfold auto1D
  have hsq : sumInt (2 ^ r) (fun x => f x * f (x ^^^ c)) ^ 2 =
      sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x3 => f x1 * f (x1 ^^^ c) * f x3 * f (x3 ^^^ c))) := by
    rw [Int.pow_succ, Int.pow_one]
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro x1 _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro x3 _
    ac_rfl
  exact hsq.symm

/-- **1D AUTOCORRELATION SUM IDENTITY**:
    `∑_{c < 2^r} auto1D r f c = (wht r f 0)^2`. -/
theorem sum_auto1D_eq_wht0_sq (r : Nat) (f : Nat → Int) :
    sumInt (2 ^ r) (fun c => auto1D r f c) = (wht r f 0) ^ 2 := by
  unfold auto1D wht
  rw [sumInt_swap]
  have hinner : ∀ x, x < 2 ^ r →
      sumInt (2 ^ r) (fun c => f x * f (x ^^^ c)) = f x * sumInt (2 ^ r) f := by
    intro x hx
    rw [sumInt_mul_left]
    congr 1
    have hre := sumInt_xor_reindex r x hx f
    rw [← hre]
    apply sumInt_congr; intro c _
    rw [Nat.xor_comm]
  rw [sumInt_congr hinner, sumInt_mul_right]
  have hw0 : sumInt (2 ^ r) (fun x => f x * chi r 0 x) = sumInt (2 ^ r) f := by
    apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
  rw [hw0, Int.pow_succ, Int.pow_one]

/-- Helper: `auto1D r f 0 = ∑_x f(x)^2`. -/
theorem auto1D_zero (r : Nat) (f : Nat → Int) :
    auto1D r f 0 = sumInt (2 ^ r) (fun x => f x * f x) := by
  unfold auto1D
  apply sumInt_congr; intro x _
  simp

/-- Helper: For any `c ≠ 0` (`c < 2^r`), `auto1D r f c` is EVEN (pairs `x` with `x ^^^ c`!). -/
theorem two_dvd_auto1D_nonzero (r c : Nat) (hc : c < 2 ^ r) (hc0 : c ≠ 0) (f : Nat → Int) :
    (2 : Int) ∣ auto1D r f c := by
  -- 2 * ∑_{x < 2^r, x < x ^^^ c} f(x) f(x ^^^ c) = auto1D r f c!
  refine ⟨sumInt (2 ^ r) (fun x => if x < x ^^^ c then f x * f (x ^^^ c) else 0), ?_⟩
  unfold auto1D
  have hre : sumInt (2 ^ r) (fun x => if x < x ^^^ c then f x * f (x ^^^ c) else 0) =
      sumInt (2 ^ r) (fun x => if x ^^^ c < x then f x * f (x ^^^ c) else 0) := by
    rw [← sumInt_xor_reindex r c hc (fun x => if x < x ^^^ c then f x * f (x ^^^ c) else 0)]
    apply sumInt_congr; intro x _
    rw [xor_cancel_right]
    by_cases hlt : x ^^^ c < x
    · simp [hlt, Int.mul_comm]
    · simp [hlt]
  have h2 : 2 * sumInt (2 ^ r) (fun x => if x < x ^^^ c then f x * f (x ^^^ c) else 0) =
      sumInt (2 ^ r) (fun x => (if x < x ^^^ c then f x * f (x ^^^ c) else 0) +
                               (if x ^^^ c < x then f x * f (x ^^^ c) else 0)) := by
    rw [sumInt_add, ← hre]; omega
  rw [h2]
  apply sumInt_congr; intro x _
  have hne : x ≠ x ^^^ c := by
    intro h
    have := (xor_eq_zero_iff x (x ^^^ c)).mpr h
    have hxc : x ^^^ (x ^^^ c) = c := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases x.testBit i <;> cases c.testBit i <;> rfl
    rw [hxc] at this; exact hc0 this
  by_cases hlt : x < x ^^^ c
  · have hgt : ¬ (x ^^^ c < x) := by omega
    simp [hlt, hgt]
  · have hgt : x ^^^ c < x := by omega
    simp [hlt, hgt]

/-- Helper: `2 ∣ (a * a - a)` for all `a : Int`. -/
theorem two_dvd_sq_sub (a : Int) : (2 : Int) ∣ (a * a - a) := by
  have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hm with hm | hm
  · refine ⟨(a / 2) * (a - 1), ?_⟩
    have ha : 2 * (a / 2) = a := by omega
    have : 2 * ((a / 2) * (a - 1)) = (2 * (a / 2)) * (a - 1) := by ac_rfl
    rw [this, ha]; grind
  · refine ⟨a * ((a - 1) / 2), ?_⟩
    have ha : 2 * ((a - 1) / 2) = a - 1 := by omega
    have : 2 * (a * ((a - 1) / 2)) = a * (2 * ((a - 1) / 2)) := by ac_rfl
    rw [this, ha]; grind

/-- Helper: `auto1D r f 0 ≡ wht r f 0 (mod 2)` (`∑ f^2 ≡ ∑ f mod 2`). -/
theorem two_dvd_auto0_sub_wht0 (r : Nat) (f : Nat → Int) :
    (2 : Int) ∣ (auto1D r f 0 - wht r f 0) := by
  rw [auto1D_zero]
  have hw0 : wht r f 0 = sumInt (2 ^ r) f := by
    unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
  rw [hw0, ← sumInt_sub]
  exact sumInt_dvd (fun x _ => two_dvd_sq_sub (f x))

/-- Helper: `wht r f b ≡ wht r f 0 (mod 2)` for every `b`. -/
theorem two_dvd_wht_sub_wht0 (r : Nat) (f : Nat → Int) (b : Nat) :
    (2 : Int) ∣ (wht r f b - wht r f 0) := by
  unfold wht
  rw [← sumInt_sub]
  apply sumInt_dvd; intro x _
  rw [chi_zero_left, Int.mul_one]
  have hchi : chi r b x = 1 ∨ chi r b x = -1 := by
    unfold chi signBit; split <;> simp
  rcases hchi with hc | hc
  · rw [hc]; exact ⟨0, by omega⟩
  · rw [hc]; exact ⟨-f x, by omega⟩

-- ============================================================================
-- SECTION 2: 5 UNIVERSAL ARITHMETIC-FOURIER DIVISIBILITY LEMMAS (ON F_2^r)
-- ============================================================================

/-- **UNIVERSAL LEMMA 2.1 (`lemma_odd_sum_sq_div_8N`, ALL `r ≥ 1`, ALL `h : Nat → Int`)**:
    If `∑_{x < 2^r} h(x)` is ODD, then `8 * 2^r ∣ ∑_{b < 2^r} (wht r h b ^ 2 - 1)^2`! -/
theorem lemma_odd_sum_sq_div_8N (r : Nat) (h : Nat → Int)
    (hodd : wht r h 0 % 2 = 1) :
    (8 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => (wht r h b ^ 2 - 1) ^ 2) := by
  have hexp : sumInt (2 ^ r) (fun b => (wht r h b ^ 2 - 1) ^ 2) =
      (2 ^ r : Int) * (sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) - 2 * auto1D r h 0 + 1) := by
    have hpt : ∀ b, (wht r h b ^ 2 - 1) ^ 2 = wht r h b ^ 4 - 2 * (wht r h b * wht r h b) + 1 := by
      intro b; grind
    rw [sumInt_congr (fun b _ => hpt b), sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_const]
    rw [sum_wht_fourth_eq_auto_sq, sum_wht_sq, ← auto1D_zero]
    have hN : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
    rw [hN]; grind
  rw [hexp]
  -- Suffices to show 8 ∣ (∑_{c} auto(h)[c]^2 - 2*auto(h)[0] + 1)!
  have h8 : (8 : Int) ∣ (sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) - 2 * auto1D r h 0 + 1) := by
    -- Split c = 0 from c ≠ 0!
    have hsum_split : sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) =
        auto1D r h 0 ^ 2 + sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h c ^ 2) := by
      have h0 : auto1D r h 0 ^ 2 = sumInt (2 ^ r) (fun c => if c = 0 then auto1D r h c ^ 2 else 0) := by
        rw [← sumInt_single (2 ^ r) 0 (Nat.two_pow_pos r) (auto1D r h 0 ^ 2)]
        apply sumInt_congr; intro c _; by_cases hc : c = 0 <;> simp [hc]
      rw [h0, ← sumInt_add]
      apply sumInt_congr; intro c _
      by_cases hc : c = 0 <;> simp [hc]
    have hsum_lin : sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h c) =
        wht r h 0 ^ 2 - auto1D r h 0 := by
      have h0 : auto1D r h 0 = sumInt (2 ^ r) (fun c => if c = 0 then auto1D r h c else 0) := by
        rw [← sumInt_single (2 ^ r) 0 (Nat.two_pow_pos r) (auto1D r h 0)]
        apply sumInt_congr; intro c _; by_cases hc : c = 0 <;> simp [hc]
      have htot := sum_auto1D_eq_wht0_sq r h
      have hadd : sumInt (2 ^ r) (fun c => if c = 0 then auto1D r h c else 0) +
          sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h c) =
          sumInt (2 ^ r) (fun c => auto1D r h c) := by
        rw [← sumInt_add]; apply sumInt_congr; intro c _; by_cases hc : c = 0 <;> simp [hc]
      rw [← h0, htot] at hadd; omega
    -- For every c ≠ 0, auto(h)[c] = 2*a -> (2a)^2 - 2*(2a) = 4*(a^2 - a) ≡ 0 (mod 8)!
    have h8_nz : (8 : Int) ∣ sumInt (2 ^ r) (fun c =>
        (if c = 0 then 0 else auto1D r h c ^ 2) - 2 * (if c = 0 then 0 else auto1D r h c)) := by
      apply sumInt_dvd; intro c hc
      by_cases hc0 : c = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        rcases two_dvd_auto1D_nonzero r c hc hc0 h with ⟨a, ha⟩
        rcases two_dvd_sq_sub a with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [ha]; grind
    rw [sumInt_sub, sumInt_mul_left, hsum_lin] at h8_nz
    -- Now (A^2 - 2A + 1) + 2*(W^2 - A) = (A^2 - 1) + 2*(W^2 - 1) + 4*(1 - A) ≡ 0 (mod 8) since A, W odd!
    have hA_odd : auto1D r h 0 % 2 = 1 := by
      rcases two_dvd_auto0_sub_wht0 r h with ⟨u, hu⟩; omega
    have h8_AW : (8 : Int) ∣ (auto1D r h 0 ^ 2 - 2 * auto1D r h 0 + 1 + 2 * (wht r h 0 ^ 2 - auto1D r h 0)) := by
      let A := auto1D r h 0; let W := wht r h 0
      have hAsq : (8 : Int) ∣ (A ^ 2 - 1) := by
        let t := (A - 1) / 2
        have ht : A = 2 * t + 1 := by omega
        rcases two_dvd_sq_sub (-t) with ⟨u, hu⟩
        refine ⟨u, ?_⟩; rw [ht]; grind
      have hWsq : (8 : Int) ∣ (W ^ 2 - 1) := by
        let t := (W - 1) / 2
        have ht : W = 2 * t + 1 := by omega
        rcases two_dvd_sq_sub (-t) with ⟨u, hu⟩
        refine ⟨u, ?_⟩; rw [ht]; grind
      have h4A : (8 : Int) ∣ (4 * (1 - A)) := ⟨(1 - A) / 2, by omega⟩
      rcases hAsq with ⟨u1, hu1⟩; rcases hWsq with ⟨u2, hu2⟩; rcases h4A with ⟨u3, hu3⟩
      refine ⟨u1 + 2 * u2 + u3, ?_⟩
      show auto1D r h 0 ^ 2 - 2 * auto1D r h 0 + 1 + 2 * (wht r h 0 ^ 2 - auto1D r h 0) = _
      change A ^ 2 - 1 = 8 * u1 at hu1
      change W ^ 2 - 1 = 8 * u2 at hu2
      change 4 * (1 - A) = 8 * u3 at hu3
      grind
    rcases h8_nz with ⟨u1, hu1⟩
    rcases h8_AW with ⟨u2, hu2⟩
    refine ⟨u1 + u2, ?_⟩
    rw [hsum_split]; omega
  rcases h8 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hu]; ac_rfl

/-- **UNIVERSAL LEMMA 2.2 (`lemma_double_wht4_div_16N`, ALL `r ≥ 0`, ALL `h : Nat → Int`)**:
    If `∑_{x < 2^r} h(x)` is EVEN, then `8 * 2^r ∣ ∑_{b < 2^r} (wht r h b)^4`
    (equivalently `16 * 2^r ∣ 2 * ∑_{b < 2^r} (wht r h b)^4`)! -/
theorem lemma_double_wht4_div_16N (r : Nat) (h : Nat → Int)
    (heven : (2 : Int) ∣ wht r h 0) :
    (8 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => wht r h b ^ 4) := by
  rw [sum_wht_fourth_eq_auto_sq]
  have h8 : (8 : Int) ∣ sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) := by
    have h2_all : ∀ c, c < 2 ^ r → (2 : Int) ∣ auto1D r h c := by
      intro c hc
      by_cases hc0 : c = 0
      · subst hc0
        rcases two_dvd_auto0_sub_wht0 r h with ⟨u, hu⟩
        rcases heven with ⟨v, hv⟩
        exact ⟨u + v, by omega⟩
      · exact two_dvd_auto1D_nonzero r c hc hc0 h
    have h8_diff : (8 : Int) ∣ sumInt (2 ^ r) (fun c => auto1D r h c ^ 2 - 2 * auto1D r h c) := by
      apply sumInt_dvd; intro c hc
      rcases h2_all c hc with ⟨a, ha⟩
      rcases two_dvd_sq_sub a with ⟨u, hu⟩
      exact ⟨u, by rw [ha]; grind⟩
    rw [sumInt_sub, sumInt_mul_left, sum_auto1D_eq_wht0_sq] at h8_diff
    rcases heven with ⟨v, hv⟩
    rcases h8_diff with ⟨u, hu⟩
    refine ⟨u + v * v, ?_⟩
    rw [hv] at hu; grind
  rcases h8 with ⟨u, hu⟩
  exact ⟨u, by rw [hu]; ac_rfl⟩

/-- Helper: If `h2 x = h1 x + 2 * d x` everywhere, then `auto1D r h2 c - auto1D r h1 c` is
    divisible by `4` for EVERY `c < 2^r`! -/
private theorem four_dvd_auto_sub_of_mod2 (r c : Nat) (hc : c < 2 ^ r) (h1 d : Nat → Int) :
    (4 : Int) ∣ (auto1D r (fun x => h1 x + 2 * d x) c - auto1D r h1 c) := by
  unfold auto1D
  rw [← sumInt_sub]
  have hpt : ∀ x, (h1 x + 2 * d x) * (h1 (x ^^^ c) + 2 * d (x ^^^ c)) - h1 x * h1 (x ^^^ c) =
      2 * (h1 x * d (x ^^^ c) + d x * h1 (x ^^^ c)) + 4 * (d x * d (x ^^^ c)) := by
    intro x; grind
  rw [sumInt_congr (fun x _ => hpt x), sumInt_add, sumInt_mul_left, sumInt_mul_left]
  apply Int.dvd_add _ (Int.dvd_mul_right 4 _)
  -- Show 2 ∣ ∑_x (h1(x)*d(x^c) + d(x)*h1(x^c))!
  have hcross : sumInt (2 ^ r) (fun x => h1 x * d (x ^^^ c) + d x * h1 (x ^^^ c)) =
      2 * sumInt (2 ^ r) (fun x => h1 x * d (x ^^^ c)) := by
    rw [sumInt_add]
    have hre : sumInt (2 ^ r) (fun x => d x * h1 (x ^^^ c)) =
        sumInt (2 ^ r) (fun x => h1 x * d (x ^^^ c)) := by
      rw [← sumInt_xor_reindex r c hc (fun x => d x * h1 (x ^^^ c))]
      apply sumInt_congr; intro x _
      rw [xor_cancel_right, Int.mul_comm]
    rw [hre]; omega
  rw [hcross]
  exact ⟨sumInt (2 ^ r) (fun x => h1 x * d (x ^^^ c)), by omega⟩

/-- **UNIVERSAL LEMMA 2.3a (`lemma_wht4_congr_mod2_even`, ALL `r ≥ 0`)**:
    If `h1(x) ≡ h2(x) (mod 2)` everywhere and `∑ h1` is EVEN, then
    `16 * 2^r ∣ (∑_b wht(h2)[b]^4 - ∑_b wht(h1)[b]^4)`! -/
theorem lemma_wht4_congr_mod2_even (r : Nat) (h1 h2 : Nat → Int)
    (heven : (2 : Int) ∣ wht r h1 0)
    (hmod : ∀ x, x < 2 ^ r → (2 : Int) ∣ (h2 x - h1 x)) :
    (16 * (2 ^ r : Int)) ∣
      (sumInt (2 ^ r) (fun b => wht r h2 b ^ 4) - sumInt (2 ^ r) (fun b => wht r h1 b ^ 4)) := by
  let d : Nat → Int := fun x => (h2 x - h1 x) / 2
  have hh2 : ∀ x, x < 2 ^ r → h2 x = h1 x + 2 * d x := by
    intro x hx; rcases hmod x hx with ⟨t, ht⟩; dsimp only [d]; omega
  have hcongr_auto : ∀ c, c < 2 ^ r → auto1D r h2 c = auto1D r (fun x => h1 x + 2 * d x) c := by
    intro c hc; unfold auto1D; apply sumInt_congr; intro x hx
    rw [hh2 x hx, hh2 (x ^^^ c) (xor_lt_two_pow hx hc)]
  rw [sum_wht_fourth_eq_auto_sq, sum_wht_fourth_eq_auto_sq, ← Int.mul_sub, ← sumInt_sub]
  have h16 : (16 : Int) ∣ sumInt (2 ^ r) (fun c => auto1D r h2 c ^ 2 - auto1D r h1 c ^ 2) := by
    apply sumInt_dvd; intro c hc
    rw [hcongr_auto c hc]
    rcases four_dvd_auto_sub_of_mod2 r c hc h1 d with ⟨k, hk⟩
    have h2_a1 : (2 : Int) ∣ auto1D r h1 c := by
      by_cases hc0 : c = 0
      · subst hc0
        rcases two_dvd_auto0_sub_wht0 r h1 with ⟨u, hu⟩
        rcases heven with ⟨v, hv⟩
        exact ⟨u + v, by omega⟩
      · exact two_dvd_auto1D_nonzero r c hc hc0 h1
    rcases h2_a1 with ⟨a, ha⟩
    refine ⟨a * k + k * k, ?_⟩
    have hsub : auto1D r (fun x => h1 x + 2 * d x) c = 2 * a + 4 * k := by omega
    rw [hsub, ha]; grind
  rcases h16 with ⟨u, hu⟩
  exact ⟨u, by rw [hu]; ac_rfl⟩

/-- **UNIVERSAL LEMMA 2.3b (`lemma_wht4_congr_mod2_odd`, ALL `r ≥ 0`)**:
    If `h1(x) ≡ h2(x) (mod 2)` everywhere and `∑ h1` is ODD, then
    `16 * 2^r ∣ (∑_b (wht(h2)[b]^2 - 1)^2 - ∑_b (wht(h1)[b]^2 - 1)^2)`! -/
theorem lemma_wht4_congr_mod2_odd (r : Nat) (h1 h2 : Nat → Int)
    (hodd : wht r h1 0 % 2 = 1)
    (hmod : ∀ x, x < 2 ^ r → (2 : Int) ∣ (h2 x - h1 x)) :
    (16 * (2 ^ r : Int)) ∣
      (sumInt (2 ^ r) (fun b => (wht r h2 b ^ 2 - 1) ^ 2) -
       sumInt (2 ^ r) (fun b => (wht r h1 b ^ 2 - 1) ^ 2)) := by
  let d : Nat → Int := fun x => (h2 x - h1 x) / 2
  have hh2 : ∀ x, x < 2 ^ r → h2 x = h1 x + 2 * d x := by
    intro x hx; rcases hmod x hx with ⟨t, ht⟩; dsimp only [d]; omega
  have hcongr_auto : ∀ c, c < 2 ^ r → auto1D r h2 c = auto1D r (fun x => h1 x + 2 * d x) c := by
    intro c hc; unfold auto1D; apply sumInt_congr; intro x hx
    rw [hh2 x hx, hh2 (x ^^^ c) (xor_lt_two_pow hx hc)]
  have hexp : ∀ h : Nat → Int, sumInt (2 ^ r) (fun b => (wht r h b ^ 2 - 1) ^ 2) =
      (2 ^ r : Int) * (sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) - 2 * auto1D r h 0 + 1) := by
    intro h
    have hpt : ∀ b, (wht r h b ^ 2 - 1) ^ 2 = wht r h b ^ 4 - 2 * (wht r h b * wht r h b) + 1 := by
      intro b; grind
    rw [sumInt_congr (fun b _ => hpt b), sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_const]
    rw [sum_wht_fourth_eq_auto_sq, sum_wht_sq, ← auto1D_zero]
    have hN : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
    rw [hN]; grind
  rw [hexp h2, hexp h1, ← Int.mul_sub]
  have h16 : (16 : Int) ∣
      ((sumInt (2 ^ r) (fun c => auto1D r h2 c ^ 2) - 2 * auto1D r h2 0 + 1) -
       (sumInt (2 ^ r) (fun c => auto1D r h1 c ^ 2) - 2 * auto1D r h1 0 + 1)) := by
    have hsplit : ∀ h : Nat → Int,
        sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) - 2 * auto1D r h 0 + 1 =
        (auto1D r h 0 - 1) ^ 2 + sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h c ^ 2) := by
      intro h
      have h0 : auto1D r h 0 ^ 2 = sumInt (2 ^ r) (fun c => if c = 0 then auto1D r h c ^ 2 else 0) := by
        rw [← sumInt_single (2 ^ r) 0 (Nat.two_pow_pos r) (auto1D r h 0 ^ 2)]
        apply sumInt_congr; intro c _; by_cases hc : c = 0 <;> simp [hc]
      have hadd : sumInt (2 ^ r) (fun c => if c = 0 then auto1D r h c ^ 2 else 0) +
          sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h c ^ 2) =
          sumInt (2 ^ r) (fun c => auto1D r h c ^ 2) := by
        rw [← sumInt_add]; apply sumInt_congr; intro c _; by_cases hc : c = 0 <;> simp [hc]
      rw [← h0] at hadd; grind
    rw [hsplit h2, hsplit h1]
    have h0_16 : (16 : Int) ∣ ((auto1D r h2 0 - 1) ^ 2 - (auto1D r h1 0 - 1) ^ 2) := by
      rw [hcongr_auto 0 (Nat.two_pow_pos r)]
      rcases four_dvd_auto_sub_of_mod2 r 0 (Nat.two_pow_pos r) h1 d with ⟨k, hk⟩
      have hA_odd : auto1D r h1 0 % 2 = 1 := by
        rcases two_dvd_auto0_sub_wht0 r h1 with ⟨u, hu⟩; omega
      let t := (auto1D r h1 0 - 1) / 2
      have ht : auto1D r h1 0 - 1 = 2 * t := by omega
      have h2eq : auto1D r (fun x => h1 x + 2 * d x) 0 - 1 = 2 * t + 4 * k := by omega
      refine ⟨t * k + k * k, ?_⟩
      rw [ht, h2eq]; grind
    have hnz_16 : (16 : Int) ∣
        (sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h2 c ^ 2) -
         sumInt (2 ^ r) (fun c => if c = 0 then 0 else auto1D r h1 c ^ 2)) := by
      rw [← sumInt_sub]
      apply sumInt_dvd; intro c hc
      by_cases hc0 : c = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        rw [hcongr_auto c hc]
        rcases four_dvd_auto_sub_of_mod2 r c hc h1 d with ⟨k, hk⟩
        rcases two_dvd_auto1D_nonzero r c hc hc0 h1 with ⟨a, ha⟩
        refine ⟨a * k + k * k, ?_⟩
        have hsub : auto1D r (fun x => h1 x + 2 * d x) c = 2 * a + 4 * k := by omega
        rw [hsub, ha]; grind
    rcases h0_16 with ⟨u1, hu1⟩; rcases hnz_16 with ⟨u2, hu2⟩
    exact ⟨u1 + u2, by omega⟩
  rcases h16 with ⟨u, hu⟩
  exact ⟨u, by rw [hu]; ac_rfl⟩

/-- **UNIVERSAL LEMMA 2.4 (`lemma_sign_cancel_mod32`, ALL `r ≥ 0`, ALL `c < 2^r`)**:
    For ANY `{0, ±1}`-valued `f` (with `|f| = fun x => f x * f x`) and ANY `±1`-valued `P`:
    `32 ∣ ((auto1D r (|f|) c ^ 2 + auto1D r (P * |f|) c ^ 2) - (auto1D r f c ^ 2 + auto1D r (P * f) c ^ 2))`! -/
theorem lemma_sign_cancel_mod32 (r c : Nat) (hc : c < 2 ^ r) (f P : Nat → Int)
    (hf : ∀ x, x < 2 ^ r → f x = 0 ∨ f x = 1 ∨ f x = -1)
    (hP : ∀ x, x < 2 ^ r → P x = 1 ∨ P x = -1) :
    (32 : Int) ∣
      ((auto1D r (fun x => f x * f x) c ^ 2 + auto1D r (fun x => P x * (f x * f x)) c ^ 2) -
       (auto1D r f c ^ 2 + auto1D r (fun x => P x * f x) c ^ 2)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h1 : auto1D r (fun x => f x * f x) 0 = auto1D r f 0 := by
      unfold auto1D; apply sumInt_congr; intro x hx
      simp only [Nat.xor_zero]
      rcases hf x hx with h | h | h <;> rw [h] <;> decide
    have h2 : auto1D r (fun x => P x * (f x * f x)) 0 = auto1D r (fun x => P x * f x) 0 := by
      unfold auto1D; apply sumInt_congr; intro x hx
      simp only [Nat.xor_zero]
      rcases hf x hx with h | h | h <;> rcases hP x hx with hp | hp <;> rw [h, hp] <;> decide
    rw [h1, h2]; exact ⟨0, by omega⟩
  · -- Partition ordered pairs `(x, x ^^^ c)` with `x < x ^^^ c` into 4 buckets `(s, p) ∈ {±1}^2`!
    let a : Int := sumInt (2 ^ r) (fun x => if x < x ^^^ c ∧ f x * f (x ^^^ c) = 1  ∧ P x * P (x ^^^ c) = 1  then 1 else 0)
    let b : Int := sumInt (2 ^ r) (fun x => if x < x ^^^ c ∧ f x * f (x ^^^ c) = 1  ∧ P x * P (x ^^^ c) = -1 then 1 else 0)
    let k : Int := sumInt (2 ^ r) (fun x => if x < x ^^^ c ∧ f x * f (x ^^^ c) = -1 ∧ P x * P (x ^^^ c) = 1  then 1 else 0)
    let d : Int := sumInt (2 ^ r) (fun x => if x < x ^^^ c ∧ f x * f (x ^^^ c) = -1 ∧ P x * P (x ^^^ c) = -1 then 1 else 0)
    -- Helper: for any symmetric pair function g (g(x) = g(x^c)), ∑_x g(x) = 2 * ∑_{x < x^c} g(x)!
    have hsym : ∀ g : Nat → Int, (∀ x, x < 2 ^ r → g (x ^^^ c) = g x) →
        sumInt (2 ^ r) g = 2 * sumInt (2 ^ r) (fun x => if x < x ^^^ c then g x else 0) := by
      intro g hg
      have hre : sumInt (2 ^ r) (fun x => if x < x ^^^ c then g x else 0) =
          sumInt (2 ^ r) (fun x => if x ^^^ c < x then g x else 0) := by
        rw [← sumInt_xor_reindex r c hc (fun x => if x < x ^^^ c then g x else 0)]
        apply sumInt_congr; intro x hx
        rw [xor_cancel_right, hg x hx]
      have h2 : 2 * sumInt (2 ^ r) (fun x => if x < x ^^^ c then g x else 0) =
          sumInt (2 ^ r) (fun x => (if x < x ^^^ c then g x else 0) + (if x ^^^ c < x then g x else 0)) := by
        rw [sumInt_add, ← hre]; omega
      rw [h2]; apply sumInt_congr; intro x _
      have hne : x ≠ x ^^^ c := by
        intro h; have := (xor_eq_zero_iff x (x ^^^ c)).mpr h
        have hxc : x ^^^ (x ^^^ c) = c := by
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases x.testBit i <;> cases c.testBit i <;> rfl
        rw [hxc] at this; exact hc0 this
      by_cases hlt : x < x ^^^ c
      · have : ¬ (x ^^^ c < x) := by omega
        simp [hlt, this]
      · have : x ^^^ c < x := by omega
        simp [hlt, this]
    -- Express all 4 autocorrelations in terms of a, b, k, d!
    have h_abs : auto1D r (fun x => f x * f x) c = 2 * (a + b + k + d) := by
      unfold auto1D
      rw [hsym (fun x => (f x * f x) * (f (x ^^^ c) * f (x ^^^ c)))
            (fun x _ => by rw [xor_cancel_right]; ac_rfl)]
      congr 1; dsimp only [a, b, k, d]
      rw [← sumInt_add, ← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      by_cases hlt : x < x ^^^ c
      · rcases hf x hx with h1 | h1 | h1 <;> rcases hf (x ^^^ c) hx' with h2 | h2 | h2 <;>
          rcases hP x hx with p1 | p1 <;> rcases hP (x ^^^ c) hx' with p2 | p2 <;>
          simp [hlt, h1, h2, p1, p2]
      · simp [hlt]
    have h_Pabs : auto1D r (fun x => P x * (f x * f x)) c = 2 * (a - b + k - d) := by
      unfold auto1D
      rw [hsym (fun x => (P x * (f x * f x)) * (P (x ^^^ c) * (f (x ^^^ c) * f (x ^^^ c))))
            (fun x _ => by rw [xor_cancel_right]; ac_rfl)]
      congr 1; dsimp only [a, b, k, d]
      rw [← sumInt_sub, ← sumInt_add, ← sumInt_sub]
      apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      by_cases hlt : x < x ^^^ c
      · rcases hf x hx with h1 | h1 | h1 <;> rcases hf (x ^^^ c) hx' with h2 | h2 | h2 <;>
          rcases hP x hx with p1 | p1 <;> rcases hP (x ^^^ c) hx' with p2 | p2 <;>
          simp [hlt, h1, h2, p1, p2]
      · simp [hlt]
    have h_f : auto1D r f c = 2 * (a + b - k - d) := by
      unfold auto1D
      rw [hsym (fun x => f x * f (x ^^^ c)) (fun x _ => by rw [xor_cancel_right, Int.mul_comm])]
      congr 1; dsimp only [a, b, k, d]
      rw [← sumInt_add, ← sumInt_sub, ← sumInt_sub]
      apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      by_cases hlt : x < x ^^^ c
      · rcases hf x hx with h1 | h1 | h1 <;> rcases hf (x ^^^ c) hx' with h2 | h2 | h2 <;>
          rcases hP x hx with p1 | p1 <;> rcases hP (x ^^^ c) hx' with p2 | p2 <;>
          simp [hlt, h1, h2, p1, p2]
      · simp [hlt]
    have h_Pf : auto1D r (fun x => P x * f x) c = 2 * (a - b - k + d) := by
      unfold auto1D
      rw [hsym (fun x => (P x * f x) * (P (x ^^^ c) * f (x ^^^ c)))
            (fun x _ => by rw [xor_cancel_right]; ac_rfl)]
      congr 1; dsimp only [a, b, k, d]
      rw [← sumInt_sub, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      by_cases hlt : x < x ^^^ c
      · rcases hf x hx with h1 | h1 | h1 <;> rcases hf (x ^^^ c) hx' with h2 | h2 | h2 <;>
          rcases hP x hx with p1 | p1 <;> rcases hP (x ^^^ c) hx' with p2 | p2 <;>
          simp [hlt, h1, h2, p1, p2]
      · simp [hlt]
    rw [h_abs, h_Pabs, h_f, h_Pf]
    exact ⟨a * k + b * d, by grind⟩

/-- **UNIVERSAL LEMMA 2.5 (`lemma_even_w4_div_16Nq`, ALL `r ≥ 4`, ALL disjoint `{0,±1}` `fA, fB`)**:
    If `|fA(x)| + |fB(x)| = 1` everywhere on `F_2^r` and `4 ∣ (#supp(fA) - #supp(fB))`,
    then `16 * 2^r ∣ ∑_{b < 2^r} (wht r fA b ^ 4 + wht r fB b ^ 4)`!
    (This universally closes Theorem E.2 / `4K ∣ even_w4` for ALL interior shifts with `ap0 = aq0`!) -/
theorem lemma_even_w4_div_16Nq (r : Nat) (hr : r ≥ 4) (fA fB : Nat → Int)
    (hA : ∀ x, x < 2 ^ r → fA x = 0 ∨ fA x = 1 ∨ fA x = -1)
    (hB : ∀ x, x < 2 ^ r → fB x = 0 ∨ fB x = 1 ∨ fB x = -1)
    (hpart : ∀ x, x < 2 ^ r → fA x * fA x + fB x * fB x = 1)
    (hbal : (4 : Int) ∣ sumInt (2 ^ r) (fun x => fA x * fA x - fB x * fB x)) :
    (16 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => wht r fA b ^ 4 + wht r fB b ^ 4) := by
  let gA : Nat → Int := fun x => fA x * fA x
  let gB : Nat → Int := fun x => fB x * fB x
  let h  : Nat → Int := fun x => gA x - gB x  -- pure ±1: h(x) = 1 - 2 * gB(x)!
  -- Step 1: For every c < 2^r, auto(fA)[c]^2 ≡ auto(gA)[c]^2 (mod 16) and same for fB!
  have h16_sign : ∀ f : Nat → Int, (∀ x, x < 2 ^ r → f x = 0 ∨ f x = 1 ∨ f x = -1) →
      ∀ c, c < 2 ^ r → (16 : Int) ∣ (auto1D r (fun x => f x * f x) c ^ 2 - auto1D r f c ^ 2) := by
    intro f hf c hc
    have hsc := lemma_sign_cancel_mod32 r c hc f (fun _ => 1) hf (fun _ _ => Or.inl rfl)
    have h1 : auto1D r (fun x => (1 : Int) * (f x * f x)) c = auto1D r (fun x => f x * f x) c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    have h2 : auto1D r (fun x => (1 : Int) * f x) c = auto1D r f c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    rw [h1, h2] at hsc
    rcases hsc with ⟨u, hu⟩
    exact ⟨u, by omega⟩
  -- Step 2: ∑_b (wht(gA)^4 + wht(gB)^4) = (1/8)*(N^4 + 6*N^2*wht(h)[0]^2 + ∑_b wht(h)[b]^4)!
  --   Since h(x) = 1 - 2*gB(x) and 2 ∣ ∑ gB (because 4 ∣ N - 2*∑ gB and 16 ∣ N!),
  --   Generalized Lemma * (even) gives 8*N ∣ ∑_b (wht(h)[b]/2)^4, i.e., 128*N ∣ ∑_b wht(h)[b]^4!
  have hN16 : (16 : Int) ∣ (2 ^ r : Int) := by
    refine ⟨2 ^ (r - 4), ?_⟩
    have hr4 : r = 4 + (r - 4) := by omega
    conv => lhs; rw [hr4, Int.pow_add]
    rfl
  have h_h_eq : ∀ x, x < 2 ^ r → h x = 1 - 2 * gB x := by
    intro x hx; dsimp only [h, gA, gB]; have := hpart x hx; omega
  have hgB_even : (2 : Int) ∣ sumInt (2 ^ r) gB := by
    have hsum : sumInt (2 ^ r) h = (2 ^ r : Int) - 2 * sumInt (2 ^ r) gB := by
      rw [sumInt_congr h_h_eq, sumInt_sub, sumInt_const, sumInt_mul_left]
      have hN : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
      rw [hN]; omega
    rcases hbal with ⟨u, hu⟩
    rcases hN16 with ⟨v, hv⟩
    have h1 : (2 ^ r : Int) - 2 * sumInt (2 ^ r) gB = 4 * u := by rw [← hsum]; exact hu
    rw [hv] at h1
    exact ⟨4 * v - u, by omega⟩
  have hstar := generalized_lemma_star_even r hr gB hgB_even
  have hwht_h_eq : ∀ b, wht r h b = wht r (fun x => 1 - 2 * gB x) b := by
    intro b; unfold wht; apply sumInt_congr; intro x hx; rw [h_h_eq x hx]
  have h2_wh : ∀ b, (2 : Int) ∣ wht r h b := by
    intro b
    have hd := two_dvd_wht_sub_wht0 r h b
    have hw0 : wht r h 0 = sumInt (2 ^ r) h := by
      unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
    rcases hbal with ⟨u, hu⟩
    rcases hd with ⟨v, hv⟩
    exact ⟨2 * u + v, by rw [hw0] at hv; change sumInt (2 ^ r) h = 4 * u at hu; omega⟩
  -- Relate 8 * ∑ (wht(gA)^4 + wht(gB)^4) = N^4 + 6*N^2*wht(h)[0]^2 + ∑ wht(h)^4!
  have h8_id : 8 * sumInt (2 ^ r) (fun b => wht r gA b ^ 4 + wht r gB b ^ 4) =
      (2 ^ r : Int) ^ 4 + 6 * (2 ^ r : Int) ^ 2 * wht r h 0 ^ 2 +
      sumInt (2 ^ r) (fun b => wht r h b ^ 4) := by
    have hpt : ∀ b, b < 2 ^ r →
        8 * (wht r gA b ^ 4 + wht r gB b ^ 4) =
        (if b = 0 then (2 ^ r : Int) ^ 4 + 6 * (2 ^ r : Int) ^ 2 * wht r h 0 ^ 2 else 0) +
        wht r h b ^ 4 := by
      intro b hb
      have hsum_AB : wht r gA b + wht r gB b = if b = 0 then (2 ^ r : Int) else 0 := by
        unfold wht
        rw [← sumInt_add]
        have h1 : sumInt (2 ^ r) (fun x => gA x * chi r b x + gB x * chi r b x) =
            sumInt (2 ^ r) (fun x => chi r b x) := by
          apply sumInt_congr; intro x hx
          have hp := hpart x hx
          dsimp only [gA, gB]; grind
        rw [h1]
        have h2 : sumInt (2 ^ r) (fun x => chi r b x) = sumInt (2 ^ r) (fun x => chi r x b) :=
          sumInt_congr (fun x _ => chi_comm r b x)
        rw [h2, sumInt_chi_orthog r b hb]
      have hdiff_AB : wht r gA b - wht r gB b = wht r h b := by
        unfold wht; rw [← sumInt_sub]; apply sumInt_congr; intro x _; dsimp only [h]; grind
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte] at hsum_AB ⊢
        grind
      · simp only [hb0, ↓reduceIte] at hsum_AB ⊢
        grind
    rw [← sumInt_mul_left, sumInt_congr hpt, sumInt_add,
        sumInt_single (2 ^ r) 0 (Nat.two_pow_pos r)]
  -- Show 128 * 2^r divides RHS of h8_id!
  have h128_rhs : (128 * (2 ^ r : Int)) ∣
      ((2 ^ r : Int) ^ 4 + 6 * (2 ^ r : Int) ^ 2 * wht r h 0 ^ 2 +
       sumInt (2 ^ r) (fun b => wht r h b ^ 4)) := by
    have h1 : (128 * (2 ^ r : Int)) ∣ (2 ^ r : Int) ^ 4 := by
      rcases hN16 with ⟨v, hv⟩
      refine ⟨32 * v ^ 3, ?_⟩
      have hN3 : (2 ^ r : Int) ^ 4 = (2 ^ r : Int) * (2 ^ r : Int) ^ 3 := by grind
      rw [hN3, hv]; grind
    have h2 : (128 * (2 ^ r : Int)) ∣ (6 * (2 ^ r : Int) ^ 2 * wht r h 0 ^ 2) := by
      rcases hN16 with ⟨v, hv⟩
      have hw0 : wht r h 0 = sumInt (2 ^ r) h := by
        unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
      rcases hbal with ⟨u, hu⟩
      have hw0_eq : wht r h 0 = 4 * u := by rw [hw0]; exact hu
      refine ⟨12 * v * u ^ 2, ?_⟩
      have hsq : (2 ^ r : Int) ^ 2 = (2 ^ r : Int) * (2 ^ r : Int) := by grind
      rw [hsq, hw0_eq]
      have hfactor : 6 * ((2 ^ r : Int) * (2 ^ r : Int)) * (4 * u) ^ 2 =
          96 * (2 ^ r : Int) * (2 ^ r : Int) * u ^ 2 := by grind
      rw [hfactor]
      have h16v : 96 * (2 ^ r : Int) * (2 ^ r : Int) * u ^ 2 =
          96 * (2 ^ r : Int) * (16 * v) * u ^ 2 := by rw [hv]
      rw [h16v]; grind
    have h3 : (128 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => wht r h b ^ 4) := by
      have h16mul : sumInt (2 ^ r) (fun b => wht r h b ^ 4) =
          16 * sumInt (2 ^ r) (fun b => (wht r (fun x => 1 - 2 * gB x) b / 2) ^ 4) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro b _
        rcases h2_wh b with ⟨q, hq⟩
        rw [← hwht_h_eq b, hq]
        have hdiv : 2 * q / 2 = q := by omega
        rw [hdiv]; grind
      rw [h16mul]
      rcases hstar with ⟨u, hu⟩
      rw [hu]; exact ⟨u, by grind⟩
    exact Int.dvd_add (Int.dvd_add h1 h2) h3
  -- Divide h8_id by 8 -> 16*2^r ∣ ∑ (wht(gA)^4 + wht(gB)^4)!
  have h16_g : (16 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => wht r gA b ^ 4 + wht r gB b ^ 4) := by
    rcases h128_rhs with ⟨u, hu⟩
    rw [← h8_id] at hu
    have hmul : 128 * (2 ^ r : Int) * u = 8 * (16 * (2 ^ r : Int) * u) := by grind
    rw [hmul] at hu
    exact ⟨u, by omega⟩
  -- Combine with Step 1 (16*2^r ∣ (∑ wht(gA)^4 + wht(gB)^4) - (∑ wht(fA)^4 + wht(fB)^4))!
  have h16_diff : (16 * (2 ^ r : Int)) ∣
      (sumInt (2 ^ r) (fun b => wht r gA b ^ 4 + wht r gB b ^ 4) -
       sumInt (2 ^ r) (fun b => wht r fA b ^ 4 + wht r fB b ^ 4)) := by
    rw [sumInt_add, sumInt_add, sum_wht_fourth_eq_auto_sq, sum_wht_fourth_eq_auto_sq,
        sum_wht_fourth_eq_auto_sq, sum_wht_fourth_eq_auto_sq]
    have hre : ((2 ^ r : Int) * sumInt (2 ^ r) (fun c => auto1D r gA c ^ 2) +
                (2 ^ r : Int) * sumInt (2 ^ r) (fun c => auto1D r gB c ^ 2)) -
               ((2 ^ r : Int) * sumInt (2 ^ r) (fun c => auto1D r fA c ^ 2) +
                (2 ^ r : Int) * sumInt (2 ^ r) (fun c => auto1D r fB c ^ 2)) =
               (2 ^ r : Int) * sumInt (2 ^ r) (fun c =>
                 (auto1D r gA c ^ 2 - auto1D r fA c ^ 2) + (auto1D r gB c ^ 2 - auto1D r fB c ^ 2)) := by
      rw [sumInt_add, sumInt_sub, sumInt_sub]; grind
    rw [hre]
    have hd16 : (16 : Int) ∣ sumInt (2 ^ r) (fun c =>
        (auto1D r gA c ^ 2 - auto1D r fA c ^ 2) + (auto1D r gB c ^ 2 - auto1D r fB c ^ 2)) :=
      sumInt_dvd (fun c hc => Int.dvd_add (h16_sign fA hA c hc) (h16_sign fB hB c hc))
    rcases hd16 with ⟨u, hu⟩
    exact ⟨u, by rw [hu]; ac_rfl⟩
  rcases h16_g with ⟨u1, hu1⟩
  rcases h16_diff with ⟨u2, hu2⟩
  exact ⟨u1 - u2, by grind⟩

-- ============================================================================
-- SECTION 3: 2D WALSH-HADAMARD TRANSFORM, SUBGROUP QUOTIENTS, & POISSON SUM
-- ============================================================================

/-- 2D Walsh-Hadamard transform on `{0, ..., 2^r - 1}^2`. -/
def wht2D (r : Nat) (f : Nat → Nat → Int) (bu bv : Nat) : Int :=
  sumInt (2 ^ r) (fun u => sumInt (2 ^ r) (fun v => f u v * chi r bu u * chi r bv v))

/-- 2D autocorrelation on `{0, ..., 2^r - 1}^2`. -/
def auto2D (r : Nat) (f : Nat → Nat → Int) (du dv : Nat) : Int :=
  sumInt (2 ^ r) (fun u => sumInt (2 ^ r) (fun v => f u v * f (u ^^^ du) (v ^^^ dv)))

/-- Pack a 2D function `f(u, v)` on `[0, 2^r)^2` into a 1D function on `[0, 2^(2r))` via `x = u + 2^r * v`. -/
@[inline] def pack2D (r : Nat) (f : Nat → Nat → Int) (x : Nat) : Int :=
  f (x % 2 ^ r) (x / 2 ^ r)

/-- Exact equivalence: `wht2D r f bu bv = wht (2 * r) (pack2D r f) (bu + 2^r * bv)`! -/
theorem wht2D_eq_wht (r : Nat) (f : Nat → Nat → Int) (bu bv : Nat) (hbu : bu < 2 ^ r) :
    wht2D r f bu bv = wht (2 * r) (pack2D r f) (bu + 2 ^ r * bv) := by
  unfold wht2D wht pack2D
  have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
  rw [h2r, sumInt_mul_split, sumInt_swap (2 ^ r) (2 ^ r) (fun u v => f u v * chi r bu u * chi r bv v)]
  apply sumInt_congr; intro v _
  apply sumInt_congr; intro u hu
  rw [add_mul_pow_mod hu, add_mul_pow_div hu]
  have h2r' : 2 * r = r + r := Nat.two_mul r
  rw [h2r', chi_add_split r r bu bv u v hbu hu]
  ac_rfl

/-- Exact equivalence: `auto2D r f du dv = auto1D (2 * r) (pack2D r f) (du + 2^r * dv)`! -/
theorem auto2D_eq_auto1D (r : Nat) (f : Nat → Nat → Int) (du dv : Nat) (hdu : du < 2 ^ r) :
    auto2D r f du dv = auto1D (2 * r) (pack2D r f) (du + 2 ^ r * dv) := by
  unfold auto2D auto1D pack2D
  have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
  rw [h2r, sumInt_mul_split, sumInt_swap (2 ^ r) (2 ^ r) (fun u v => f u v * f (u ^^^ du) (v ^^^ dv))]
  apply sumInt_congr; intro v _
  apply sumInt_congr; intro u hu
  rw [add_mul_pow_mod hu, add_mul_pow_div hu, xor_add_mul_pow hu hdu,
      add_mul_pow_mod (xor_lt_two_pow hu hdu), add_mul_pow_div (xor_lt_two_pow hu hdu)]

theorem wht2D_congr {r : Nat} {f g : Nat → Nat → Int}
    (h : ∀ u v, u < 2 ^ r → v < 2 ^ r → f u v = g u v) (bu bv : Nat) :
    wht2D r f bu bv = wht2D r g bu bv := by
  unfold wht2D
  apply sumInt_congr; intro u hu
  apply sumInt_congr; intro v hv
  rw [h u v hu hv]

theorem wht2D_add (r : Nat) (f g : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => f u v + g u v) bu bv = wht2D r f bu bv + wht2D r g bu bv := by
  unfold wht2D
  rw [← sumInt_add]
  apply sumInt_congr; intro u _
  rw [← sumInt_add]
  apply sumInt_congr; intro v _; grind

theorem wht2D_sub (r : Nat) (f g : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => f u v - g u v) bu bv = wht2D r f bu bv - wht2D r g bu bv := by
  unfold wht2D
  rw [← sumInt_sub]
  apply sumInt_congr; intro u _
  rw [← sumInt_sub]
  apply sumInt_congr; intro v _; grind

theorem wht2D_mul_const (r : Nat) (c : Int) (f : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => c * f u v) bu bv = c * wht2D r f bu bv := by
  unfold wht2D
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro u _
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro v _; dsimp only; ac_rfl

/-- 2D spatial shift: shifting `(u, v)` by `(su, sv)` multiplies `wht2D` by `chi r bu su * chi r bv sv`. -/
theorem wht2D_shift (r su sv : Nat) (hsu : su < 2 ^ r) (hsv : sv < 2 ^ r)
    (f : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => f (u ^^^ su) (v ^^^ sv)) bu bv =
    chi r bu su * chi r bv sv * wht2D r f bu bv := by
  unfold wht2D
  rw [← sumInt_xor_reindex r su hsu]
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro u _
  rw [← sumInt_xor_reindex r sv hsv, ← sumInt_mul_left]
  apply sumInt_congr; intro v _
  dsimp only
  rw [xor_cancel_right, xor_cancel_right, chi_xor_right, chi_xor_right]
  ac_rfl

/-- 2D linear-phase modulation: multiplying `f(u, v)` by `chi r du u * chi r dv v` shifts `(bu, bv)`. -/
theorem wht2D_modulate (r du dv : Nat) (f : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => chi r du u * chi r dv v * f u v) bu bv =
    wht2D r f (bu ^^^ du) (bv ^^^ dv) := by
  unfold wht2D
  apply sumInt_congr; intro u _
  apply sumInt_congr; intro v _
  dsimp only
  have h1 : chi r (bu ^^^ du) u = chi r bu u * chi r du u := by
    rw [chi_comm, chi_xor_right, chi_comm r u bu, chi_comm r u du]
  have h2 : chi r (bv ^^^ dv) v = chi r bv v * chi r dv v := by
    rw [chi_comm, chi_xor_right, chi_comm r v bv, chi_comm r v dv]
  rw [h1, h2]; ac_rfl

/-- 2D coordinate swap: `wht2D r (fun u v => f v u) bu bv = wht2D r f bv bu`. -/
theorem wht2D_swap (r : Nat) (f : Nat → Nat → Int) (bu bv : Nat) :
    wht2D r (fun u v => f v u) bu bv = wht2D r f bv bu := by
  unfold wht2D
  rw [sumInt_swap]
  apply sumInt_congr; intro v _
  apply sumInt_congr; intro u _; dsimp only; ac_rfl

/-- 2D Parseval identity: `∑_{bu, bv} (wht2D r f bu bv)^2 = 2^(2r) * ∑_{u, v} (f u v)^2`. -/
theorem sum_wht2D_sq (r : Nat) (f : Nat → Nat → Int) :
    sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv => wht2D r f bu bv * wht2D r f bu bv)) =
    (2 ^ (2 * r) : Int) * sumInt (2 ^ r) (fun u => sumInt (2 ^ r) (fun v => f u v * f u v)) := by
  have hL : sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv => wht2D r f bu bv * wht2D r f bu bv)) =
      sumInt (2 ^ (2 * r)) (fun b => wht (2 * r) (pack2D r f) b * wht (2 * r) (pack2D r f) b) := by
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2r, sumInt_mul_split, sumInt_swap (2 ^ r) (2 ^ r) (fun bu bv => wht2D r f bu bv * wht2D r f bu bv)]
    apply sumInt_congr; intro bv _
    apply sumInt_congr; intro bu hbu
    rw [wht2D_eq_wht r f bu bv hbu]
  have hR : sumInt (2 ^ (2 * r)) (fun x => pack2D r f x * pack2D r f x) =
      sumInt (2 ^ r) (fun u => sumInt (2 ^ r) (fun v => f u v * f u v)) := by
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2r, sumInt_mul_split, sumInt_swap]
    apply sumInt_congr; intro u hu
    apply sumInt_congr; intro v _
    simp only [pack2D, add_mul_pow_mod hu, add_mul_pow_div hu]
  rw [hL, sum_wht_sq, hR]

/-- 2D Wiener-Khinchin identity: `∑_{bu, bv} (wht2D r f bu bv)^4 = 2^(2r) * ∑_{du, dv} (auto2D r f du dv)^2`. -/
theorem sum_wht2D_fourth_eq_auto2D_sq (r : Nat) (f : Nat → Nat → Int) :
    sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv => wht2D r f bu bv ^ 4)) =
    (2 ^ (2 * r) : Int) * sumInt (2 ^ r) (fun du => sumInt (2 ^ r) (fun dv => auto2D r f du dv ^ 2)) := by
  have hL : sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv => wht2D r f bu bv ^ 4)) =
      sumInt (2 ^ (2 * r)) (fun b => wht (2 * r) (pack2D r f) b ^ 4) := by
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2r, sumInt_mul_split, sumInt_swap (2 ^ r) (2 ^ r) (fun bu bv => wht2D r f bu bv ^ 4)]
    apply sumInt_congr; intro bv _
    apply sumInt_congr; intro bu hbu
    rw [wht2D_eq_wht r f bu bv hbu]
  have hR : sumInt (2 ^ (2 * r)) (fun c => auto1D (2 * r) (pack2D r f) c ^ 2) =
      sumInt (2 ^ r) (fun du => sumInt (2 ^ r) (fun dv => auto2D r f du dv ^ 2)) := by
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2r, sumInt_mul_split, sumInt_swap]
    apply sumInt_congr; intro du hdu
    apply sumInt_congr; intro dv _
    rw [auto2D_eq_auto1D r f du dv hdu]
  rw [hL, sum_wht_fourth_eq_auto_sq, hR]

/-- **2D TOP-BIT BLOCK SPLITTING (`wht2D (r + 1)` → `wht2D r` over the 4 `(x2, y2)` quadrants!)**:
    For `bu = bu0 + 2^r * ax` and `bv = bv0 + 2^r * ay` (`bu0, bv0 < 2^r`, `ax, ay < 2`),
    `wht2D (r + 1) f (bu0 + 2^r * ax) (bv0 + 2^r * ay) = wht2D r (J_{ax, ay}) bu0 bv0`
    where `J_{ax, ay}(u, v) = f(u,v) + (-1)^ax f(u+H,v) + (-1)^ay f(u,v+H) + (-1)^(ax+ay) f(u+H,v+H)`. -/
theorem wht2D_topbit_split (r : Nat) (f : Nat → Nat → Int) (bu0 bv0 ax ay : Nat)
    (hbu0 : bu0 < 2 ^ r) (hbv0 : bv0 < 2 ^ r) :
    wht2D (r + 1) f (bu0 + 2 ^ r * ax) (bv0 + 2 ^ r * ay) =
    wht2D r (fun u v =>
      f u v + signBit ax * f (u + 2 ^ r) v +
      signBit ay * f u (v + 2 ^ r) + signBit (ax + ay) * f (u + 2 ^ r) (v + 2 ^ r)) bu0 bv0 := by
  unfold wht2D
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, sumInt_double]
  apply sumInt_congr; intro u hu
  rw [sumInt_double, sumInt_double, ← sumInt_add]
  apply sumInt_congr; intro v hv
  have hc : ∀ a b x y, a < 2 ^ r → x < 2 ^ r →
      chi (r + 1) (a + 2 ^ r * b) (x + 2 ^ r * y) = chi r a x * signBit (b * y) := by
    intro a b x y ha hx
    rw [chi_add_split r 1 a b x y ha hx]
    congr 1
    simp only [chi, dot2, Nat.zero_add, signBit_mod2]
    have hmul : (b % 2) * (y % 2) % 2 = (b * y) % 2 := by
      rw [← Nat.mul_mod]
    simp only [signBit, hmul]
  have h0u : u = u + 2 ^ r * 0 := by omega
  have h1u : 2 ^ r + u = u + 2 ^ r * 1 := by omega
  have h0v : v = v + 2 ^ r * 0 := by omega
  have h1v : 2 ^ r + v = v + 2 ^ r * 1 := by omega
  have hcu0 : chi (r + 1) (bu0 + 2 ^ r * ax) u = chi r bu0 u := by
    conv => lhs; arg 3; rw [h0u]
    rw [hc bu0 ax u 0 hbu0 hu]; simp [signBit]
  have hcu1 : chi (r + 1) (bu0 + 2 ^ r * ax) (2 ^ r + u) = chi r bu0 u * signBit ax := by
    conv => lhs; arg 3; rw [h1u]
    rw [hc bu0 ax u 1 hbu0 hu]; simp
  have hcv0 : chi (r + 1) (bv0 + 2 ^ r * ay) v = chi r bv0 v := by
    conv => lhs; arg 3; rw [h0v]
    rw [hc bv0 ay v 0 hbv0 hv]; simp [signBit]
  have hcv1 : chi (r + 1) (bv0 + 2 ^ r * ay) (2 ^ r + v) = chi r bv0 v * signBit ay := by
    conv => lhs; arg 3; rw [h1v]
    rw [hc bv0 ay v 1 hbv0 hv]; simp
  rw [hcu0, hcu1, hcv0, hcv1, signBit_add, Nat.add_comm (2 ^ r) u, Nat.add_comm (2 ^ r) v]
  grind

/-- **1D INDEX-2 SUBGROUP SYMMETRY VANISHING & FACTORIZATION**:
    If `f(x ^^^ s) = eps * f(x)` (`eps ∈ {±1}`) for some nonzero `s < 2^r`, then:
    1. Whenever `chi r b s ≠ eps`, `wht r f b = 0`!
    2. If `s` has bit `j` set (`s.testBit j = true`, or specifically top bit `2^(r-1)`),
       we can halve the domain!
    Even cleaner: for ANY `s < 2^r` with `f(x ^^^ s) = eps * f(x)`,
    `wht r f b = ((1 + eps * chi r b s) / 2) * wht r f b` (in fact `2 * wht r f b = (1 + eps * chi r b s) * wht r f b`)! -/
theorem wht_symmetry_vanish (r s : Nat) (hs : s < 2 ^ r) (eps : Int) (f : Nat → Int) (b : Nat)
    (heps : eps = 1 ∨ eps = -1)
    (hsym : ∀ x, x < 2 ^ r → f (x ^^^ s) = eps * f x)
    (hne : chi r b s ≠ eps) :
    wht r f b = 0 := by
  have h1 : wht r f b = eps * chi r b s * wht r f b := by
    unfold wht
    conv => lhs; rw [← sumInt_xor_reindex r s hs (fun x => f x * chi r b x)]
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro x hx
    rw [hsym x hx, chi_xor_right]
    ac_rfl
  have hchi : chi r b s = 1 ∨ chi r b s = -1 := by unfold chi signBit; split <;> simp
  rcases heps with he | he <;> rcases hchi with hc | hc <;>
    (rw [he, hc] at h1 hne; first | exact absurd rfl hne | omega)

/-- **2D SYMMETRY VANISHING**: If `f(u ^^^ su, v ^^^ sv) = eps * f(u, v)`, then `wht2D r f bu bv = 0`
    whenever `chi r bu su * chi r bv sv ≠ eps`! -/
theorem wht2D_symmetry_vanish (r su sv : Nat) (hsu : su < 2 ^ r) (hsv : sv < 2 ^ r)
    (eps : Int) (f : Nat → Nat → Int) (bu bv : Nat)
    (heps : eps = 1 ∨ eps = -1)
    (hsym : ∀ u v, u < 2 ^ r → v < 2 ^ r → f (u ^^^ su) (v ^^^ sv) = eps * f u v)
    (hne : chi r bu su * chi r bv sv ≠ eps) :
    wht2D r f bu bv = 0 := by
  have h1 : wht2D r f bu bv = eps * (chi r bu su * chi r bv sv) * wht2D r f bu bv := by
    have hsh := wht2D_shift r su sv hsu hsv f bu bv
    have hmul : wht2D r (fun u v => f (u ^^^ su) (v ^^^ sv)) bu bv = eps * wht2D r f bu bv := by
      rw [wht2D_congr hsym, wht2D_mul_const]
    rw [hmul] at hsh
    have he2 : eps * eps = 1 := by rcases heps with h | h <;> rw [h] <;> decide
    calc wht2D r f bu bv = (eps * eps) * wht2D r f bu bv := by rw [he2, Int.one_mul]
      _ = eps * (eps * wht2D r f bu bv) := by ac_rfl
      _ = eps * (chi r bu su * chi r bv sv * wht2D r f bu bv) := by rw [hsh]
      _ = eps * (chi r bu su * chi r bv sv) * wht2D r f bu bv := by ac_rfl
  have hcu : chi r bu su = 1 ∨ chi r bu su = -1 := by unfold chi signBit; split <;> simp
  have hcv : chi r bv sv = 1 ∨ chi r bv sv = -1 := by unfold chi signBit; split <;> simp
  rcases heps with he | he <;> rcases hcu with h1' | h1' <;> rcases hcv with h2' | h2' <;>
    (rw [he, h1', h2'] at h1 hne; first | exact absurd rfl hne | omega)

/-- **1D WEIGHTED PARSEVAL / POISSON IDENTITY (`∑_b chi(b, h) * W(f)[b]^2 = 2^r * auto1D r f h`)**:
    For any `h < 2^r`, `∑_{b < 2^r} chi r b h * (wht r f b)^2 = 2^r * auto1D r f h`! -/
theorem sum_chi_wht_sq (r h : Nat) (hh : h < 2 ^ r) (f : Nat → Int) :
    sumInt (2 ^ r) (fun b => chi r b h * (wht r f b * wht r f b)) =
    (2 ^ r : Int) * auto1D r f h := by
  have hexp : ∀ b, chi r b h * (wht r f b * wht r f b) =
      sumInt (2 ^ r) (fun x => sumInt (2 ^ r) (fun y => f x * f y * chi r b (x ^^^ y ^^^ h))) := by
    intro b
    unfold wht
    rw [← sumInt_mul_right, ← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left, ← sumInt_mul_left]
    apply sumInt_congr; intro y _
    rw [chi_xor_right, chi_xor_right]
    ac_rfl
  rw [sumInt_congr (fun b _ => hexp b), sumInt_swap]
  unfold auto1D
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro x hx
  rw [sumInt_swap]
  have hy_eval : ∀ y, y < 2 ^ r →
      sumInt (2 ^ r) (fun b => f x * f y * chi r b (x ^^^ y ^^^ h)) =
      if y = x ^^^ h then (2 ^ r : Int) * (f x * f (x ^^^ h)) else 0 := by
    intro y hy
    rw [sumInt_mul_left, sumInt_chi_orthog r (x ^^^ y ^^^ h) (xor_lt_two_pow (xor_lt_two_pow hx hy) hh)]
    have hiff : x ^^^ y ^^^ h = 0 ↔ y = x ^^^ h := by
      constructor
      · intro h0
        have := (xor_eq_zero_iff (x ^^^ y) h).mp h0
        have h1 := congrArg (fun t => x ^^^ t) this
        have h2 : x ^^^ (x ^^^ y) = y := by
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases x.testBit i <;> cases y.testBit i <;> rfl
        rw [h2] at h1; exact h1
      · intro heq; subst heq
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor, Nat.zero_testBit]
        cases x.testBit i <;> cases h.testBit i <;> rfl
    by_cases hyxh : y = x ^^^ h
    · have h0 := hiff.mpr hyxh
      subst hyxh; simp [h0, Int.mul_comm]
    · have hne : x ^^^ y ^^^ h ≠ 0 := fun h0 => hyxh (hiff.mp h0)
      simp [hyxh, hne]
  rw [sumInt_congr hy_eval, sumInt_single (2 ^ r) (x ^^^ h) (xor_lt_two_pow hx hh)]

/-- **2D WEIGHTED PARSEVAL / POISSON IDENTITY**:
    `∑_{bu, bv} chi(bu, hu) * chi(bv, hv) * W(f)[bu, bv]^2 = 2^(2r) * auto2D r f hu hv`! -/
theorem sum_chi_wht2D_sq (r hu hv : Nat) (hhu : hu < 2 ^ r) (hhv : hv < 2 ^ r) (f : Nat → Nat → Int) :
    sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv =>
      chi r bu hu * chi r bv hv * (wht2D r f bu bv * wht2D r f bu bv))) =
    (2 ^ (2 * r) : Int) * auto2D r f hu hv := by
  have hL : sumInt (2 ^ r) (fun bu => sumInt (2 ^ r) (fun bv =>
      chi r bu hu * chi r bv hv * (wht2D r f bu bv * wht2D r f bu bv))) =
      sumInt (2 ^ (2 * r)) (fun b =>
        chi (2 * r) b (hu + 2 ^ r * hv) *
        (wht (2 * r) (pack2D r f) b * wht (2 * r) (pack2D r f) b)) := by
    have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
    rw [h2r, sumInt_mul_split,
        sumInt_swap (2 ^ r) (2 ^ r) (fun bu bv => chi r bu hu * chi r bv hv * (wht2D r f bu bv * wht2D r f bu bv))]
    apply sumInt_congr; intro bv _
    apply sumInt_congr; intro bu hbu
    rw [wht2D_eq_wht r f bu bv hbu]
    have h2r' : 2 * r = r + r := Nat.two_mul r
    rw [h2r', chi_add_split r r bu bv hu hv hbu hhu]
  rw [hL, sum_chi_wht_sq (2 * r) (hu + 2 ^ r * hv)
        (by have h2r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [Nat.two_mul, Nat.pow_add]
            rw [h2r]
            have : hu + 2 ^ r * hv < 2 ^ r + 2 ^ r * (2 ^ r - 1) := by
              have : hv ≤ 2 ^ r - 1 := by omega
              have hmul : 2 ^ r * hv ≤ 2 ^ r * (2 ^ r - 1) := Nat.mul_le_mul_left _ this
              omega
            have hpos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
            have hmul2 : 2 ^ r + 2 ^ r * (2 ^ r - 1) = 2 ^ r * 2 ^ r := by
              calc 2 ^ r + 2 ^ r * (2 ^ r - 1) = 2 ^ r * 1 + 2 ^ r * (2 ^ r - 1) := by simp
                _ = 2 ^ r * (1 + (2 ^ r - 1)) := by rw [← Nat.mul_add]
                _ = 2 ^ r * 2 ^ r := by congr 1; omega
            omega),
      ← auto2D_eq_auto1D r f hu hv hhu]

/-- **GENERAL `F_2^r` SUBGROUP-QUOTIENT WHT FACTORIZATION (SINGLE STEP)**:
    If `f : Nat → Int` on `[0, 2^(r+1))` satisfies `f(x ^^^ s) = eps * f(x)` for a vector `s`
    with top bit set (`2^r ≤ s < 2^(r+1)`, i.e. `s = s0 + 2^r` with `s0 < 2^r`), then:
    - For `b = b0 + 2^r * top` (`b0 < 2^r`, `top < 2`):
      * If `chi r b0 s0 * signBit top ≠ eps`, `wht (r + 1) f b = 0`;
      * If `chi r b0 s0 * signBit top = eps`, `wht (r + 1) f b = 2 * wht r f b0`!
    Applying this `m` times via an explicit linear coordinate change gives EVERY `G_4, G_8, G_16`
    quotient reduction cleanly! -/
theorem wht_topbit_symmetry (r s0 : Nat) (hs0 : s0 < 2 ^ r) (eps : Int) (f : Nat → Int)
    (heps : eps = 1 ∨ eps = -1)
    (hsym : ∀ x, x < 2 ^ (r + 1) → f (x ^^^ (s0 + 2 ^ r)) = eps * f x)
    (b0 top : Nat) (hb0 : b0 < 2 ^ r) (_htop : top < 2) :
    wht (r + 1) f (b0 + 2 ^ r * top) =
    if chi r b0 s0 * signBit top = eps then 2 * wht r f b0 else 0 := by
  have hs_lt : s0 + 2 ^ r < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  have hchi_s : chi (r + 1) (b0 + 2 ^ r * top) (s0 + 2 ^ r) = chi r b0 s0 * signBit top := by
    have h1 : s0 + 2 ^ r = s0 + 2 ^ r * 1 := by omega
    rw [h1, chi_add_split r 1 b0 top s0 1 hb0 hs0]
    congr 1; simp [chi, dot2, signBit]
  by_cases hmatch : chi r b0 s0 * signBit top = eps
  · simp only [hmatch, ↓reduceIte]
    unfold wht
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumInt_double]
    have h2nd : sumInt (2 ^ r) (fun x => f (2 ^ r + x) * chi (r + 1) (b0 + 2 ^ r * top) (2 ^ r + x)) =
        sumInt (2 ^ r) (fun x => f x * chi r b0 x) := by
      rw [← sumInt_xor_reindex r s0 hs0]
      apply sumInt_congr; intro x hx
      have hxs : x ^^^ s0 < 2 ^ r := xor_lt_two_pow hx hs0
      have harg : 2 ^ r + (x ^^^ s0) = x ^^^ (s0 + 2 ^ r) := by
        have h1 : x = x + 2 ^ r * 0 := by omega
        have h2 : s0 + 2 ^ r = s0 + 2 ^ r * 1 := by omega
        have h3 := xor_add_mul_pow (r := r) (a1 := x) (b1 := 0) (a2 := s0) (b2 := 1) hx hs0
        rw [← h1, ← h2] at h3; rw [h3]; simp; omega
      have hxlt : x < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
      rw [harg, hsym x hxlt]
      have hchi_x : chi (r + 1) (b0 + 2 ^ r * top) (x ^^^ (s0 + 2 ^ r)) =
          chi r b0 x * eps := by
        rw [chi_xor_right, hchi_s, hmatch]
        congr 1
        have h0 : x = x + 2 ^ r * 0 := by omega
        conv => lhs; arg 3; rw [h0]
        rw [chi_add_split r 1 b0 top x 0 hb0 hx]
        simp [chi, dot2, signBit]
      rw [hchi_x]
      have he2 : eps * eps = 1 := by rcases heps with h | h <;> rw [h] <;> decide
      calc eps * f x * (chi r b0 x * eps) = (eps * eps) * (f x * chi r b0 x) := by ac_rfl
        _ = f x * chi r b0 x := by rw [he2, Int.one_mul]
    have h1st : sumInt (2 ^ r) (fun x => f x * chi (r + 1) (b0 + 2 ^ r * top) x) =
        sumInt (2 ^ r) (fun x => f x * chi r b0 x) := by
      apply sumInt_congr; intro x hx
      congr 1
      have h0 : x = x + 2 ^ r * 0 := by omega
      conv => lhs; arg 3; rw [h0]
      rw [chi_add_split r 1 b0 top x 0 hb0 hx]
      simp [chi, dot2, signBit]
    rw [sumInt_add, h1st, h2nd]; omega
  · simp only [hmatch, ↓reduceIte]
    exact wht_symmetry_vanish (r + 1) (s0 + 2 ^ r) hs_lt eps f (b0 + 2 ^ r * top) heps hsym
      (by rw [hchi_s]; exact hmatch)

-- ============================================================================
-- SECTION 4: MULTIPLICATION BIT IDENTITIES, `Fmode`, `Wmode`, `T4_sub`, `T4_total`
-- ============================================================================

/-- Mode function `Fmode k ap aq sig t` on `[0, 2^(k-2))^2`:
    nonzero iff `C(u, v) ^^^ C(u ^^^ ap, v ^^^ aq) = t`, with value `(-1)^{A(u,v) + A(u^ap,v^aq) + sig*C(u^ap,v^aq)}`. -/
def Fmode (k ap aq sig t u v : Nat) : Int :=
  let c0 := multBit (k - 1) u v
  let c1 := multBit (k - 1) (u ^^^ ap) (v ^^^ aq)
  let a0 := multBit k u v
  let a1 := multBit k (u ^^^ ap) (v ^^^ aq)
  if (c0 + c1) % 2 = t then signBit (a0 + a1 + sig * c1) else 0

/-- 2D WHT of `Fmode k ap aq sig t` on `[0, 2^(k-2))^2`. -/
def Wmode (k ap aq sig t bu bv : Nat) : Int :=
  wht2D (k - 2) (Fmode k ap aq sig t) bu bv

/-- Single-shift 4th-moment sum `T4_sub k ap aq = ∑_{sig, t < 2} ∑_{bu, bv < R} Wmode^4`. -/
def T4_sub (k ap aq : Nat) : Int :=
  sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt (2 ^ (k - 2)) (fun bu => sumInt (2 ^ (k - 2)) (fun bv =>
      Wmode k ap aq sig t bu bv ^ 4))))

/-- Total reduced 4th-moment sum `T4_total k = ∑_{ap, aq < R} T4_sub k ap aq`. -/
def T4_total (k : Nat) : Int :=
  sumInt (2 ^ (k - 2)) (fun ap => sumInt (2 ^ (k - 2)) (fun aq => T4_sub k ap aq))

private theorem top_split_mod2_aux (Q u0 v0 Rh xu xv : Nat) (hxu : xu < 2) (hxv : xv < 2) :
    (Q + xu * (2 * v0 + 1) + xv * (2 * u0 + 1) + 4 * Rh * xu * xv) / 2 % 2 =
    (Q / 2 % 2 + xu * (v0 % 2) + xv * (u0 % 2) + Q % 2 * (xu + xv) + xu * xv) % 2 := by
  have hxu_cases : xu = 0 ∨ xu = 1 := by omega
  have hxv_cases : xv = 0 ∨ xv = 1 := by omega
  rcases hxu_cases with hx | hx <;> rcases hxv_cases with hy | hy <;> subst hx <;> subst hy
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; omega
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]; omega
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero]; omega
  · simp only [Nat.one_mul, Nat.mul_one]
    have hdiv : (Q + (2 * v0 + 1) + (2 * u0 + 1) + 4 * Rh) / 2 = Q / 2 + v0 + u0 + 1 + 2 * Rh := by
      have hre : Q + (2 * v0 + 1) + (2 * u0 + 1) + 4 * Rh = Q + 2 * (v0 + u0 + 1 + 2 * Rh) := by omega
      rw [hre, Nat.add_mul_div_left _ _ (by decide)]; omega
    have h2 : Q % 2 * (1 + 1) = 2 * (Q % 2) := by omega
    rw [hdiv, h2]; omega

/-- **KEY ARITHMETIC IDENTITY FOR THEOREM A (`ALL k ≥ 3`)**:
    Splitting `u = u0 + 2^(k-2) * xu` and `v = v0 + 2^(k-2) * xv` (`xu, xv < 2`),
    bit `k` of `(2u + 1)(2v + 1)` equals:
      `(multBit k u0 v0 + xu * (v0 % 2) + xv * (u0 % 2) + multBit (k - 1) u0 v0 * (xu + xv) + xu * xv) % 2`! -/
theorem multBit_top_split (k u0 v0 xu xv : Nat) (hk : k ≥ 3) (hxu : xu < 2) (hxv : xv < 2) :
    multBit k (u0 + 2 ^ (k - 2) * xu) (v0 + 2 ^ (k - 2) * xv) =
    (multBit k u0 v0 + xu * (v0 % 2) + xv * (u0 % 2) +
     multBit (k - 1) u0 v0 * (xu + xv) + xu * xv) % 2 := by
  unfold multBit bit
  let R := 2 ^ (k - 2)
  have h2R : 2 ^ (k - 1) = 2 * R := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2)
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4R : 2 ^ k = 4 * R := by
    show 2 ^ k = 4 * 2 ^ (k - 2)
    have : k = (k - 2) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]; rfl
  have hRpos : 0 < R := Nat.two_pow_pos (k - 2)
  have h2Rpos : 0 < 2 * R := by omega
  have hR_even : 2 ∣ R := by
    refine ⟨2 ^ (k - 3), ?_⟩
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rcases hR_even with ⟨Rh, hRh⟩
  let P0 := (2 * u0 + 1) * (2 * v0 + 1)
  have hP0_div : P0 = (2 * R) * (P0 / (2 * R)) + P0 % (2 * R) := (Nat.div_add_mod P0 (2 * R)).symm
  let Q := P0 / (2 * R)
  let rem := P0 % (2 * R)
  have hrem_lt : rem < 2 * R := Nat.mod_lt P0 h2Rpos
  -- Notice C = Q % 2 and A = (Q / 2) % 2!
  have hC : P0 / 2 ^ (k - 1) % 2 = Q % 2 := by rw [h2R]
  have hA : P0 / 2 ^ k % 2 = (Q / 2) % 2 := by
    rw [h4R]
    have : 4 * R = (2 * R) * 2 := by omega
    rw [this, ← Nat.div_div_eq_div_mul]
  -- Expand (2*(u0 + R*xu) + 1) * (2*(v0 + R*xv) + 1) = P0 + (2*R) * (xu*(2*v0+1) + xv*(2*u0+1) + 2*R*xu*xv)!
  have hprod : (2 * (u0 + R * xu) + 1) * (2 * (v0 + R * xv) + 1) =
      (2 * R) * (Q + xu * (2 * v0 + 1) + xv * (2 * u0 + 1) + 4 * Rh * xu * xv) + rem := by
    have h1 : (2 * (u0 + R * xu) + 1) * (2 * (v0 + R * xv) + 1) =
        P0 + (2 * R) * (xu * (2 * v0 + 1) + xv * (2 * u0 + 1)) + 4 * R * R * xu * xv := by
      dsimp only [P0]; grind
    have h2 : 4 * R * R * xu * xv = (2 * R) * (4 * Rh * xu * xv) := by
      rw [hRh]; grind
    rw [h1, h2, hP0_div]
    dsimp only [Q, rem]; grind
  -- Divide by 2^k = 2 * (2*R)!
  have hdiv_4R : (2 * (u0 + R * xu) + 1) * (2 * (v0 + R * xv) + 1) / 2 ^ k =
      (Q + xu * (2 * v0 + 1) + xv * (2 * u0 + 1) + 4 * Rh * xu * xv) / 2 := by
    rw [hprod, h4R]
    have h4 : 4 * R = (2 * R) * 2 := by omega
    rw [h4, ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_add_div h2Rpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  rw [hdiv_4R, hA, hC]
  exact top_split_mod2_aux Q u0 v0 Rh xu xv hxu hxv

/-- Helper: `signBit a = signBit b` whenever `a % 2 = b % 2`. -/
theorem signBit_eq_of_mod2 {a b : Nat} (h : a % 2 = b % 2) : signBit a = signBit b := by
  simp only [signBit, h]

/-- Helper: if `a &&& b = 0`, then `a + b = a ^^^ b`. -/
private theorem add_eq_xor_of_and_zero : ∀ a b : Nat, a &&& b = 0 → a + b = a ^^^ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_lt : a / 2 < a := by omega
      have hbit0 : (a % 2) * (b % 2) = 0 := by
        have h0 : (a &&& b).testBit 0 = false := by rw [hab]; simp
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have hi : (a &&& b).testBit (i + 1) = false := by rw [hab]; simp
        have hdiv2 : ∀ n, n.testBit (i + 1) = (n / 2).testBit i := by
          intro n; have h1 : n / 2 = n / 2 ^ 1 := by simp
          rw [h1, Nat.testBit_div_two_pow, Nat.add_comm]
        rw [Nat.testBit_and, hdiv2, hdiv2] at hi
        rw [Nat.testBit_and, Nat.zero_testBit]; exact hi
      have hrec := ih (a / 2) ha_lt (b / 2) hand_div
      have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        have hdiv2 : ∀ n, (n / 2).testBit i = n.testBit (i + 1) := by
          intro n; have h1 : n / 2 = n / 2 ^ 1 := by simp
          rw [h1, Nat.testBit_div_two_pow, Nat.add_comm]
        rw [hdiv2, Nat.testBit_xor, Nat.testBit_xor, hdiv2, hdiv2]
      have hxor_mod : (a ^^^ b) % 2 = a % 2 + b % 2 := by
        have h0 := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        have hxm : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hxm with hxm | hxm <;> simp_all
      omega

/-- **KEY COMPLEMENTATION IDENTITY FOR THEOREM C (`ALL k ≥ 4`)**:
    For `u < R = 2^(k-2)`, let `u_bar = R - 1 - u = u ^^^ (R - 1)`.
    Then:
    1. `multBit (k - 1) (u ^^^ (R - 1)) v = multBit (k - 1) u v`, AND
    2. `multBit k (u ^^^ (R - 1)) v = (multBit k u v + multBit (k - 1) u v + v % 2) % 2`! -/
theorem xor_pow_sub_one_eq_sub {r u : Nat} (hu : u < 2 ^ r) :
    u ^^^ (2 ^ r - 1) = 2 ^ r - 1 - u := by
  have hadd : (u ^^^ (2 ^ r - 1)) + u = 2 ^ r - 1 := by
    have hsub_tb : ∀ i, (2 ^ r - 1).testBit i = decide (i < r) := fun i =>
      Nat.testBit_two_pow_sub_one r i
    have hand0 : (u ^^^ (2 ^ r - 1)) &&& u = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hsub_tb]
      by_cases hir : i < r
      · simp [hir]
      · have hu_false : u.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hir, hu_false]
    rw [add_eq_xor_of_and_zero _ _ hand0]
    rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  omega

theorem multBit_complement_left (k u v : Nat) (hk : k ≥ 4) (hu : u < 2 ^ (k - 2)) :
    multBit (k - 1) (u ^^^ (2 ^ (k - 2) - 1)) v = multBit (k - 1) u v ∧
    multBit k (u ^^^ (2 ^ (k - 2) - 1)) v = (multBit k u v + multBit (k - 1) u v + v % 2) % 2 := by
  let R := 2 ^ (k - 2)
  have h2R : 2 ^ (k - 1) = 2 * R := by
    show 2 ^ (k - 1) = 2 * 2 ^ (k - 2)
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4R : 2 ^ k = 4 * R := by
    show 2 ^ k = 4 * 2 ^ (k - 2)
    have : k = (k - 2) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]; rfl
  have hRpos : 0 < R := Nat.two_pow_pos (k - 2)
  have h2Rpos : 0 < 2 * R := by omega
  have h4Rpos : 0 < 4 * R := by omega
  have hubar : u ^^^ (R - 1) = R - 1 - u := xor_pow_sub_one_eq_sub hu
  have h2u : 2 * (R - 1 - u) + 1 + (2 * u + 1) = 2 * R := by omega
  let P := (2 * u + 1) * (2 * v + 1)
  let Pbar := (2 * (u ^^^ (R - 1)) + 1) * (2 * v + 1)
  have hsumP : Pbar + P = (2 * R) * (2 * v + 1) := by
    dsimp only [Pbar, P]
    rw [hubar, ← Nat.add_mul, h2u]
  -- P is odd, so P % (2*R) ≥ 1, hence P % (2*R) ≠ 0 and P % (4*R) ≠ 0!
  have hP_odd : P % 2 = 1 := by
    dsimp only [P]
    have : (2 * u + 1) * (2 * v + 1) = 2 * (2 * u * v + u + v) + 1 := by grind
    omega
  have hP_mod2R_pos : 0 < P % (2 * R) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have h2dvd : 2 ∣ P := Nat.dvd_trans (Nat.dvd_mul_right 2 R) (Nat.dvd_of_mod_eq_zero hz)
    omega
  -- Write P = (2*R)*Q + rem with 0 < rem < 2*R!
  let Q := P / (2 * R)
  let rem := P % (2 * R)
  have hrem_lt : rem < 2 * R := Nat.mod_lt P h2Rpos
  have hP_eq : P = (2 * R) * Q + rem := (Nat.div_add_mod P (2 * R)).symm
  -- Since Pbar + P = (2*R)*(2*v + 1), we get Pbar = (2*R)*(2*v - Q) + (2*R - rem)!
  have hQ_le : Q ≤ 2 * v := by
    have : (2 * R) * Q < (2 * R) * (2 * v + 1) := by omega
    have hlt := Nat.lt_of_mul_lt_mul_left this
    omega
  have hPbar_eq : Pbar = (2 * R) * (2 * v - Q) + (2 * R - rem) := by
    have h1 : (2 * R) * (2 * v - Q) + (2 * R) * Q = (2 * R) * (2 * v) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hQ_le]
    have h2 : (2 * R) * (2 * v + 1) = (2 * R) * (2 * v) + 2 * R := by grind
    omega
  have hrem2_lt : 2 * R - rem < 2 * R := by omega
  have hPbar_div2R : Pbar / (2 * R) = 2 * v - Q := by
    rw [hPbar_eq, Nat.mul_add_div h2Rpos, Nat.div_eq_of_lt hrem2_lt, Nat.add_zero]
  have hP_div4R : P / (4 * R) = Q / 2 := by
    have h4 : 4 * R = (2 * R) * 2 := by omega
    rw [h4, ← Nat.div_div_eq_div_mul]
  have hPbar_div4R : Pbar / (4 * R) = (2 * v - Q) / 2 := by
    have h4 : 4 * R = (2 * R) * 2 := by omega
    rw [h4, ← Nat.div_div_eq_div_mul, hPbar_div2R]
  unfold multBit bit
  rw [h2R, h4R]
  show Pbar / (2 * R) % 2 = P / (2 * R) % 2 ∧
       Pbar / (4 * R) % 2 = (P / (4 * R) % 2 + P / (2 * R) % 2 + v % 2) % 2
  rw [hPbar_div2R, hPbar_div4R, hP_div4R]
  change (2 * v - Q) % 2 = Q % 2 ∧ (2 * v - Q) / 2 % 2 = (Q / 2 % 2 + Q % 2 + v % 2) % 2
  constructor <;> omega

theorem multBit_symm (k u v : Nat) : multBit k u v = multBit k v u := by
  unfold multBit; rw [Nat.mul_comm]

theorem multBit_complement_right (k u v : Nat) (hk : k ≥ 4) (hv : v < 2 ^ (k - 2)) :
    multBit (k - 1) u (v ^^^ (2 ^ (k - 2) - 1)) = multBit (k - 1) u v ∧
    multBit k u (v ^^^ (2 ^ (k - 2) - 1)) = (multBit k u v + multBit (k - 1) u v + u % 2) % 2 := by
  rw [multBit_symm (k - 1), multBit_symm k, multBit_symm (k - 1) u v, multBit_symm k u v]
  exact multBit_complement_left k v u hk hv

-- ============================================================================
-- SECTION 5: UNCONDITIONAL THEOREM A (`pauli4Sum = 512 * T4_total`, ALL k ≥ 4!)
-- ============================================================================

/-- Helper: `chi r 1 u = signBit (u % 2)` for `r ≥ 1`, and `chi r b u = signBit (b * (u % 2))` for `b < 2`. -/
theorem chi_bit0 (r b u : Nat) (hr : r ≥ 1) (hb : b < 2) :
    chi r b u = signBit (b * (u % 2)) := by
  cases r with
  | zero => omega
  | succ m =>
    simp only [chi, dot2]
    have hbdiv : b / 2 = 0 := by omega
    rw [hbdiv, dot2_zero_left, Nat.zero_add, signBit_mod2]
    have hb2 : b % 2 = b := by omega
    rw [hb2]

/-- Helper: 4-way `(xu, xv)` elimination on a single shift `(ap + R*ax, aq + R*ay)` (`k ≥ 4`):
    summing `wht2D (k-1) (D_{(au,av)} M_k) bu bv ^ 4` over all `bu, bv < 2*R` equals
    `256 * ∑_{t < 2} ∑_{bu0, bv0 < R} Wmode k ap aq ((ax + ay) % 2) t bu0 bv0 ^ 4`! -/
private theorem pauli4_single_ax_ay (k ap aq ax ay : Nat)
    (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2)) (haq : aq < 2 ^ (k - 2))
    (hax : ax < 2) (hay : ay < 2) :
    let R := 2 ^ (k - 2)
    sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
      wht2D (k - 1) (fun u v =>
        signBit (multBit k u v) * signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ (aq + R * ay))))
        bu bv ^ 4)) =
    256 * sumInt 2 (fun t =>
      sumInt R (fun bu0 => sumInt R (fun bv0 =>
        Wmode k ap aq ((ax + ay) % 2) t bu0 bv0 ^ 4))) := by
  dsimp only
  let r := k - 2
  let R := 2 ^ r
  have hr1 : k - 1 = r + 1 := by omega
  have hr_ge2 : r ≥ 2 := by omega
  have hR_gt2 : 2 ≤ R := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_ge2
    omega
  let D : Nat → Nat → Int := fun u v =>
    signBit (multBit k u v) * signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ (aq + R * ay)))
  -- Split bu = bu0 + R*bx, bv = bv0 + R*by_
  have hsplit_sum : sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv => wht2D (k - 1) D bu bv ^ 4)) =
      sumInt 2 (fun bx => sumInt 2 (fun by_ =>
        sumInt R (fun bu0 => sumInt R (fun bv0 =>
          wht2D (r + 1) D (bu0 + R * bx) (bv0 + R * by_) ^ 4)))) := by
    rw [hr1]
    have hmul : 2 * R = R * 2 := Nat.mul_comm 2 R
    rw [hmul, sumInt_mul_split]
    apply sumInt_congr; intro bx _
    have hinner : ∀ bu0, sumInt (R * 2) (fun bv => wht2D (r + 1) D (bu0 + R * bx) bv ^ 4) =
        sumInt 2 (fun by_ => sumInt R (fun bv0 => wht2D (r + 1) D (bu0 + R * bx) (bv0 + R * by_) ^ 4)) := by
      intro bu0; rw [sumInt_mul_split]
    rw [sumInt_congr (fun bu0 _ => hinner bu0), sumInt_swap]
  rw [hsplit_sum]
  -- Pointwise formula for D(u0 + R*xu, v0 + R*xv) for xu, xv < 2!
  have hD_pt : ∀ u0 v0 xu xv, u0 < R → v0 < R → xu < 2 → xv < 2 →
      D (u0 + R * xu) (v0 + R * xv) =
      signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) *
      (chi r ay u0 * chi r ax v0) *
      signBit (multBit k u0 v0 + multBit k (u0 ^^^ ap) (v0 ^^^ aq) +
               ((ax + ay) % 2) * multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq)) *
      signBit (xu * (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) + aq % 2 + ay) +
               xv * (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) + ap % 2 + ax)) := by
    intro u0 v0 xu xv hu0 hv0 hxu hxv
    dsimp only [D]
    have hxor_u : (u0 + R * xu) ^^^ (ap + R * ax) = (u0 ^^^ ap) + R * (xu ^^^ ax) :=
      xor_add_mul_pow hu0 hap
    have hxor_v : (v0 + R * xv) ^^^ (aq + R * ay) = (v0 ^^^ aq) + R * (xv ^^^ ay) :=
      xor_add_mul_pow hv0 haq
    rw [hxor_u, hxor_v]
    have hxuax : xu ^^^ ax < 2 := xor_lt_two_pow (r := 1) hxu hax
    have hxvay : xv ^^^ ay < 2 := xor_lt_two_pow (r := 1) hxv hay
    rw [multBit_top_split k u0 v0 xu xv (by omega) hxu hxv,
        multBit_top_split k (u0 ^^^ ap) (v0 ^^^ aq) (xu ^^^ ax) (xv ^^^ ay) (by omega) hxuax hxvay]
    rw [chi_bit0 r ay u0 (by omega) hay, chi_bit0 r ax v0 (by omega) hax]
    rw [← signBit_add, ← signBit_add, ← signBit_add, ← signBit_add, ← signBit_add]
    have hmod_u : (u0 ^^^ ap) % 2 = (u0 % 2 + ap % 2) % 2 := by
      have h0 := Nat.testBit_xor u0 ap 0
      simp only [Nat.testBit_zero] at h0
      have h1 : (u0 ^^^ ap) % 2 = 0 ∨ (u0 ^^^ ap) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : u0 % 2 = 0 ∨ u0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h3 : ap % 2 = 0 ∨ ap % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
    have hmod_v : (v0 ^^^ aq) % 2 = (v0 % 2 + aq % 2) % 2 := by
      have h0 := Nat.testBit_xor v0 aq 0
      simp only [Nat.testBit_zero] at h0
      have h1 : (v0 ^^^ aq) % 2 = 0 ∨ (v0 ^^^ aq) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : v0 % 2 = 0 ∨ v0 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h3 : aq % 2 = 0 ∨ aq % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
    have hxua_eq : xu ^^^ ax = (xu + ax) % 2 := by
      have h1 : xu = 0 ∨ xu = 1 := by omega
      have h2 : ax = 0 ∨ ax = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h1 <;> subst h2 <;> decide
    have hxva_eq : xv ^^^ ay = (xv + ay) % 2 := by
      have h1 : xv = 0 ∨ xv = 1 := by omega
      have h2 : ay = 0 ∨ ay = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h1 <;> subst h2 <;> decide
    rw [hmod_u, hmod_v, hxua_eq, hxva_eq]
    apply signBit_eq_of_mod2
    have h1 : xu = 0 ∨ xu = 1 := by omega
    have h2 : xv = 0 ∨ xv = 1 := by omega
    have h3 : ax = 0 ∨ ax = 1 := by omega
    have h4 : ay = 0 ∨ ay = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      rcases h4 with h4 | h4 <;> subst h1 <;> subst h2 <;> subst h3 <;> subst h4 <;>
      (simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one, Nat.add_zero, Nat.zero_add]; omega)
  -- Evaluate the 4-point sum J_{bx, by_}(u0, v0) for fixed bx, by_ < 2!
  have hJ_eval : ∀ bx by_ u0 v0, bx < 2 → by_ < 2 → u0 < R → v0 < R →
      D u0 v0 + signBit bx * D (u0 + R) v0 +
      signBit by_ * D u0 (v0 + R) + signBit (bx + by_) * D (u0 + R) (v0 + R) =
      if (bx + ay + aq % 2) % 2 = (by_ + ax + ap % 2) % 2 then
        4 * signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) *
        (chi r ay u0 * chi r ax v0 * Fmode k ap aq ((ax + ay) % 2) ((bx + ay + aq % 2) % 2) u0 v0)
      else 0 := by
    intro bx by_ u0 v0 hbx hby hu0 hv0
    have h00 : D u0 v0 = D (u0 + R * 0) (v0 + R * 0) := by simp
    have h10 : D (u0 + R) v0 = D (u0 + R * 1) (v0 + R * 0) := by simp
    have h01 : D u0 (v0 + R) = D (u0 + R * 0) (v0 + R * 1) := by simp
    have h11 : D (u0 + R) (v0 + R) = D (u0 + R * 1) (v0 + R * 1) := by simp
    rw [h00, h10, h01, h11,
        hD_pt u0 v0 0 0 hu0 hv0 (by decide) (by decide),
        hD_pt u0 v0 1 0 hu0 hv0 (by decide) (by decide),
        hD_pt u0 v0 0 1 hu0 hv0 (by decide) (by decide),
        hD_pt u0 v0 1 1 hu0 hv0 (by decide) (by decide)]
    let pref : Int := signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) * (chi r ay u0 * chi r ax v0)
    let phase : Int := signBit (multBit k u0 v0 + multBit k (u0 ^^^ ap) (v0 ^^^ aq) +
        ((ax + ay) % 2) * multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq))
    let eU : Nat := multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) + aq % 2 + ay
    let eV : Nat := multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) + ap % 2 + ax
    have hfact : pref * phase * signBit (0 * eU + 0 * eV) +
        signBit bx * (pref * phase * signBit (1 * eU + 0 * eV)) +
        signBit by_ * (pref * phase * signBit (0 * eU + 1 * eV)) +
        signBit (bx + by_) * (pref * phase * signBit (1 * eU + 1 * eV)) =
        pref * phase * ((1 + signBit (bx + eU)) * (1 + signBit (by_ + eV))) := by
      have s00 : signBit (0 * eU + 0 * eV) = 1 := by simp [signBit]
      have s10 : signBit (1 * eU + 0 * eV) = signBit eU := by simp
      have s01 : signBit (0 * eU + 1 * eV) = signBit eV := by simp
      have s11 : signBit (1 * eU + 1 * eV) = signBit eU * signBit eV := by
        simp [signBit_add]
      rw [s00, s10, s01, s11, signBit_add bx by_, signBit_add bx eU, signBit_add by_ eV]
      grind
    change pref * phase * signBit (0 * eU + 0 * eV) +
        signBit bx * (pref * phase * signBit (1 * eU + 0 * eV)) +
        signBit by_ * (pref * phase * signBit (0 * eU + 1 * eV)) +
        signBit (bx + by_) * (pref * phase * signBit (1 * eU + 1 * eV)) = _
    rw [hfact]
    unfold Fmode
    dsimp only
    let dC := (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq)) % 2
    have h_eU : (bx + eU) % 2 = (dC + (bx + ay + aq % 2) % 2) % 2 := by dsimp only [eU, dC]; omega
    have h_eV : (by_ + eV) % 2 = (dC + (by_ + ax + ap % 2) % 2) % 2 := by dsimp only [eV, dC]; omega
    have hsbU : signBit (bx + eU) = if dC = (bx + ay + aq % 2) % 2 then 1 else -1 := by
      simp only [signBit, h_eU]; dsimp only [dC]; split <;> split <;> omega
    have hsbV : signBit (by_ + eV) = if dC = (by_ + ax + ap % 2) % 2 then 1 else -1 := by
      simp only [signBit, h_eV]; dsimp only [dC]; split <;> split <;> omega
    rw [hsbU, hsbV]
    by_cases hcompat : (bx + ay + aq % 2) % 2 = (by_ + ax + ap % 2) % 2
    · simp only [hcompat, ↓reduceIte]
      by_cases hhit : dC = (by_ + ax + ap % 2) % 2
      · simp only [hhit, ↓reduceIte]
        change pref * phase * ((1 + 1) * (1 + 1)) =
          4 * signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) *
          (chi r ay u0 * chi r ax v0 * (if dC = (by_ + ax + ap % 2) % 2 then phase else 0))
        simp only [hhit, ↓reduceIte]
        dsimp only [pref]; grind
      · simp only [hhit, ↓reduceIte]
        change pref * phase * ((1 + -1) * (1 + -1)) =
          4 * signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) *
          (chi r ay u0 * chi r ax v0 * (if dC = (by_ + ax + ap % 2) % 2 then phase else 0))
        simp only [hhit, ↓reduceIte]; grind
    · simp only [hcompat, ↓reduceIte]
      have hne : ¬ (dC = (bx + ay + aq % 2) % 2 ∧ dC = (by_ + ax + ap % 2) % 2) := by
        rintro ⟨h1, h2⟩; exact hcompat (h1.symm.trans h2)
      by_cases h1 : dC = (bx + ay + aq % 2) % 2
      · by_cases h2 : dC = (by_ + ax + ap % 2) % 2
        · exact absurd ⟨h1, h2⟩ hne
        · simp only [h1, ↓reduceIte]; grind
      · simp only [h1, ↓reduceIte]; grind
  -- Now evaluate the inner sum for each (bx, by_) < 2!
  have hblock : ∀ bx by_, bx < 2 → by_ < 2 →
      sumInt R (fun bu0 => sumInt R (fun bv0 => wht2D (r + 1) D (bu0 + R * bx) (bv0 + R * by_) ^ 4)) =
      if (bx + ay + aq % 2) % 2 = (by_ + ax + ap % 2) % 2 then
        256 * sumInt R (fun bu0 => sumInt R (fun bv0 =>
          Wmode k ap aq ((ax + ay) % 2) ((bx + ay + aq % 2) % 2) bu0 bv0 ^ 4))
      else 0 := by
    intro bx by_ hbx hby
    by_cases hcompat : (bx + ay + aq % 2) % 2 = (by_ + ax + ap % 2) % 2
    · simp only [hcompat, ↓reduceIte]
      have hW_eq : ∀ bu0 bv0, bu0 < R → bv0 < R →
          wht2D (r + 1) D (bu0 + R * bx) (bv0 + R * by_) ^ 4 =
          256 * Wmode k ap aq ((ax + ay) % 2) ((by_ + ax + ap % 2) % 2) (bu0 ^^^ ay) (bv0 ^^^ ax) ^ 4 := by
        intro bu0 bv0 hbu0 hbv0
        rw [wht2D_topbit_split r D bu0 bv0 bx by_ hbu0 hbv0]
        rw [wht2D_congr (fun u0 v0 hu0 hv0 => by
              have h := hJ_eval bx by_ u0 v0 hbx hby hu0 hv0
              simp only [hcompat, ↓reduceIte] at h; exact h)]
        rw [wht2D_mul_const, wht2D_modulate]
        show (4 * signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) *
              Wmode k ap aq ((ax + ay) % 2) ((by_ + ax + ap % 2) % 2) (bu0 ^^^ ay) (bv0 ^^^ ax)) ^ 4 = _
        have hsb4 : signBit (ax * (aq % 2) + ay * (ap % 2) + ax * ay) ^ 4 = 1 := signBit_four _
        have hp : ∀ (a b c : Int), (a * b * c) ^ 4 = a ^ 4 * b ^ 4 * c ^ 4 := by
          intro a b c; grind
        rw [hp, hsb4]; grind
      rw [sumInt_congr (fun bu0 hbu0 => sumInt_congr (fun bv0 hbv0 => hW_eq bu0 bv0 hbu0 hbv0))]
      rw [sumInt_congr (fun bu0 _ => sumInt_mul_left R 256 _), sumInt_mul_left]
      congr 1
      have hay_lt : ay < 2 ^ r := by omega
      have hax_lt : ax < 2 ^ r := by omega
      rw [sumInt_xor_reindex r ay hay_lt (fun bu0 => sumInt R (fun bv0 =>
        Wmode k ap aq ((ax + ay) % 2) ((by_ + ax + ap % 2) % 2) bu0 (bv0 ^^^ ax) ^ 4))]
      apply sumInt_congr; intro bu0 _
      exact sumInt_xor_reindex r ax hax_lt (fun bv0 =>
        Wmode k ap aq ((ax + ay) % 2) ((by_ + ax + ap % 2) % 2) bu0 bv0 ^ 4)
    · simp only [hcompat, ↓reduceIte]
      have hzero : ∀ bu0 bv0, bu0 < R → bv0 < R →
          wht2D (r + 1) D (bu0 + R * bx) (bv0 + R * by_) ^ 4 = 0 := by
        intro bu0 bv0 hbu0 hbv0
        rw [wht2D_topbit_split r D bu0 bv0 bx by_ hbu0 hbv0]
        rw [wht2D_congr (fun u0 v0 hu0 hv0 => by
              have h := hJ_eval bx by_ u0 v0 hbx hby hu0 hv0
              simp only [hcompat, ↓reduceIte] at h; exact h)]
        have hw0 : wht2D r (fun _ _ => 0) bu0 bv0 = 0 := by
          unfold wht2D
          have h1 : ∀ u, sumInt (2 ^ r) (fun v => (0 : Int) * chi r bu0 u * chi r bv0 v) = 0 := by
            intro u
            rw [sumInt_congr (g := fun _ => 0) (fun v _ => by simp)]
            simpa using sumInt_const (2 ^ r) 0
          rw [sumInt_congr (fun u _ => h1 u)]
          simpa using sumInt_const (2 ^ r) 0
        rw [hw0]; decide
      rw [sumInt_congr (fun bu0 hbu0 => sumInt_congr (fun bv0 hbv0 => hzero bu0 bv0 hbu0 hbv0))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
  rw [sumInt_congr (fun bx hbx => sumInt_congr (fun by_ hby => hblock bx by_ hbx hby))]
  -- Evaluate the 2×2 sum over (bx, by_) explicitly!
  simp only [sumInt]
  let S0 := sumInt R (fun bu0 => sumInt R (fun bv0 => Wmode k ap aq ((ax + ay) % 2) 0 bu0 bv0 ^ 4))
  let S1 := sumInt R (fun bu0 => sumInt R (fun bv0 => Wmode k ap aq ((ax + ay) % 2) 1 bu0 bv0 ^ 4))
  have hm1 : (ay + aq % 2) % 2 = 0 ∨ (ay + aq % 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hm2 : (ax + ap % 2) % 2 = 0 ∨ (ax + ap % 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hnorm : ∀ a b, (a + b) % 2 = (a + b % 2) % 2 := fun a b => by omega
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;>
    simp only [Nat.zero_add] <;>
    (have ha0 : (ay + aq % 2) % 2 = 0 ∨ (ay + aq % 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one _;
     have hb0 : (ax + ap % 2) % 2 = 0 ∨ (ax + ap % 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one _;
     have h1a : (1 + ay + aq % 2) % 2 = (1 + (ay + aq % 2) % 2) % 2 := by omega;
     have h1b : (1 + ax + ap % 2) % 2 = (1 + (ax + ap % 2) % 2) % 2 := by omega;
     rw [h1a, h1b, h1, h2]; simp; grind)

/-- **UNCONDITIONAL THEOREM A (`pauli4Sum_eq_512_T4_total`, ALL `k ≥ 4`)**:
    For EVERY column `k ≥ 4`, the raw `2*(k-1)`-variable Pauli-4 sum of `multColFn k k` equals
    EXACTLY `512 * T4_total k`! -/
theorem pauli4Sum_eq_512_T4_total (k : Nat) (hk : k ≥ 4) :
    pauli4Sum (2 * (k - 1)) (multColFn k k) = 512 * T4_total k := by
  let r := k - 2
  let R := 2 ^ r
  have hr1 : k - 1 = r + 1 := by omega
  have h2R : 2 ^ (k - 1) = 2 * R := by
    rw [hr1, Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (2 * (k - 1)) = 2 ^ (k - 1) * 2 ^ (k - 1) := by
    rw [Nat.two_mul, Nat.pow_add]
  unfold pauli4Sum
  -- Split a = au + 2^(k-1)*av and b = bu + 2^(k-1)*bv!
  have hpack : ∀ au av bu bv, au < 2 ^ (k - 1) → bu < 2 ^ (k - 1) →
      wht (2 * (k - 1)) (fun x => signBit (multColFn k k x) * signBit (multColFn k k (x ^^^ (au + 2 ^ (k - 1) * av))))
        (bu + 2 ^ (k - 1) * bv) =
      wht2D (k - 1) (fun u v => signBit (multBit k u v) * signBit (multBit k (u ^^^ au) (v ^^^ av))) bu bv := by
    intro au av bu bv hau hbu
    rw [wht2D_eq_wht (k - 1) _ bu bv hbu]
    unfold wht pack2D multColFn
    apply sumInt_congr; intro x hx
    congr 1
    have hxm : x % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hx_eq : x = x % 2 ^ (k - 1) + 2 ^ (k - 1) * (x / 2 ^ (k - 1)) := by
      have := Nat.div_add_mod x (2 ^ (k - 1)); omega
    have hxor : x ^^^ (au + 2 ^ (k - 1) * av) =
        (x % 2 ^ (k - 1) ^^^ au) + 2 ^ (k - 1) * (x / 2 ^ (k - 1) ^^^ av) := by
      conv => lhs; arg 1; rw [hx_eq]
      exact xor_add_mul_pow hxm hau
    dsimp only
    rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm hau), add_mul_pow_div (xor_lt_two_pow hxm hau)]
  rw [hpow2, sumInt_mul_split, sumInt_swap]
  have hinner_b : ∀ au av, au < 2 ^ (k - 1) →
      sumInt (2 ^ (k - 1) * 2 ^ (k - 1)) (fun b =>
        wht (2 * (k - 1)) (fun x => signBit (multColFn k k x) *
          signBit (multColFn k k (x ^^^ (au + 2 ^ (k - 1) * av)))) b ^ 4) =
      sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
        wht2D (k - 1) (fun u v => signBit (multBit k u v) *
          signBit (multBit k (u ^^^ au) (v ^^^ av))) bu bv ^ 4)) := by
    intro au av hau
    rw [sumInt_mul_split, sumInt_swap]
    have h1 : sumInt (2 ^ (k - 1)) (fun bu => sumInt (2 ^ (k - 1)) (fun bv =>
        wht (2 * (k - 1)) (fun x => signBit (multColFn k k x) *
          signBit (multColFn k k (x ^^^ (au + 2 ^ (k - 1) * av)))) (bu + 2 ^ (k - 1) * bv) ^ 4)) =
        sumInt (2 ^ (k - 1)) (fun bu => sumInt (2 ^ (k - 1)) (fun bv =>
          wht2D (k - 1) (fun u v => signBit (multBit k u v) *
            signBit (multBit k (u ^^^ au) (v ^^^ av))) bu bv ^ 4)) := by
      apply sumInt_congr; intro bu hbu
      apply sumInt_congr; intro bv _
      rw [hpack au av bu bv hau hbu]
    rw [h1, h2R]
  rw [sumInt_congr (fun au hau => sumInt_congr (fun av _ => hinner_b au av hau))]
  -- Now split au = ap + R*ax and av = aq + R*ay (ap, aq < R; ax, ay < 2)!
  rw [h2R]
  have hmul : 2 * R = R * 2 := Nat.mul_comm 2 R
  have hre_au : sumInt (2 * R) (fun au => sumInt (2 * R) (fun av =>
      sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
        wht2D (k - 1) (fun u v => signBit (multBit k u v) *
          signBit (multBit k (u ^^^ au) (v ^^^ av))) bu bv ^ 4)))) =
      sumInt 2 (fun ax => sumInt R (fun ap => sumInt (2 * R) (fun av =>
        sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
          wht2D (k - 1) (fun u v => signBit (multBit k u v) *
            signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ av))) bu bv ^ 4))))) := by
    conv => lhs; arg 1; rw [hmul]
    rw [sumInt_mul_split]
  rw [hre_au]
  have hre_aq : ∀ ax, sumInt R (fun ap => sumInt (2 * R) (fun av =>
      sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
        wht2D (k - 1) (fun u v => signBit (multBit k u v) *
          signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ av))) bu bv ^ 4)))) =
      sumInt 2 (fun ay => sumInt R (fun ap => sumInt R (fun aq =>
        sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
          wht2D (k - 1) (fun u v => signBit (multBit k u v) *
            signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ (aq + R * ay)))) bu bv ^ 4))))) := by
    intro ax
    have hinner_av : ∀ ap, sumInt (2 * R) (fun av =>
        sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
          wht2D (k - 1) (fun u v => signBit (multBit k u v) *
            signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ av))) bu bv ^ 4))) =
        sumInt 2 (fun ay => sumInt R (fun aq =>
          sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
            wht2D (k - 1) (fun u v => signBit (multBit k u v) *
              signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ (aq + R * ay)))) bu bv ^ 4)))) := by
      intro ap; conv => lhs; arg 1; rw [hmul]
      rw [sumInt_mul_split]
    rw [sumInt_congr (fun ap _ => hinner_av ap), sumInt_swap]
  rw [sumInt_congr (fun ax _ => hre_aq ax)]
  -- Apply pauli4_single_ax_ay inside!
  have hsub : ∀ ax ay, ax < 2 → ay < 2 →
      sumInt R (fun ap => sumInt R (fun aq =>
        sumInt (2 * R) (fun bu => sumInt (2 * R) (fun bv =>
          wht2D (k - 1) (fun u v => signBit (multBit k u v) *
            signBit (multBit k (u ^^^ (ap + R * ax)) (v ^^^ (aq + R * ay)))) bu bv ^ 4)))) =
      256 * sumInt R (fun ap => sumInt R (fun aq => sumInt 2 (fun t =>
        sumInt R (fun bu0 => sumInt R (fun bv0 =>
          Wmode k ap aq ((ax + ay) % 2) t bu0 bv0 ^ 4))))) := by
    intro ax ay hax hay
    rw [sumInt_congr (fun ap hap => sumInt_congr (fun aq haq =>
          pauli4_single_ax_ay k ap aq ax ay hk hap haq hax hay))]
    rw [sumInt_congr (fun ap _ => sumInt_mul_left R 256 _), sumInt_mul_left]
  rw [sumInt_congr (fun ax hax => sumInt_congr (fun ay hay => hsub ax ay hax hay))]
  -- Evaluate the 2×2 sum over (ax, ay): (0,0) and (1,1) give sig=0; (0,1) and (1,0) give sig=1!
  unfold T4_total T4_sub
  have hT_split : sumInt R (fun ap => sumInt R (fun aq => sumInt 2 (fun sig => sumInt 2 (fun t =>
      sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq sig t bu bv ^ 4)))))) =
      sumInt R (fun ap => sumInt R (fun aq => sumInt 2 (fun t =>
        sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq 0 t bu bv ^ 4))))) +
      sumInt R (fun ap => sumInt R (fun aq => sumInt 2 (fun t =>
        sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq 1 t bu bv ^ 4))))) := by
    rw [← sumInt_add]
    apply sumInt_congr; intro ap _
    rw [← sumInt_add]
    apply sumInt_congr; intro aq _
    simp [sumInt]
  change sumInt 2 (fun ax => sumInt 2 (fun ay => 256 * sumInt R (fun ap => sumInt R (fun aq =>
    sumInt 2 (fun t => sumInt R (fun bu0 => sumInt R (fun bv0 =>
      Wmode k ap aq ((ax + ay) % 2) t bu0 bv0 ^ 4))))))) =
    512 * sumInt R (fun ap => sumInt R (fun aq => sumInt 2 (fun sig => sumInt 2 (fun t =>
      sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq sig t bu bv ^ 4))))))
  rw [hT_split]
  simp only [sumInt]
  have hs00 : (0 + 0) % 2 = 0 := rfl
  have hs01 : (0 + 1) % 2 = 1 := rfl
  rw [hs00, hs01]
  omega

-- ============================================================================
-- SECTION 6: UNCONDITIONAL THEOREM C (EXACT D_4 ORBIT COLLAPSE, ALL k ≥ 4!)
-- ============================================================================

/-- Pointwise `Fmode` transformation under `ap ↦ ap ^^^ (R - 1)` (flips `sig ↦ 1 - sig` + linear phase `v % 2`!). -/
theorem Fmode_comp_ap (k ap aq sig t u v : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (hu : u < 2 ^ (k - 2)) (hsig : sig < 2) :
    let R := 2 ^ (k - 2)
    Fmode k (ap ^^^ (R - 1)) aq sig t u v =
    signBit (aq % 2) * chi (k - 2) 1 v * Fmode k ap aq (1 - sig) t u v := by
  dsimp only
  let R := 2 ^ (k - 2)
  have hR1 : R - 1 < R := by have := Nat.two_pow_pos (k - 2); omega
  have huap : u ^^^ ap < R := xor_lt_two_pow hu hap
  have hassoc : u ^^^ (ap ^^^ (R - 1)) = (u ^^^ ap) ^^^ (R - 1) := (Nat.xor_assoc u ap (R - 1)).symm
  have hcomp := multBit_complement_left k (u ^^^ ap) (v ^^^ aq) hk huap
  unfold Fmode
  dsimp only
  rw [hassoc, hcomp.1, hcomp.2]
  rw [chi_bit0 (k - 2) 1 v (by omega) (by decide)]
  by_cases hc : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 = t
  · simp only [hc, ↓reduceIte]
    rw [← signBit_add, ← signBit_add]
    have hvmod : (v ^^^ aq) % 2 = (v % 2 + aq % 2) % 2 := by
      have h0 := Nat.testBit_xor v aq 0
      simp only [Nat.testBit_zero] at h0
      have h1 : (v ^^^ aq) % 2 = 0 ∨ (v ^^^ aq) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : v % 2 = 0 ∨ v % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h3 : aq % 2 = 0 ∨ aq % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
    rw [hvmod]
    apply signBit_eq_of_mod2
    have hs : sig = 0 ∨ sig = 1 := by omega
    rcases hs with hs | hs <;> subst hs
    · simp only [Nat.zero_mul, Nat.add_zero]; omega
    · simp only [Nat.one_mul]; omega
  · simp [hc]

/-- Exact `Wmode` transformation under `ap ↦ ap ^^^ (R - 1)`! -/
theorem Wmode_comp_ap (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (hsig : sig < 2) :
    let R := 2 ^ (k - 2)
    Wmode k (ap ^^^ (R - 1)) aq sig t bu bv =
    signBit (aq % 2) * Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) := by
  dsimp only
  unfold Wmode
  rw [wht2D_congr (fun u v hu _ => Fmode_comp_ap k ap aq sig t u v hk hap hu hsig)]
  have hre : wht2D (k - 2) (fun u v => signBit (aq % 2) * chi (k - 2) 1 v * Fmode k ap aq (1 - sig) t u v) bu bv =
      signBit (aq % 2) * wht2D (k - 2) (fun u v => chi (k - 2) 0 u * chi (k - 2) 1 v * Fmode k ap aq (1 - sig) t u v) bu bv := by
    rw [← wht2D_mul_const]
    apply wht2D_congr; intro u v _ _
    rw [chi_zero_left, Int.one_mul, Int.mul_assoc]
  rw [hre, wht2D_modulate]
  simp

/-- Exact `Wmode` swap symmetry: `Wmode k aq ap sig t bu bv = Wmode k ap aq sig t bv bu`! -/
theorem Wmode_swap (k ap aq sig t bu bv : Nat) :
    Wmode k aq ap sig t bu bv = Wmode k ap aq sig t bv bu := by
  unfold Wmode
  rw [← wht2D_swap]
  apply wht2D_congr; intro u v _ _
  unfold Fmode
  simp only [multBit_symm (k - 1) v u, multBit_symm (k - 1) (v ^^^ aq) (u ^^^ ap),
             multBit_symm k v u, multBit_symm k (v ^^^ aq) (u ^^^ ap)]

/-- `T4_sub` invariance under `ap ↦ ap ^^^ (R - 1)`, `aq ↦ aq ^^^ (R - 1)`, and `(ap, aq) ↦ (aq, ap)`! -/
theorem T4_sub_swap (k ap aq : Nat) : T4_sub k aq ap = T4_sub k ap aq := by
  unfold T4_sub
  apply sumInt_congr; intro sig _
  apply sumInt_congr; intro t _
  rw [sumInt_swap]
  apply sumInt_congr; intro bu _
  apply sumInt_congr; intro bv _
  rw [Wmode_swap]

theorem T4_sub_comp_ap (k ap aq : Nat) (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2)) :
    T4_sub k (ap ^^^ (2 ^ (k - 2) - 1)) aq = T4_sub k ap aq := by
  unfold T4_sub
  let R := 2 ^ (k - 2)
  have h1lt : 1 < R := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hinner : ∀ sig t, sig < 2 →
      sumInt R (fun bu => sumInt R (fun bv => Wmode k (ap ^^^ (R - 1)) aq sig t bu bv ^ 4)) =
      sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq (1 - sig) t bu bv ^ 4)) := by
    intro sig t hsig
    apply sumInt_congr; intro bu _
    rw [← sumInt_xor_reindex (k - 2) 1 h1lt (fun bv => Wmode k ap aq (1 - sig) t bu bv ^ 4)]
    apply sumInt_congr; intro bv _
    rw [Wmode_comp_ap k ap aq sig t bu bv hk hap hsig]
    have h4 : (signBit (aq % 2) * Wmode k ap aq (1 - sig) t bu (bv ^^^ 1)) ^ 4 =
        signBit (aq % 2) ^ 4 * Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) ^ 4 := by grind
    rw [h4, signBit_four, Int.one_mul]
  rw [sumInt_congr (fun sig hsig => sumInt_congr (fun t _ => hinner sig t hsig))]
  dsimp only [R]; simp [sumInt]; omega

theorem T4_sub_comp_aq (k ap aq : Nat) (hk : k ≥ 4) (haq : aq < 2 ^ (k - 2)) :
    T4_sub k ap (aq ^^^ (2 ^ (k - 2) - 1)) = T4_sub k ap aq := by
  rw [T4_sub_swap, T4_sub_comp_ap k aq ap hk haq, T4_sub_swap]

/-- **UNCONDITIONAL THEOREM C (`T4_total_D4_collapse`, ALL `k ≥ 4`)**:
    For EVERY `k ≥ 4` (`H = 2^(k-3)`), `T4_total k` collapses via exact $D_4$ symmetries into:
      `T4_total k = 4 * ∑_{d < H} T4_sub k d d + 8 * ∑_{ap < H} ∑_{aq < H} (if ap < aq then T4_sub k ap aq else 0)`! -/
theorem T4_total_D4_collapse (k : Nat) (hk : k ≥ 4) :
    let H := 2 ^ (k - 3)
    T4_total k =
      4 * sumInt H (fun d => T4_sub k d d) +
      8 * sumInt H (fun ap => sumInt H (fun aq => if ap < aq then T4_sub k ap aq else 0)) := by
  dsimp only
  let H := 2 ^ (k - 3)
  let R := 2 ^ (k - 2)
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  -- Fold R = 2*H via ap <-> R - 1 - ap (which equals ap ^^^ (R - 1)) on BOTH ap and aq!
  have hfold_half : ∀ f : Nat → Int, (∀ x, x < H → f (R - 1 - x) = f x) →
      sumInt R f = 2 * sumInt H f := by
    intro f hf
    rw [hR2H, sumInt_double]
    have hrev : sumInt H (fun i => f (H + i)) = sumInt H (fun i => f (H - 1 - i)) := by
      apply sumInt_congr; intro i hi
      have hsub : R - 1 - (H - 1 - i) = H + i := by omega
      rw [← hsub, hf (H - 1 - i) (by omega)]
    have hrev2 : sumInt H (fun i => f (H - 1 - i)) = sumInt H f := by
      exact (sumInt_bij' (fun i => H - 1 - i) (fun i => H - 1 - i)
        (fun i hi => by omega) (fun j hj => by omega)
        (fun j hj => by omega) (fun i hi => by omega)
        (fun i _ => rfl)).symm
    rw [sumInt_add, hrev, hrev2]; omega
  unfold T4_total
  rw [hfold_half (fun ap => sumInt R (fun aq => T4_sub k ap aq)) (fun ap hap => by
        have hapR : ap < R := by omega
        rw [← xor_pow_sub_one_eq_sub hapR]
        apply sumInt_congr; intro aq _
        exact T4_sub_comp_ap k ap aq hk hapR)]
  have hinner_aq : ∀ ap, sumInt R (fun aq => T4_sub k ap aq) = 2 * sumInt H (fun aq => T4_sub k ap aq) := by
    intro ap
    exact hfold_half (fun aq => T4_sub k ap aq) (fun aq haq => by
      have haqR : aq < R := by omega
      rw [← xor_pow_sub_one_eq_sub haqR]
      exact T4_sub_comp_aq k ap aq hk haqR)
  rw [sumInt_congr (fun ap _ => hinner_aq ap), sumInt_mul_left]
  -- Now split ∑_{ap < H} ∑_{aq < H} T4_sub k ap aq into diag + 2 * upper-triangle!
  have htri : sumInt H (fun ap => sumInt H (fun aq => T4_sub k ap aq)) =
      sumInt H (fun d => T4_sub k d d) +
      2 * sumInt H (fun ap => sumInt H (fun aq => if ap < aq then T4_sub k ap aq else 0)) := by
    have hdiag : sumInt H (fun d => T4_sub k d d) =
        sumInt H (fun ap => sumInt H (fun aq => if ap = aq then T4_sub k ap aq else 0)) := by
      apply sumInt_congr; intro ap hap
      rw [← sumInt_single H ap hap (T4_sub k ap ap)]
      apply sumInt_congr; intro aq _
      by_cases h : aq = ap
      · subst h; simp
      · have hne : ap ≠ aq := Ne.symm h
        simp [h, hne]
    have hlow : sumInt H (fun ap => sumInt H (fun aq => if aq < ap then T4_sub k ap aq else 0)) =
        sumInt H (fun ap => sumInt H (fun aq => if ap < aq then T4_sub k ap aq else 0)) := by
      rw [sumInt_swap]
      apply sumInt_congr; intro ap _
      apply sumInt_congr; intro aq _
      rw [T4_sub_swap]
    have htot : sumInt H (fun ap => sumInt H (fun aq => T4_sub k ap aq)) =
        sumInt H (fun ap => sumInt H (fun aq => if ap = aq then T4_sub k ap aq else 0)) +
        sumInt H (fun ap => sumInt H (fun aq => if ap < aq then T4_sub k ap aq else 0)) +
        sumInt H (fun ap => sumInt H (fun aq => if aq < ap then T4_sub k ap aq else 0)) := by
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro ap _
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro aq _
      by_cases h1 : ap = aq
      · subst h1; simp
      · by_cases h2 : ap < aq
        · have h3 : ¬ (aq < ap) := by omega
          simp [h1, h2, h3]
        · have h3 : aq < ap := by omega
          simp [h1, h2, h3]
    rw [htot, ← hdiag, hlow]; omega
  rw [htri]; dsimp only [H]; omega

-- ============================================================================
-- SECTION 7: EXACT G_8 CHARACTER SYMMETRIES OF `Fmode` ON `[0, 2^(k-2))^2`
-- ============================================================================

/-- Spatial complement `u ↦ u ^^^ (R - 1)` acts on `Fmode k ap aq sig t` as pure sign `(-1)^(t + aq % 2)`! -/
theorem Fmode_symm_ubar (k ap aq sig t u v : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (hu : u < 2 ^ (k - 2)) (_ht : t < 2) :
    let R := 2 ^ (k - 2)
    Fmode k ap aq sig t (u ^^^ (R - 1)) v = signBit (t + aq % 2) * Fmode k ap aq sig t u v := by
  dsimp only
  let R := 2 ^ (k - 2)
  have hR1 : R - 1 < R := by have := Nat.two_pow_pos (k - 2); omega
  have huap : u ^^^ ap < R := xor_lt_two_pow hu hap
  have hassoc : (u ^^^ (R - 1)) ^^^ ap = (u ^^^ ap) ^^^ (R - 1) := by
    rw [Nat.xor_assoc, Nat.xor_comm (R - 1) ap, ← Nat.xor_assoc]
  have hc0 := multBit_complement_left k u v hk hu
  have hc1 := multBit_complement_left k (u ^^^ ap) (v ^^^ aq) hk huap
  unfold Fmode
  dsimp only
  rw [hassoc, hc0.1, hc0.2, hc1.1, hc1.2]
  by_cases hcond : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 = t
  · simp only [hcond, ↓reduceIte]
    rw [← signBit_add]
    have hvmod : (v ^^^ aq) % 2 = (v % 2 + aq % 2) % 2 := by
      have h0 := Nat.testBit_xor v aq 0
      simp only [Nat.testBit_zero] at h0
      have h1 : (v ^^^ aq) % 2 = 0 ∨ (v ^^^ aq) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : v % 2 = 0 ∨ v % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h3 : aq % 2 = 0 ∨ aq % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp_all
    rw [hvmod]
    apply signBit_eq_of_mod2
    omega
  · simp [hcond]

/-- Spatial complement `v ↦ v ^^^ (R - 1)` acts on `Fmode k ap aq sig t` as pure sign `(-1)^(t + ap % 2)`! -/
theorem Fmode_symm_vbar (k ap aq sig t u v : Nat) (hk : k ≥ 4)
    (haq : aq < 2 ^ (k - 2)) (hv : v < 2 ^ (k - 2)) (ht : t < 2) :
    let R := 2 ^ (k - 2)
    Fmode k ap aq sig t u (v ^^^ (R - 1)) = signBit (t + ap % 2) * Fmode k ap aq sig t u v := by
  dsimp only
  have hswap : ∀ x y, Fmode k ap aq sig t x y = Fmode k aq ap sig t y x := by
    intro x y; unfold Fmode
    simp only [multBit_symm (k - 1) x y, multBit_symm (k - 1) (x ^^^ ap) (y ^^^ aq),
               multBit_symm k x y, multBit_symm k (x ^^^ ap) (y ^^^ aq)]
  rw [hswap u (v ^^^ (2 ^ (k - 2) - 1)), hswap u v]
  exact Fmode_symm_ubar k aq ap sig t v u hk haq hv ht

/-- Spatial shift `(u, v) ↦ (u ^^^ ap, v ^^^ aq)` acts on `Fmode k ap aq sig t` as pure sign `(-1)^(sig * t)`! -/
theorem Fmode_symm_shift (k ap aq sig t u v : Nat) (_ht : t < 2) :
    Fmode k ap aq sig t (u ^^^ ap) (v ^^^ aq) = signBit (sig * t) * Fmode k ap aq sig t u v := by
  unfold Fmode
  dsimp only
  rw [xor_cancel_right, xor_cancel_right]
  have hcomm : (multBit (k - 1) (u ^^^ ap) (v ^^^ aq) + multBit (k - 1) u v) % 2 =
      (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 := by omega
  rw [hcomm]
  by_cases hcond : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ ap) (v ^^^ aq)) % 2 = t
  · simp only [hcond, ↓reduceIte]
    rw [← signBit_add]
    apply signBit_eq_of_mod2
    have hsig : sig % 2 = 0 ∨ sig % 2 = 1 := Nat.mod_two_eq_zero_or_one sig
    rcases hsig with hs | hs
    · have h1 : sig * multBit (k - 1) u v % 2 = 0 := by rw [Nat.mul_mod, hs]; simp
      have h2 : sig * multBit (k - 1) (u ^^^ ap) (v ^^^ aq) % 2 = 0 := by rw [Nat.mul_mod, hs]; simp
      have h3 : sig * t % 2 = 0 := by rw [Nat.mul_mod, hs]; simp
      omega
    · have h1 : sig * multBit (k - 1) u v % 2 = multBit (k - 1) u v % 2 := by rw [Nat.mul_mod, hs]; simp
      have h2 : sig * multBit (k - 1) (u ^^^ ap) (v ^^^ aq) % 2 = multBit (k - 1) (u ^^^ ap) (v ^^^ aq) % 2 := by
        rw [Nat.mul_mod, hs]; simp
      have h3 : sig * t % 2 = t % 2 := by rw [Nat.mul_mod, hs]; simp
      omega
  · simp [hcond]

end MultiplicationMagic

