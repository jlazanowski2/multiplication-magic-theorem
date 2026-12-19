/-
  MultiplicationMagic/LemmaStar.lean
  COMPLETE ZERO-SORRY UNIVERSAL PROOF OF GENERALIZED LEMMA * IN PURE LEAN 4:

  For EVERY r >= 4 (N = 2^r >= 16) and EVERY integer function f : Nat -> Int,
  let g(x) = 1 - 2 * f(x) (arbitrary odd-valued integer function) and F_1 = sum_{x < N} f(x).
  Then:
    [1] If F_1 is EVEN:  8 * 2^r ∣ ∑_{b < 2^r} (wht r g b / 2)^4.
    [2] If F_1 is ODD:   8 * 2^r ∣ ∑_{b < 2^r} ((wht r g b / 2)^2 - 1)^2.

  Specializing to f(x) ∈ {0, 1} yields Pure +-1 Lemma *.
  Zero Mathlib dependencies, zero `sorry`, zero `native_decide`!
-/
import MultiplicationMagic.Basic

namespace MultiplicationMagic

/-- Helper: XOR of two numbers `< 2^r` stays `< 2^r`. -/
theorem xor_lt_two_pow {r x y : Nat} (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    x ^^^ y < 2 ^ r := Nat.xor_lt_two_pow hx hy

/-- Helper: XOR involution `(x ^^^ y) ^^^ y = x`. -/
theorem xor_cancel_right (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_xor]

/-- Helper: `x ^^^ y = 0 ↔ x = y`. -/
theorem xor_eq_zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have h0 : (x ^^^ y).testBit i = false := by simp [h]
    rw [Nat.testBit_xor] at h0
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · intro h; subst h; simp

/-- Helper: Reindexing a `sumInt (2^r)` by XOR with any `c < 2^r`. -/
theorem sumInt_xor_reindex (r c : Nat) (hc : c < 2 ^ r) (f : Nat → Int) :
    sumInt (2 ^ r) (fun x => f (x ^^^ c)) = sumInt (2 ^ r) f := by
  induction r generalizing c f with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp [sumInt]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumInt_even_odd, sumInt_even_odd]
    have hcdiv : c / 2 < 2 ^ m := by rw [Nat.pow_succ] at hc; omega
    have hdiv_even : ∀ i, (2 * i) ^^^ c = 2 * (i ^^^ (c / 2)) + (c % 2) := by
      intro i
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero =>
        simp only [Nat.testBit_zero]
        have h1 : (2 * i) % 2 = 0 := by omega
        have h0 := Nat.testBit_xor (2 * i) c 0
        simp only [Nat.testBit_zero, h1] at h0
        have hc2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
        rcases hc2 with hc2 | hc2 <;> simp [hc2] <;> omega
      | succ k =>
        have hdiv2 : ∀ n, n.testBit (k + 1) = (n / 2).testBit k := by
          intro n
          have h1 : n / 2 = n / 2 ^ 1 := by simp
          rw [h1, Nat.testBit_div_two_pow, Nat.add_comm]
        rw [Nat.testBit_xor, hdiv2, hdiv2, hdiv2]
        have h1 : (2 * i) / 2 = i := by omega
        have h2 : (2 * (i ^^^ c / 2) + c % 2) / 2 = i ^^^ (c / 2) := by omega
        rw [h1, h2, Nat.testBit_xor]
    have hdiv_odd : ∀ i, (2 * i + 1) ^^^ c = 2 * (i ^^^ (c / 2)) + (1 - c % 2) := by
      intro i
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero =>
        simp only [Nat.testBit_zero]
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have hc2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
        rcases hc2 with hc2 | hc2 <;> simp [hc2] <;> omega
      | succ k =>
        have hdiv2 : ∀ n, n.testBit (k + 1) = (n / 2).testBit k := by
          intro n
          have h1 : n / 2 = n / 2 ^ 1 := by simp
          rw [h1, Nat.testBit_div_two_pow, Nat.add_comm]
        rw [Nat.testBit_xor, hdiv2, hdiv2, hdiv2]
        have h1 : (2 * i + 1) / 2 = i := by omega
        have h2 : (2 * (i ^^^ c / 2) + (1 - c % 2)) / 2 = i ^^^ (c / 2) := by omega
        rw [h1, h2, Nat.testBit_xor]
    have hstep : ∀ i, f ((2 * i) ^^^ c) + f ((2 * i + 1) ^^^ c) =
        f (2 * (i ^^^ (c / 2))) + f (2 * (i ^^^ (c / 2)) + 1) := by
      intro i
      rw [hdiv_even i, hdiv_odd i]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
      rcases hc2 with hc2 | hc2 <;> simp [hc2] <;> omega
    rw [sumInt_congr (fun i _ => hstep i)]
    exact ih (c / 2) hcdiv (fun j => f (2 * j) + f (2 * j + 1))

/-- Exact Parseval 2nd-moment identity: `∑_b (wht r f b)^2 = 2^r * ∑_x (f x)^2`. -/
theorem sum_wht_sq (r : Nat) (f : Nat → Int) :
    sumInt (2 ^ r) (fun b => wht r f b * wht r f b) =
    (2 ^ r : Int) * sumInt (2 ^ r) (fun x => f x * f x) := by
  have hexp : ∀ b, wht r f b * wht r f b =
      sumInt (2 ^ r) (fun x => sumInt (2 ^ r) (fun y => (f x * f y) * chi r b (x ^^^ y))) := by
    intro b
    unfold wht
    rw [← sumInt_mul_right]
    apply sumInt_congr
    intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro y _
    rw [chi_xor_right]
    have hcomm : f x * chi r b x * (f y * chi r b y) = f x * f y * (chi r b x * chi r b y) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc (chi r b x), Int.mul_comm (chi r b x) (f y), Int.mul_assoc]
    exact hcomm
  rw [sumInt_congr (fun b _ => hexp b)]
  rw [sumInt_swap]
  have hinner : ∀ x, x < 2 ^ r →
      sumInt (2 ^ r) (fun b => sumInt (2 ^ r) (fun y => f x * f y * chi r b (x ^^^ y))) =
      (2 ^ r : Int) * (f x * f x) := by
    intro x hx
    rw [sumInt_swap]
    have hy_eval : ∀ y, y < 2 ^ r →
        sumInt (2 ^ r) (fun b => f x * f y * chi r b (x ^^^ y)) =
        if y = x then (2 ^ r : Int) * (f x * f x) else 0 := by
      intro y hy
      rw [sumInt_mul_left, sumInt_chi_orthog r (x ^^^ y) (xor_lt_two_pow hx hy)]
      by_cases hyx : y = x
      · subst hyx; simp [Int.mul_comm]
      · have hne : x ^^^ y ≠ 0 := by intro h0; exact hyx ((xor_eq_zero_iff x y).mp h0).symm
        simp [hyx, hne]
    rw [sumInt_congr hy_eval, sumInt_single (2 ^ r) x hx]
  rw [sumInt_congr hinner, sumInt_mul_left]

/-- Exact 4th-moment convolution identity:
    `∑_b (wht r f b)^4 = 2^r * ∑_{x1, x2, x3} f(x1) f(x2) f(x3) f(x1 ^^^ x2 ^^^ x3)`. -/
theorem sum_wht_fourth (r : Nat) (f : Nat → Int) :
    sumInt (2 ^ r) (fun b => wht r f b ^ 4) =
    (2 ^ r : Int) * sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x2 => sumInt (2 ^ r) (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) := by
  have hexp : ∀ b, wht r f b ^ 4 =
      sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x2 => sumInt (2 ^ r) (fun x3 =>
        sumInt (2 ^ r) (fun x4 => f x1 * f x2 * f x3 * f x4 * chi r b (x1 ^^^ x2 ^^^ x3 ^^^ x4))))) := by
    intro b
    let W := wht r f b
    have hp4 : wht r f b ^ 4 = W * (W * (W * W)) := by
      show W ^ 4 = W * (W * (W * W)); grind
    rw [hp4]
    have hstep1 : W * (W * (W * W)) = sumInt (2 ^ r) (fun x1 => (f x1 * chi r b x1) * (W * (W * W))) := by
      show (sumInt (2 ^ r) (fun x1 => f x1 * chi r b x1)) * (W * (W * W)) = _
      exact (sumInt_mul_right (2 ^ r) (fun x1 => f x1 * chi r b x1) (W * (W * W))).symm
    rw [hstep1]
    apply sumInt_congr; intro x1 _
    have hstep2 : (f x1 * chi r b x1) * (W * (W * W)) =
        sumInt (2 ^ r) (fun x2 => (f x1 * chi r b x1 * (f x2 * chi r b x2)) * (W * W)) := by
      have h1 : W * (W * W) = sumInt (2 ^ r) (fun x2 => (f x2 * chi r b x2) * (W * W)) := by
        show (sumInt (2 ^ r) (fun x2 => f x2 * chi r b x2)) * (W * W) = _
        exact (sumInt_mul_right (2 ^ r) (fun x2 => f x2 * chi r b x2) (W * W)).symm
      rw [h1, ← sumInt_mul_left]
      apply sumInt_congr; intro x2 _; ac_rfl
    rw [hstep2]
    apply sumInt_congr; intro x2 _
    have hstep3 : (f x1 * chi r b x1 * (f x2 * chi r b x2)) * (W * W) =
        sumInt (2 ^ r) (fun x3 => (f x1 * chi r b x1 * (f x2 * chi r b x2) * (f x3 * chi r b x3)) * W) := by
      have h1 : W * W = sumInt (2 ^ r) (fun x3 => (f x3 * chi r b x3) * W) := by
        show (sumInt (2 ^ r) (fun x3 => f x3 * chi r b x3)) * W = _
        exact (sumInt_mul_right (2 ^ r) (fun x3 => f x3 * chi r b x3) W).symm
      rw [h1, ← sumInt_mul_left]
      apply sumInt_congr; intro x3 _; ac_rfl
    rw [hstep3]
    apply sumInt_congr; intro x3 _
    have hstep4 : (f x1 * chi r b x1 * (f x2 * chi r b x2) * (f x3 * chi r b x3)) * W =
        sumInt (2 ^ r) (fun x4 => (f x1 * chi r b x1 * (f x2 * chi r b x2) * (f x3 * chi r b x3)) * (f x4 * chi r b x4)) := by
      show _ * sumInt (2 ^ r) (fun x4 => f x4 * chi r b x4) = _
      exact (sumInt_mul_left (2 ^ r) _ (fun x4 => f x4 * chi r b x4)).symm
    rw [hstep4]
    apply sumInt_congr; intro x4 _
    rw [chi_xor_right, chi_xor_right, chi_xor_right]
    ac_rfl
  rw [sumInt_congr (fun b _ => hexp b)]
  rw [sumInt_swap]
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro x1 hx1
  rw [sumInt_swap, ← sumInt_mul_left]
  apply sumInt_congr; intro x2 hx2
  rw [sumInt_swap, ← sumInt_mul_left]
  apply sumInt_congr; intro x3 hx3
  rw [sumInt_swap]
  have hx123 : x1 ^^^ x2 ^^^ x3 < 2 ^ r := xor_lt_two_pow (xor_lt_two_pow hx1 hx2) hx3
  have hx4_eval : ∀ x4, x4 < 2 ^ r →
      sumInt (2 ^ r) (fun b => f x1 * f x2 * f x3 * f x4 * chi r b (x1 ^^^ x2 ^^^ x3 ^^^ x4)) =
      if x4 = x1 ^^^ x2 ^^^ x3 then (2 ^ r : Int) * (f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)) else 0 := by
    intro x4 hx4
    rw [sumInt_mul_left, sumInt_chi_orthog r (x1 ^^^ x2 ^^^ x3 ^^^ x4) (xor_lt_two_pow hx123 hx4)]
    by_cases heq : x4 = x1 ^^^ x2 ^^^ x3
    · subst heq; simp [Int.mul_comm]
    · have hne : x1 ^^^ x2 ^^^ x3 ^^^ x4 ≠ 0 := by
        intro h0; exact heq ((xor_eq_zero_iff _ _).mp h0).symm
      simp [heq, hne]
  rw [sumInt_congr hx4_eval, sumInt_single (2 ^ r) (x1 ^^^ x2 ^^^ x3) hx123]

/-- Pairwise-distinct indicator for XOR-0 4-tuples `(x1, x2, x3, x1^^^x2^^^x3)`. -/
def dist4Term (f : Nat → Int) (x1 x2 x3 : Nat) : Int :=
  if x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 then
    f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)
  else 0

/-- Helper: `dist4Term` is invariant under `(x1, x2, x3) ↦ (x2, x1, x3)`. -/
theorem dist4Term_swap12 (f : Nat → Int) (x1 x2 x3 : Nat) :
    dist4Term f x2 x1 x3 = dist4Term f x1 x2 x3 := by
  unfold dist4Term
  by_cases h : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3
  · have hx : x2 ^^^ x1 ^^^ x3 = x1 ^^^ x2 ^^^ x3 := by rw [Nat.xor_comm x2 x1]
    grind
  · grind

/-- Helper: `dist4Term` is invariant under `(x1, x2, x3) ↦ (x1, x3, x2)`. -/
theorem dist4Term_swap23 (f : Nat → Int) (x1 x2 x3 : Nat) :
    dist4Term f x1 x3 x2 = dist4Term f x1 x2 x3 := by
  unfold dist4Term
  by_cases h : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3
  · have hx : x1 ^^^ x3 ^^^ x2 = x1 ^^^ x2 ^^^ x3 := by
      rw [Nat.xor_assoc, Nat.xor_comm x3 x2, ← Nat.xor_assoc]
    grind
  · grind

/-- Helper: `dist4Term` is invariant under `(x1, x2, x3) ↦ (x1^^^x2^^^x3, x2, x3)`. -/
theorem dist4Term_swap14 (f : Nat → Int) (x1 x2 x3 : Nat) :
    dist4Term f (x1 ^^^ x2 ^^^ x3) x2 x3 = dist4Term f x1 x2 x3 := by
  unfold dist4Term
  have h14 : (x1 ^^^ x2 ^^^ x3) ^^^ x2 ^^^ x3 = x1 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
  have hiff : (x1 ^^^ x2 ^^^ x3 ≠ x2 ∧ x1 ^^^ x2 ^^^ x3 ≠ x3 ∧ x2 ≠ x3) ↔
              (x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) := by
    constructor
    · rintro ⟨ha, hb, hc⟩
      refine ⟨?_, ?_, hc⟩
      · intro h12; subst h12
        have h0 : x1 ^^^ x1 ^^^ x3 = x3 := by simp
        exact hb h0
      · intro h13; subst h13
        have h0 : x1 ^^^ x2 ^^^ x1 = x2 := by
          rw [Nat.xor_comm x1 x2, Nat.xor_assoc]; simp
        exact ha h0
    · rintro ⟨ha, hb, hc⟩
      refine ⟨?_, ?_, hc⟩
      · intro h1
        have h2 : x1 ^^^ x3 = 0 := by
          have := congrArg (fun z => z ^^^ x2) h1
          have hL : (x1 ^^^ x2 ^^^ x3) ^^^ x2 = x1 ^^^ x3 := by
            apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
            cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
          simpa [hL] using this
        exact hb ((xor_eq_zero_iff x1 x3).mp h2)
      · intro h1
        have h2 : x1 ^^^ x2 = 0 := by
          have := congrArg (fun z => z ^^^ x3) h1
          simpa [xor_cancel_right] using this
        exact ha ((xor_eq_zero_iff x1 x2).mp h2)
  grind

/-- Key combinatorial lemma: `8` divides the sum of `dist4Term f` over `(x1, x2, x3) ∈ [0, 2^r)^3`!
    Proof: Partition by which of `{x1, x2, x3, x4}` is strictly minimal (4 equal parts by exact
    involutions), and split Case 1 (`x1` minimal) in half by `x2 < x3` vs `x3 < x2` (`4 * 2 = 8`). -/
theorem eight_dvd_sum_dist4 (r : Nat) (f : Nat → Int) :
    (8 : Int) ∣ sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x2 => sumInt (2 ^ r) (fun x3 =>
      dist4Term f x1 x2 x3))) := by
  let N := 2 ^ r
  -- Define the 4 disjoint cases by minimum of {x1, x2, x3, x4 = x1^^^x2^^^x3}
  let c1 (x1 x2 x3 : Nat) : Int :=
    if x1 < x2 ∧ x1 < x3 ∧ x1 < (x1 ^^^ x2 ^^^ x3) then dist4Term f x1 x2 x3 else 0
  let c2 (x1 x2 x3 : Nat) : Int :=
    if x2 < x1 ∧ x2 < x3 ∧ x2 < (x1 ^^^ x2 ^^^ x3) then dist4Term f x1 x2 x3 else 0
  let c3 (x1 x2 x3 : Nat) : Int :=
    if x3 < x1 ∧ x3 < x2 ∧ x3 < (x1 ^^^ x2 ^^^ x3) then dist4Term f x1 x2 x3 else 0
  let c4 (x1 x2 x3 : Nat) : Int :=
    if (x1 ^^^ x2 ^^^ x3) < x1 ∧ (x1 ^^^ x2 ^^^ x3) < x2 ∧ (x1 ^^^ x2 ^^^ x3) < x3 then
      dist4Term f x1 x2 x3 else 0
  have hpart : ∀ x1 x2 x3, dist4Term f x1 x2 x3 =
      c1 x1 x2 x3 + c2 x1 x2 x3 + c3 x1 x2 x3 + c4 x1 x2 x3 := by
    intro x1 x2 x3
    by_cases hd : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3
    · -- All 4 elements x1, x2, x3, x4 are pairwise distinct, so a unique one is strictly smallest!
      have h41 : x1 ^^^ x2 ^^^ x3 ≠ x1 := by
        intro h; have h23 : x2 ^^^ x3 = 0 := by
          have := congrArg (fun z => z ^^^ x1) h
          have hL : (x1 ^^^ x2 ^^^ x3) ^^^ x1 = x2 ^^^ x3 := by
            apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
            cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
          simpa [hL] using this
        exact hd.2.2 ((xor_eq_zero_iff x2 x3).mp h23)
      have h42 : x1 ^^^ x2 ^^^ x3 ≠ x2 := by
        intro h; have h13 : x1 ^^^ x3 = 0 := by
          have := congrArg (fun z => z ^^^ x2) h
          have hL : (x1 ^^^ x2 ^^^ x3) ^^^ x2 = x1 ^^^ x3 := by
            apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
            cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
          simpa [hL] using this
        exact hd.2.1 ((xor_eq_zero_iff x1 x3).mp h13)
      have h43 : x1 ^^^ x2 ^^^ x3 ≠ x3 := by
        intro h; have h12 : x1 ^^^ x2 = 0 := by
          have := congrArg (fun z => z ^^^ x3) h
          simpa [xor_cancel_right] using this
        exact hd.1 ((xor_eq_zero_iff x1 x2).mp h12)
      simp only [c1, c2, c3, c4]
      split <;> split <;> split <;> split <;> omega
    · have h0 : dist4Term f x1 x2 x3 = 0 := by simp [dist4Term, hd]
      simp [c1, c2, c3, c4, h0]
  -- Helper sum notation
  let S (g : Nat → Nat → Nat → Int) : Int :=
    sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 => g x1 x2 x3)))
  have hS_split : S (dist4Term f) = S c1 + S c2 + S c3 + S c4 := by
    simp only [S]
    rw [sumInt_congr (fun x1 _ => sumInt_congr (fun x2 _ => sumInt_congr (fun x3 _ => hpart x1 x2 x3)))]
    simp only [sumInt_add]
  -- Show S c2 = S c1 (swap x1 <-> x2)
  have hS2 : S c2 = S c1 := by
    simp only [S]
    rw [sumInt_swap N N]
    apply sumInt_congr; intro x1 _
    apply sumInt_congr; intro x2 _
    apply sumInt_congr; intro x3 _
    simp only [c1, c2, Nat.xor_comm x2 x1, dist4Term_swap12]
  -- Show S c3 = S c1 (swap x1 <-> x3 via swap23 ∘ swap12 ∘ swap23)
  have hS3 : S c3 = S c1 := by
    simp only [S]
    have hsw1 : ∀ g : Nat → Nat → Nat → Int,
        sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 => g x1 x2 x3))) =
        sumInt N (fun x3 => sumInt N (fun x2 => sumInt N (fun x1 => g x1 x2 x3))) := by
      intro g
      rw [sumInt_congr (fun x1 _ => sumInt_swap N N (g x1))]
      rw [sumInt_swap N N]
      exact sumInt_congr (fun x3 _ => sumInt_swap N N (fun x1 x2 => g x1 x2 x3))
    rw [hsw1 c3]
    apply sumInt_congr; intro x1 _
    apply sumInt_congr; intro x2 _
    apply sumInt_congr; intro x3 _
    have hx : x3 ^^^ x2 ^^^ x1 = x1 ^^^ x2 ^^^ x3 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
    have hd3 : dist4Term f x3 x2 x1 = dist4Term f x1 x2 x3 := by
      rw [dist4Term_swap12 f x2 x3 x1, dist4Term_swap23 f x2 x1 x3, dist4Term_swap12 f x1 x2 x3]
    simp only [c1, c3, hx, hd3]
    by_cases h : x1 < x3 ∧ x1 < x2 ∧ x1 < (x1 ^^^ x2 ^^^ x3)
    · have h' : x1 < x2 ∧ x1 < x3 ∧ x1 < (x1 ^^^ x2 ^^^ x3) := ⟨h.2.1, h.1, h.2.2⟩
      grind
    · have h' : ¬(x1 < x2 ∧ x1 < x3 ∧ x1 < (x1 ^^^ x2 ^^^ x3)) := fun hc => h ⟨hc.2.1, hc.1, hc.2.2⟩
      grind
  -- Show S c4 = S c1 (reindex x1 -> x1 ^^^ (x2 ^^^ x3) for each fixed x2, x3!)
  have hS4 : S c4 = S c1 := by
    simp only [S]
    have hsw1 : ∀ g : Nat → Nat → Nat → Int,
        sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 => g x1 x2 x3))) =
        sumInt N (fun x3 => sumInt N (fun x2 => sumInt N (fun x1 => g x1 x2 x3))) := by
      intro g
      rw [sumInt_congr (fun x1 _ => sumInt_swap N N (g x1))]
      rw [sumInt_swap N N]
      exact sumInt_congr (fun x3 _ => sumInt_swap N N (fun x1 x2 => g x1 x2 x3))
    rw [hsw1 c4, hsw1 c1]
    apply sumInt_congr; intro x3 hx3
    apply sumInt_congr; intro x2 hx2
    rw [← sumInt_xor_reindex r (x2 ^^^ x3) (xor_lt_two_pow hx2 hx3)]
    apply sumInt_congr; intro x1 _
    have hx14 : (x1 ^^^ x2 ^^^ x3) ^^^ x2 ^^^ x3 = x1 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases x1.testBit i <;> cases x2.testBit i <;> cases x3.testBit i <;> rfl
    have hx_assoc : x1 ^^^ (x2 ^^^ x3) = x1 ^^^ x2 ^^^ x3 := (Nat.xor_assoc x1 x2 x3).symm
    simp only [c4, c1, hx_assoc, hx14, dist4Term_swap14]
    grind
  -- Now split S c1 in half by x2 < x3 vs x3 < x2 (since dist4Term vanishes when x2 = x3)!
  let c1L (x1 x2 x3 : Nat) : Int := if x2 < x3 then c1 x1 x2 x3 else 0
  let c1R (x1 x2 x3 : Nat) : Int := if x3 < x2 then c1 x1 x2 x3 else 0
  have hc1_split : ∀ x1 x2 x3, c1 x1 x2 x3 = c1L x1 x2 x3 + c1R x1 x2 x3 := by
    intro x1 x2 x3
    simp only [c1L, c1R]
    by_cases hlt : x2 < x3
    · have hgt : ¬(x3 < x2) := by omega
      simp [hlt, hgt]
    · by_cases hgt : x3 < x2
      · simp [hlt, hgt]
      · have heq : x2 = x3 := by omega
        subst heq
        have h0 : c1 x1 x2 x2 = 0 := by simp [c1, dist4Term]
        simp [hlt, h0]
  have hS1_eq : S c1 = S c1L + S c1R := by
    simp only [S]
    rw [sumInt_congr (fun x1 _ => sumInt_congr (fun x2 _ => sumInt_congr (fun x3 _ => hc1_split x1 x2 x3)))]
    simp only [sumInt_add]
  have hS1R : S c1R = S c1L := by
    simp only [S]
    apply sumInt_congr; intro x1 _
    rw [sumInt_swap N N]
    apply sumInt_congr; intro x2 _
    apply sumInt_congr; intro x3 _
    have hx : x1 ^^^ x3 ^^^ x2 = x1 ^^^ x2 ^^^ x3 := by
      rw [Nat.xor_assoc, Nat.xor_comm x3 x2, ← Nat.xor_assoc]
    simp only [c1L, c1R, c1, hx, dist4Term_swap23]
    by_cases h23 : x2 < x3
    · simp only [h23, ↓reduceIte]
      by_cases h1 : x1 < x3 ∧ x1 < x2 ∧ x1 < (x1 ^^^ x2 ^^^ x3)
      · simp [h1]
      · grind
    · simp [h23]
  refine ⟨S c1L, ?_⟩
  change S (dist4Term f) = 8 * S c1L
  rw [hS_split, hS2, hS3, hS4, hS1_eq, hS1R]
  omega

/-- Elementary integer lemma: `4 ∣ a^4 - a^2` for every integer `a`. -/
theorem four_dvd_pow4_sub_pow2 (a : Int) : (4 : Int) ∣ a ^ 4 - a ^ 2 := by
  have h : a ^ 4 - a ^ 2 = (a * (a - 1)) * (a * (a + 1)) := by grind
  rw [h]
  have h2a : (2 : Int) ∣ a * (a - 1) := by
    have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hm with hm | hm
    · refine ⟨(a / 2) * (a - 1), ?_⟩
      have ha : 2 * (a / 2) = a := by omega
      rw [← Int.mul_assoc, ha]
    · refine ⟨a * ((a - 1) / 2), ?_⟩
      have ha : 2 * ((a - 1) / 2) = a - 1 := by omega
      rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc, ha]
  have h2b : (2 : Int) ∣ a * (a + 1) := by
    have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hm with hm | hm
    · refine ⟨(a / 2) * (a + 1), ?_⟩
      have ha : 2 * (a / 2) = a := by omega
      rw [← Int.mul_assoc, ha]
    · refine ⟨a * ((a + 1) / 2), ?_⟩
      have ha : 2 * ((a + 1) / 2) = a + 1 := by omega
      rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc, ha]
  rcases h2a with ⟨u, hu⟩
  rcases h2b with ⟨v, hv⟩
  refine ⟨u * v, ?_⟩
  rw [hu, hv]; grind

/-- Exact 4th-moment mod-8 reduction for ANY `f : Nat → Int`:
    `8 ∣ (∑_{x1,x2,x3} f(x1)f(x2)f(x3)f(x1^^^x2^^^x3) - (3 * F2^2 - 2 * F2))`. -/
theorem sum_4tuple_mod8 (r : Nat) (f : Nat → Int) :
    let N := 2 ^ r
    let F2 := sumInt N (fun x => f x ^ 2)
    (8 : Int) ∣ (sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) - (3 * F2 ^ 2 - 2 * F2)) := by
  intro N F2
  let F4 := sumInt N (fun x => f x ^ 4)
  -- Pointwise decomposition of f(x1)f(x2)f(x3)f(x1^^^x2^^^x3):
  --   = [x1=x2] f(x1)^2 f(x3)^2
  --   + [x1!=x2 ∧ x3=x1] f(x1)^2 f(x2)^2
  --   + [x1!=x2 ∧ x3=x2] f(x1)^2 f(x2)^2
  --   + dist4Term f x1 x2 x3
  have hpt : ∀ x1 x2 x3,
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3) =
      (if x1 = x2 then f x1 ^ 2 * f x3 ^ 2 else 0) +
      (if x1 ≠ x2 ∧ x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0) +
      (if x1 ≠ x2 ∧ x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0) +
      dist4Term f x1 x2 x3 := by
    intro x1 x2 x3
    unfold dist4Term
    by_cases h12 : x1 = x2
    · subst h12
      have hx : x1 ^^^ x1 ^^^ x3 = x3 := by simp
      simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false, false_and, Int.add_zero]
      simp [Int.pow_succ]; ac_rfl
    · by_cases h31 : x3 = x1
      · subst h31
        have h32 : x3 ≠ x2 := h12
        have hx : x3 ^^^ x2 ^^^ x3 = x2 := by
          rw [Nat.xor_comm x3 x2, Nat.xor_assoc]; simp
        simp only [h12, ↓reduceIte, ne_eq, not_false_eq_true, and_self, and_false,
          not_true_eq_false, false_and, Int.zero_add, Int.add_zero, hx]
        simp [Int.pow_succ]; ac_rfl
      · by_cases h32 : x3 = x2
        · subst h32
          have hx : x1 ^^^ x3 ^^^ x3 = x1 := xor_cancel_right x1 x3
          simp only [h12, h31, ↓reduceIte, ne_eq, not_false_eq_true, and_false, and_self,
            not_true_eq_false, Int.zero_add, Int.add_zero, hx]
          simp [Int.pow_succ]; ac_rfl
        · have h13 : x1 ≠ x3 := fun h => h31 h.symm
          have h23 : x2 ≠ x3 := fun h => h32 h.symm
          simp [h12, h31, h32, h13, h23]
  -- Evaluate the 3 degenerate sums!
  have hT1 : sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      if x1 = x2 then f x1 ^ 2 * f x3 ^ 2 else 0))) = F2 ^ 2 := by
    have h1 : ∀ x1, x1 < N → sumInt N (fun x2 => sumInt N (fun x3 =>
        if x1 = x2 then f x1 ^ 2 * f x3 ^ 2 else 0)) = f x1 ^ 2 * F2 := by
      intro x1 hx1
      have hinner : ∀ x2, sumInt N (fun x3 => if x1 = x2 then f x1 ^ 2 * f x3 ^ 2 else 0) =
          if x2 = x1 then f x1 ^ 2 * F2 else 0 := by
        intro x2
        by_cases h : x2 = x1
        · subst h; simp only [↓reduceIte, F2]; exact sumInt_mul_left N (f x2 ^ 2) (fun x3 => f x3 ^ 2)
        · have h' : x1 ≠ x2 := fun hc => h hc.symm
          simp only [h, h', ↓reduceIte]
          simpa using sumInt_const N 0
      rw [sumInt_congr (fun x2 _ => hinner x2), sumInt_single N x1 hx1]
    rw [sumInt_congr h1, sumInt_mul_right]
    simp [F2, Int.pow_succ]
  have hT2 : sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      if x1 ≠ x2 ∧ x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0))) = F2 ^ 2 - F4 := by
    have h1 : ∀ x1, x1 < N → sumInt N (fun x2 => sumInt N (fun x3 =>
        if x1 ≠ x2 ∧ x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0)) = f x1 ^ 2 * F2 - f x1 ^ 4 := by
      intro x1 hx1
      have h2 : ∀ x2, sumInt N (fun x3 => if x1 ≠ x2 ∧ x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0) =
          f x1 ^ 2 * f x2 ^ 2 - (if x2 = x1 then f x1 ^ 4 else 0) := by
        intro x2
        by_cases h : x2 = x1
        · subst h
          have h0 : sumInt N (fun x3 => if x2 ≠ x2 ∧ x3 = x2 then f x2 ^ 2 * f x2 ^ 2 else 0) = 0 := by
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            simpa using sumInt_const N 0
          rw [h0]
          have hp : f x2 ^ 2 * f x2 ^ 2 = f x2 ^ 4 := by simp [Int.pow_succ, Int.mul_assoc]
          simp [hp]
        · have hne : x1 ≠ x2 := fun hc => h hc.symm
          have hrew : ∀ x3, (if x1 ≠ x2 ∧ x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0) =
              (if x3 = x1 then f x1 ^ 2 * f x2 ^ 2 else 0) := by
            intro x3; simp [hne]
          rw [sumInt_congr (fun x3 _ => hrew x3), sumInt_single N x1 hx1]
          simp [h]
      rw [sumInt_congr (fun x2 _ => h2 x2), sumInt_sub, sumInt_mul_left, sumInt_single N x1 hx1]
    rw [sumInt_congr h1, sumInt_sub, sumInt_mul_right]
    simp [F2, F4, Int.pow_succ]
  have hT3 : sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      if x1 ≠ x2 ∧ x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0))) = F2 ^ 2 - F4 := by
    have h1 : ∀ x1, x1 < N → sumInt N (fun x2 => sumInt N (fun x3 =>
        if x1 ≠ x2 ∧ x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0)) = f x1 ^ 2 * F2 - f x1 ^ 4 := by
      intro x1 hx1
      have h2 : ∀ x2, x2 < N → sumInt N (fun x3 => if x1 ≠ x2 ∧ x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0) =
          f x1 ^ 2 * f x2 ^ 2 - (if x2 = x1 then f x1 ^ 4 else 0) := by
        intro x2 hx2
        by_cases h : x2 = x1
        · subst h
          have h0 : sumInt N (fun x3 => if x2 ≠ x2 ∧ x3 = x2 then f x2 ^ 2 * f x2 ^ 2 else 0) = 0 := by
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            simpa using sumInt_const N 0
          rw [h0]
          have hp : f x2 ^ 2 * f x2 ^ 2 = f x2 ^ 4 := by simp [Int.pow_succ, Int.mul_assoc]
          simp [hp]
        · have hne : x1 ≠ x2 := fun hc => h hc.symm
          have hrew : ∀ x3, (if x1 ≠ x2 ∧ x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0) =
              (if x3 = x2 then f x1 ^ 2 * f x2 ^ 2 else 0) := by
            intro x3; simp [hne]
          rw [sumInt_congr (fun x3 _ => hrew x3), sumInt_single N x2 hx2]
          simp [h]
      rw [sumInt_congr h2, sumInt_sub, sumInt_mul_left, sumInt_single N x1 hx1]
    rw [sumInt_congr h1, sumInt_sub, sumInt_mul_right]
    simp [F2, F4, Int.pow_succ]
  -- Combine all 4 pieces!
  have hsum : sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) =
      3 * F2 ^ 2 - 2 * F4 + sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
        dist4Term f x1 x2 x3))) := by
    rw [sumInt_congr (fun x1 _ => sumInt_congr (fun x2 _ => sumInt_congr (fun x3 _ => hpt x1 x2 x3)))]
    simp only [sumInt_add]
    rw [hT1, hT2, hT3]
    have heta : (sumInt N fun i => sumInt N fun i_1 => sumInt N (dist4Term f i i_1)) =
        sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 => dist4Term f x1 x2 x3))) := rfl
    rw [heta]; omega
  rw [hsum]
  have hdvd8_dist : (8 : Int) ∣ sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      dist4Term f x1 x2 x3))) := eight_dvd_sum_dist4 r f
  have hdvd4_F : (4 : Int) ∣ F4 - F2 := by
    have hdiff : F4 - F2 = sumInt N (fun x => f x ^ 4 - f x ^ 2) := (sumInt_sub N _ _).symm
    rw [hdiff]
    exact sumInt_dvd (fun x _ => four_dvd_pow4_sub_pow2 (f x))
  rcases hdvd8_dist with ⟨u, hu⟩
  rcases hdvd4_F with ⟨v, hv⟩
  refine ⟨u - v, ?_⟩
  rw [hu]; omega

/-- Exact identity relating `wht r (1 - 2*f) b` to `wht r f b`:
    `wht r g b = (if b = 0 then 2^r else 0) - 2 * wht r f b`. -/
theorem wht_odd_val (r : Nat) (f : Nat → Int) (b : Nat) (hb : b < 2 ^ r) :
    wht r (fun x => 1 - 2 * f x) b = (if b = 0 then (2 ^ r : Int) else 0) - 2 * wht r f b := by
  unfold wht
  have hpt : ∀ x, (1 - 2 * f x) * chi r b x = chi r b x - 2 * (f x * chi r b x) := by
    intro x
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
  rw [sumInt_congr (fun x _ => hpt x), sumInt_sub, sumInt_mul_left]
  congr 1
  have hcomm : sumInt (2 ^ r) (fun x => chi r b x) = sumInt (2 ^ r) (fun x => chi r x b) := by
    apply sumInt_congr; intro x _; exact chi_comm r b x
  rw [hcomm, sumInt_chi_orthog r b hb]

/-- Exact formula for `wht r (1 - 2*f) b / 2` when `r ≥ 1`. -/
theorem wht_odd_half (r : Nat) (hr : r ≥ 1) (f : Nat → Int) (b : Nat) (hb : b < 2 ^ r) :
    wht r (fun x => 1 - 2 * f x) b / 2 =
    (if b = 0 then (2 ^ (r - 1) : Int) else 0) - wht r f b := by
  rw [wht_odd_val r f b hb]
  have h2r : (2 ^ r : Int) = 2 * (2 ^ (r - 1) : Int) := by
    cases r with
    | zero => omega
    | succ m => simp [Int.pow_succ, Int.mul_comm]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte, h2r]
    omega
  · simp only [hb0, ↓reduceIte, Int.zero_sub]
    omega

/-- Parity of `F2` equals parity of `F1` (`2 ∣ F2 - F1`) for ANY `f : Nat → Int`. -/
theorem two_dvd_F2_sub_F1 (N : Nat) (f : Nat → Int) :
    (2 : Int) ∣ sumInt N (fun x => f x ^ 2) - sumInt N f := by
  rw [← sumInt_sub]
  apply sumInt_dvd
  intro x _
  let a := f x
  show (2 : Int) ∣ a ^ 2 - a
  have hsq : a ^ 2 - a = a * (a - 1) := by grind
  rw [hsq]
  have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hm with hm | hm
  · refine ⟨(a / 2) * (a - 1), ?_⟩
    have ha : 2 * (a / 2) = a := by omega
    rw [← Int.mul_assoc, ha]
  · refine ⟨a * ((a - 1) / 2), ?_⟩
    have ha : 2 * ((a - 1) / 2) = a - 1 := by omega
    rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc, ha]

/-- Core mod-`8N` congruence for ANY odd-valued function `g = 1 - 2*f` on `2^r` (`r ≥ 4`):
    `8 * 2^r ∣ (∑_{b < 2^r} (wht r g b / 2)^4 - 2^r * (3 * F2^2 - 2 * F2 - 2 * F1^3))`. -/
theorem generalized_lemma_star_core (r : Nat) (hr : r ≥ 4) (f : Nat → Int) :
    let N := 2 ^ r
    let g := fun x => 1 - 2 * f x
    let F1 := sumInt N f
    let F2 := sumInt N (fun x => f x ^ 2)
    (8 * (N : Int)) ∣ (sumInt N (fun b => (wht r g b / 2) ^ 4) - (N : Int) * (3 * F2 ^ 2 - 2 * F2 - 2 * F1 ^ 3)) := by
  intro N g F1 F2
  have hr1 : r ≥ 1 := by omega
  have hNpos : (0 : Nat) < N := Nat.two_pow_pos r
  -- Rewrite ∑ (wht g / 2)^4 in terms of ∑ (wht f)^4 + boundary correction at b = 0!
  let M : Int := 2 ^ (r - 1)
  have hN_eq : (N : Int) = 2 * M := by
    show ((2 ^ r : Nat) : Int) = 2 * (2 ^ (r - 1) : Int)
    cases r with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ, Nat.mul_comm]
      push_cast; rfl
  have h8_dvd_M : (8 : Int) ∣ M := by
    have h1 : r - 1 = (r - 4) + 3 := by omega
    refine ⟨(2 ^ (r - 4) : Int), ?_⟩
    show (2 ^ (r - 1) : Int) = 8 * (2 ^ (r - 4) : Int)
    rw [h1, Int.pow_add, Int.mul_comm]
    rfl
  have hw0 : wht r f 0 = F1 := by
    unfold wht
    apply sumInt_congr
    intro x _
    rw [chi_zero_left, Int.mul_one]
  have hdiff_sum : sumInt N (fun b => (wht r g b / 2) ^ 4) - sumInt N (fun b => wht r f b ^ 4) =
      (M - F1) ^ 4 - F1 ^ 4 := by
    rw [← sumInt_sub]
    have hpt : ∀ b, b < N →
        (wht r g b / 2) ^ 4 - wht r f b ^ 4 =
        if b = 0 then (M - F1) ^ 4 - F1 ^ 4 else 0 := by
      intro b hb
      rw [wht_odd_half r hr1 f b hb]
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte, hw0, M]
      · simp only [hb0, ↓reduceIte, Int.zero_sub]
        have heven : (-wht r f b) ^ 4 = wht r f b ^ 4 := by
          simp [Int.pow_succ, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
    rw [sumInt_congr hpt, sumInt_single N 0 hNpos]
  -- Expand (M - F1)^4 - F1^4 = M^4 - 4*M^3*F1 + 6*M^2*F1^2 - 4*M*F1^3!
  have hbin : (M - F1) ^ 4 - F1 ^ 4 = M * (M ^ 3 - 4 * M ^ 2 * F1 + 6 * M * F1 ^ 2) - (N : Int) * (2 * F1 ^ 3) := by
    rw [hN_eq]; grind
  -- Show 8*N = 16*M divides M * (M^3 - 4*M^2*F1 + 6*M*F1^2) since 8 ∣ M!
  have hdiv_bin : (8 * (N : Int)) ∣ M * (M ^ 3 - 4 * M ^ 2 * F1 + 6 * M * F1 ^ 2) := by
    rcases h8_dvd_M with ⟨q, hq⟩
    have h16 : (8 * (N : Int)) = 16 * M := by rw [hN_eq]; omega
    rw [h16]
    have h16_dvd_inner : (16 : Int) ∣ M ^ 3 - 4 * M ^ 2 * F1 + 6 * M * F1 ^ 2 := by
      refine ⟨32 * q ^ 3 - 16 * q ^ 2 * F1 + 3 * q * F1 ^ 2, ?_⟩
      have hp3 : M ^ 3 = 512 * q ^ 3 := by
        rw [hq]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
        have h512 : (512 : Int) = 8 * 8 * 8 := rfl; rw [h512]; ac_rfl
      have hp2 : M ^ 2 = 64 * q ^ 2 := by
        rw [hq]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
        have h64 : (64 : Int) = 8 * 8 := rfl; rw [h64]; ac_rfl
      rw [hp3, hp2, hq]
      have a1 : 4 * (64 * q ^ 2) * F1 = 256 * (q ^ 2 * F1) := by
        have h256 : (256 : Int) = 4 * 64 := rfl; rw [h256]; ac_rfl
      have a2 : 6 * (8 * q) * F1 ^ 2 = 48 * (q * F1 ^ 2) := by
        have h48 : (48 : Int) = 6 * 8 := rfl; rw [h48]; ac_rfl
      have a3 : 16 * (32 * q ^ 3 - 16 * q ^ 2 * F1 + 3 * q * F1 ^ 2) =
          512 * q ^ 3 - 256 * (q ^ 2 * F1) + 48 * (q * F1 ^ 2) := by
        simp only [Int.mul_add, Int.mul_sub]
        have b1 : 16 * (32 * q ^ 3) = 512 * q ^ 3 := by
          have : (512 : Int) = 16 * 32 := rfl; rw [this, Int.mul_assoc]
        have b2 : 16 * (16 * q ^ 2 * F1) = 256 * (q ^ 2 * F1) := by
          have : (256 : Int) = 16 * 16 := rfl; rw [this]; ac_rfl
        have b3 : 16 * (3 * q * F1 ^ 2) = 48 * (q * F1 ^ 2) := by
          have : (48 : Int) = 16 * 3 := rfl; rw [this]; ac_rfl
        rw [b1, b2, b3]
      rw [a1, a2, a3]
    rcases h16_dvd_inner with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu]; ac_rfl
  -- Combine with sum_wht_fourth and sum_4tuple_mod8!
  have h4t := sum_4tuple_mod8 r f
  have hwf := sum_wht_fourth r f
  rcases hdiv_bin with ⟨u1, hu1⟩
  rcases h4t with ⟨u2, hu2⟩
  refine ⟨u1 + u2, ?_⟩
  have hNcast : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
  have hstep1 : sumInt N (fun b => (wht r g b / 2) ^ 4) =
      sumInt N (fun b => wht r f b ^ 4) + ((M - F1) ^ 4 - F1 ^ 4) := by omega
  rw [hstep1, hwf, hbin, hu1]
  have hstep2 : sumInt N (fun x1 => sumInt N (fun x2 => sumInt N (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) = (3 * F2 ^ 2 - 2 * F2) + 8 * u2 := by
    change sumInt (2 ^ r) (fun x1 => sumInt (2 ^ r) (fun x2 => sumInt (2 ^ r) (fun x3 =>
      f x1 * f x2 * f x3 * f (x1 ^^^ x2 ^^^ x3)))) =
      (3 * (sumInt (2 ^ r) (fun x => f x ^ 2)) ^ 2 - 2 * sumInt (2 ^ r) (fun x => f x ^ 2)) + 8 * u2
    omega
  rw [hstep2]
  have hNc : (N : Int) = (2 ^ r : Int) := hNcast
  rw [hNc]; grind

/-- **GENERALIZED LEMMA * (EVEN CASE — UNIVERSAL FOR ALL `r ≥ 4` AND ALL `f : Nat → Int`)**:
    If `F_1 = ∑_{x < 2^r} f(x)` is EVEN, then `8 * 2^r ∣ ∑_{b < 2^r} (wht r (1 - 2*f) b / 2)^4`. -/
theorem generalized_lemma_star_even (r : Nat) (hr : r ≥ 4) (f : Nat → Int)
    (heven : (2 : Int) ∣ sumInt (2 ^ r) f) :
    (8 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => (wht r (fun x => 1 - 2 * f x) b / 2) ^ 4) := by
  have hcore := generalized_lemma_star_core r hr f
  have hF2_even : (2 : Int) ∣ sumInt (2 ^ r) (fun x => f x ^ 2) := by
    have hdiff := two_dvd_F2_sub_F1 (2 ^ r) f
    rcases heven with ⟨t, ht⟩
    rcases hdiff with ⟨u, hu⟩
    exact ⟨t + u, by omega⟩
  rcases heven with ⟨t, ht⟩
  rcases hF2_even with ⟨s, hs⟩
  -- 3*(2s)^2 - 2*(2s) - 2*(2t)^3 = 4*s*(3*s - 1) - 16*t^3 === 0 (mod 8)!
  have h8 : (8 : Int) ∣ 3 * (sumInt (2 ^ r) (fun x => f x ^ 2)) ^ 2 -
      2 * sumInt (2 ^ r) (fun x => f x ^ 2) - 2 * (sumInt (2 ^ r) f) ^ 3 := by
    rw [ht, hs]
    have h2 : (2 : Int) ∣ s * (3 * s - 1) := by
      have hm : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hm with hm | hm
      · refine ⟨(s / 2) * (3 * s - 1), ?_⟩
        have hs' : 2 * (s / 2) = s := by omega
        rw [← Int.mul_assoc, hs']
      · refine ⟨s * ((3 * s - 1) / 2), ?_⟩
        have hs' : 2 * ((3 * s - 1) / 2) = 3 * s - 1 := by omega
        rw [← Int.mul_assoc, Int.mul_comm 2 s, Int.mul_assoc, hs']
    rcases h2 with ⟨w, hw⟩
    refine ⟨w - 2 * t ^ 3, ?_⟩
    have hs2 : (2 * s) ^ 2 = 4 * (s * s) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    have ht3 : (2 * t) ^ 3 = 8 * t ^ 3 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; have h8c : (8 : Int) = 2 * 2 * 2 := rfl; rw [h8c]; ac_rfl
    rw [hs2, ht3]
    have hsw : 3 * (4 * (s * s)) - 2 * (2 * s) = 4 * (s * (3 * s - 1)) := by
      simp only [Int.mul_sub, Int.mul_one]
      have a1 : 3 * (4 * (s * s)) = 12 * (s * s) := by have : (12 : Int) = 3 * 4 := rfl; rw [this, Int.mul_assoc]
      have a2 : 4 * (s * (3 * s)) = 12 * (s * s) := by have : (12 : Int) = 4 * 3 := rfl; rw [this]; ac_rfl
      rw [a1, a2]; omega
    rw [hsw, hw]
    omega
  rcases hcore with ⟨u, hu⟩
  rcases h8 with ⟨v, hv⟩
  refine ⟨u + v, ?_⟩
  have hN : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
  rw [hN] at hu
  have hm : (2 ^ r : Int) * (8 * v) = 8 * (2 ^ r : Int) * v := by ac_rfl
  rw [hv, hm] at hu
  have hd : 8 * (2 ^ r : Int) * (u + v) = 8 * (2 ^ r : Int) * u + 8 * (2 ^ r : Int) * v := Int.mul_add _ _ _
  omega

/-- **GENERALIZED LEMMA * (ODD CASE — UNIVERSAL FOR ALL `r ≥ 4` AND ALL `f : Nat → Int`)**:
    If `F_1 = ∑_{x < 2^r} f(x)` is ODD, then `8 * 2^r ∣ ∑_{b < 2^r} ((wht r (1 - 2*f) b / 2)^2 - 1)^2`. -/
theorem generalized_lemma_star_odd (r : Nat) (hr : r ≥ 4) (f : Nat → Int)
    (hodd : sumInt (2 ^ r) f % 2 = 1) :
    (8 * (2 ^ r : Int)) ∣ sumInt (2 ^ r) (fun b => ((wht r (fun x => 1 - 2 * f x) b / 2) ^ 2 - 1) ^ 2) := by
  let N := 2 ^ r
  let g := fun x => 1 - 2 * f x
  let F1 := sumInt N f
  let F2 := sumInt N (fun x => f x ^ 2)
  have hcore := generalized_lemma_star_core r hr f
  -- First compute 2 * ∑ (wht g / 2)^2 via Parseval:
  --   Since 2 ∣ wht g b for all b, 4 * (wht g b / 2)^2 = (wht g b)^2!
  have h2_dvd_wg : ∀ b, b < N → (2 : Int) ∣ wht r g b := by
    intro b hb
    rw [wht_odd_val r f b hb]
    have h2N : (2 : Int) ∣ (2 ^ r : Int) := by
      refine ⟨2 ^ (r - 1), ?_⟩
      cases r with
      | zero => omega
      | succ m => simp [Int.pow_succ, Int.mul_comm]
    by_cases hb0 : b = 0
    · subst hb0; simp only [↓reduceIte]; exact Int.dvd_sub h2N ⟨wht r f 0, rfl⟩
    · simp only [hb0, ↓reduceIte, Int.zero_sub]; exact ⟨-wht r f b, by omega⟩
  have hparseval_half : 2 * sumInt N (fun b => (wht r g b / 2) ^ 2) =
      (N : Int) * ((2 ^ (r - 1) : Int) - 2 * F1 + 2 * F2) := by
    have h4mul : 4 * sumInt N (fun b => (wht r g b / 2) ^ 2) =
        sumInt N (fun b => wht r g b * wht r g b) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro b hb
      rcases h2_dvd_wg b hb with ⟨q, hq⟩
      have hdiv : wht r g b / 2 = q := by omega
      rw [hdiv, hq]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have hg2 : sumInt N (fun x => g x * g x) = (N : Int) - 4 * F1 + 4 * F2 := by
      have hpt : ∀ x, g x * g x = 1 - 4 * f x + 4 * (f x ^ 2) := by
        intro x
        show (1 - 2 * f x) * (1 - 2 * f x) = 1 - 4 * f x + 4 * (f x ^ 2)
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
        have h4 : 2 * f x * (2 * f x) = 4 * (f x * f x) := by
          have : (4 : Int) = 2 * 2 := rfl; rw [this]; ac_rfl
        rw [h4]; omega
      rw [sumInt_congr (fun x _ => hpt x), sumInt_add, sumInt_sub, sumInt_const, Int.mul_one,
          sumInt_mul_left, sumInt_mul_left]
    have hP := sum_wht_sq r g
    rw [hg2] at hP
    have hN2 : (N : Int) = 2 * (2 ^ (r - 1) : Int) := by
      show ((2 ^ r : Nat) : Int) = 2 * (2 ^ (r - 1) : Int)
      cases r with
      | zero => omega
      | succ m => rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
    have h4eq : 4 * sumInt N (fun b => (wht r g b / 2) ^ 2) =
        2 * ((N : Int) * ((2 ^ (r - 1) : Int) - 2 * F1 + 2 * F2)) := by
      rw [h4mul, hP]
      have hNcast : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
      rw [← hNcast]
      have : 2 * ((N : Int) * ((2 ^ (r - 1) : Int) - 2 * F1 + 2 * F2)) =
          (N : Int) * (2 * (2 ^ (r - 1) : Int) - 4 * F1 + 4 * F2) := by
        simp only [Int.mul_add, Int.mul_sub]; ac_rfl
      rw [this, ← hN2]
    omega
  -- Expand ∑ ((w^2 - 1)^2) = ∑ w^4 - 2*∑ w^2 + N!
  have hexpand : sumInt N (fun b => ((wht r g b / 2) ^ 2 - 1) ^ 2) =
      sumInt N (fun b => (wht r g b / 2) ^ 4) - 2 * sumInt N (fun b => (wht r g b / 2) ^ 2) + (N : Int) := by
    have hpt : ∀ b, ((wht r g b / 2) ^ 2 - 1) ^ 2 =
        (wht r g b / 2) ^ 4 - 2 * (wht r g b / 2) ^ 2 + 1 := by
      intro b; grind
    rw [sumInt_congr (fun b _ => hpt b), sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_const, Int.mul_one]
  rw [hexpand, hparseval_half]
  -- Now F1 = 2t + 1 and F2 = 2s + 1, and 8 ∣ 2^(r-1) (since r ≥ 4)!
  have hF2_odd : F2 % 2 = 1 := by
    have hd := two_dvd_F2_sub_F1 N f
    rcases hd with ⟨u, hu⟩
    have hF1_odd : F1 % 2 = 1 := hodd
    have hsub : F2 - F1 = 2 * u := hu
    omega
  let t := (F1 - 1) / 2
  let s := (F2 - 1) / 2
  have ht : F1 = 2 * t + 1 := by
    have hF1_odd : F1 % 2 = 1 := hodd
    omega
  have hs : F2 = 2 * s + 1 := by omega
  have h8_half : (8 : Int) ∣ (2 ^ (r - 1) : Int) := by
    have h1 : r - 1 = (r - 4) + 3 := by omega
    refine ⟨2 ^ (r - 4), ?_⟩
    rw [h1, Int.pow_add, Int.mul_comm]; rfl
  -- Show 8 ∣ (3*F2^2 - 4*F2 - 2*F1^3 + 2*F1 + 1)!
  have h8_poly : (8 : Int) ∣ 3 * F2 ^ 2 - 4 * F2 - 2 * F1 ^ 3 + 2 * F1 + 1 := by
    rw [ht, hs]
    have hA : (8 : Int) ∣ 3 * (2 * s + 1) ^ 2 - 4 * (2 * s + 1) + 1 := by
      have h2s : (2 : Int) ∣ s * (3 * s + 1) := by
        have hm : s % 2 = 0 ∨ s % 2 = 1 := by omega
        rcases hm with hm | hm
        · refine ⟨(s / 2) * (3 * s + 1), ?_⟩
          have hs' : 2 * (s / 2) = s := by omega
          rw [← Int.mul_assoc, hs']
        · refine ⟨s * ((3 * s + 1) / 2), ?_⟩
          have hs' : 2 * ((3 * s + 1) / 2) = 3 * s + 1 := by omega
          rw [← Int.mul_assoc, Int.mul_comm 2 s, Int.mul_assoc, hs']
      rcases h2s with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hsq : (2 * s + 1) ^ 2 = 4 * (s * s) + 4 * s + 1 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
        have h4 : 2 * s * (2 * s) = 4 * (s * s) := by have : (4 : Int) = 2 * 2 := rfl; rw [this]; ac_rfl
        rw [h4]; omega
      have hfact : 3 * (4 * (s * s) + 4 * s + 1) - 4 * (2 * s + 1) + 1 = 4 * (s * (3 * s + 1)) := by
        simp only [Int.mul_add, Int.mul_one]
        have a1 : 3 * (4 * (s * s)) = 12 * (s * s) := by have : (12 : Int) = 3 * 4 := rfl; rw [this, Int.mul_assoc]
        have a2 : 4 * (s * (3 * s)) = 12 * (s * s) := by have : (12 : Int) = 4 * 3 := rfl; rw [this]; ac_rfl
        rw [a1, a2]; omega
      rw [hsq, hfact, hw]; omega
    have hB : (8 : Int) ∣ -2 * (2 * t + 1) ^ 3 + 2 * (2 * t + 1) := by
      have h2t : (2 : Int) ∣ t * (t + 1) := by
        have hm : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases hm with hm | hm
        · refine ⟨(t / 2) * (t + 1), ?_⟩
          have ht' : 2 * (t / 2) = t := by omega
          rw [← Int.mul_assoc, ht']
        · refine ⟨t * ((t + 1) / 2), ?_⟩
          have ht' : 2 * ((t + 1) / 2) = t + 1 := by omega
          rw [← Int.mul_assoc, Int.mul_comm 2 t, Int.mul_assoc, ht']
      rcases h2t with ⟨w, hw⟩
      refine ⟨-2 * ((2 * t + 1) * w), ?_⟩
      have hc : (2 * t + 1) ^ 3 = (2 * t + 1) * (4 * (t * (t + 1)) + 1) := by grind
      rw [hc, hw]; grind
    rcases hA with ⟨uA, huA⟩
    rcases hB with ⟨uB, huB⟩
    exact ⟨uA + uB, by omega⟩
  rcases hcore with ⟨u1, hu1⟩
  rcases h8_poly with ⟨u2, hu2⟩
  rcases h8_half with ⟨u3, hu3⟩
  refine ⟨u1 + u2 - u3, ?_⟩
  have hNcast : ((2 ^ r : Nat) : Int) = (2 ^ r : Int) := by push_cast; rfl
  have h1 : sumInt N (fun b => (wht r g b / 2) ^ 4) =
      (N : Int) * (3 * F2 ^ 2 - 2 * F2 - 2 * F1 ^ 3) + 8 * (N : Int) * u1 := by
    have hu1' : sumInt N (fun b => (wht r g b / 2) ^ 4) - (N : Int) * (3 * F2 ^ 2 - 2 * F2 - 2 * F1 ^ 3) =
        8 * (N : Int) * u1 := hu1
    omega
  rw [h1, hu3]
  have hcombine : (N : Int) * (3 * F2 ^ 2 - 2 * F2 - 2 * F1 ^ 3) + 8 * (N : Int) * u1 -
      (N : Int) * (8 * u3 - 2 * F1 + 2 * F2) + (N : Int) =
      (N : Int) * (3 * F2 ^ 2 - 4 * F2 - 2 * F1 ^ 3 + 2 * F1 + 1) + 8 * (N : Int) * (u1 - u3) := by grind
  rw [hcombine, hu2]
  have hNc : (N : Int) = (2 ^ r : Int) := hNcast
  rw [hNc]; grind

end MultiplicationMagic
