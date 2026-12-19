import MultiplicationMagic.InductiveStructure

/-!
  MultiplicationMagic/GlobalInduction.lean

  UNIVERSAL STRONG INDUCTION `IndHyp k` (ALL `k ≥ 6`),
  FAMILIES 3 & 4 COMPLETE STRUCTURE + `4K` MOMENT DIVISIBILITIES,
  UNCONDITIONAL OFF-DIAGONAL `q(ap, aq) ≡ 3 (mod 4)` (THEOREM F OFF-DIAGONAL),
  AND UNCONDITIONAL DIAGONAL SPLIT-PARSEVAL WIRING (THEOREM D) —
  100% PURE LEAN 4 (ZERO MATHLIB, ZERO `sorry`, ZERO `native_decide`)!
-/

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: UNIVERSAL INDUCTIVE HYPOTHESIS `IndHyp k` AND `D_4` LIFTING
-- ============================================================================

/-- Exact universal structure predicate `IndHyp k` for ALL `k ≥ 6` (`R = 2^(k-2), H = 2^(k-3)`):
    1. Every mode coefficient `Wmode k ap aq sig t bu bv` on `[0, R)^2` is divisible by `16`.
    2. For every non-corner `(ap, aq) ∈ [0, R)^2 \ {(0,0),(0,R-1),(R-1,0),(R-1,R-1)}`, there is a
       unique dominant parity `dom < 2` such that `(Wmode / 16)` is ODD on `(sig + t) % 2 = dom`
       within `isSurvG8`, divisible by `32` on the complementary parity within `isSurvG8`, and
       `0` outside `isSurvG8`.
    3. Diagonal calibration: `32 ∣ Wmode k d d 0 (d % 2) 0 0` for `1 ≤ d ≤ H - 2`, while
       `(Wmode k (H - 1) (H - 1) 0 1 0 0 / 16) % 2 ≠ 0`. -/
def IndHyp (k : Nat) : Prop :=
  let R := 2 ^ (k - 2)
  let H := 2 ^ (k - 3)
  (∀ ap aq sig t bu bv, ap < R → aq < R → sig < 2 → t < 2 → bu < R → bv < R →
    (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
  (∀ ap aq, ap < R → aq < R →
    ¬ ((ap = 0 ∨ ap = R - 1) ∧ (aq = 0 ∨ aq = R - 1)) →
    ∃ dom : Nat, dom < 2 ∧
      ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
        if (sig + t) % 2 = dom ∧ isSurvG8 k ap aq sig t bu bv then
          (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0
        else if isSurvG8 k ap aq sig t bu bv then
          (32 : Int) ∣ Wmode k ap aq sig t bu bv
        else
          Wmode k ap aq sig t bu bv = 0) ∧
  (∀ d, 1 ≤ d → d ≤ H - 2 → (32 : Int) ∣ Wmode k d d 0 (d % 2) 0 0) ∧
  ((Wmode k (H - 1) (H - 1) 0 1 0 0 / 16) % 2 ≠ 0)

/-- Single-point `dom` property predicate at `(ap, aq)`. -/
def HasDom (k ap aq dom : Nat) : Prop :=
  let R := 2 ^ (k - 2)
  dom < 2 ∧
  ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
    if (sig + t) % 2 = dom ∧ isSurvG8 k ap aq sig t bu bv then
      (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0
    else if isSurvG8 k ap aq sig t bu bv then
      (32 : Int) ∣ Wmode k ap aq sig t bu bv
    else
      Wmode k ap aq sig t bu bv = 0

/-- Swap symmetry `(ap, aq) ↔ (aq, ap)` preserves `16 ∣ Wmode` and `HasDom` with identical `dom`! -/
theorem dvd16_swap {k ap aq : Nat}
    (h : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k aq ap sig t bu bv := by
  intro sig t bu bv hsig ht hbu hbv
  rw [Wmode_swap]; exact h sig t bv bu hsig ht hbv hbu

theorem hasDom_swap {k ap aq dom : Nat} (h : HasDom k ap aq dom) : HasDom k aq ap dom := by
  refine ⟨h.1, ?_⟩
  intro sig t bu bv hsig ht hbu hbv
  have h0 := h.2 sig t bv bu hsig ht hbv hbu
  simp only [Wmode_swap, isSurvG8_swap]
  exact h0

/-- Complement `ap ↦ ap ^^^ (R - 1)` preserves `16 ∣ Wmode` and flips `dom ↦ 1 - dom`! -/
theorem dvd16_comp_ap {k ap aq : Nat} (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2))
    (h : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k (ap ^^^ (2 ^ (k - 2) - 1)) aq sig t bu bv := by
  intro sig t bu bv hsig ht hbu hbv
  have h1lt : 1 < 2 ^ (k - 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  rw [Wmode_comp_ap k ap aq sig t bu bv hk hap hsig]
  exact int_dvd_mul_left _ (h (1 - sig) t bu (bv ^^^ 1) (by omega) ht hbu (xor_lt_two_pow hbv h1lt))

theorem hasDom_comp_ap {k ap aq dom : Nat} (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2))
    (hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv)
    (h : HasDom k ap aq dom) :
    HasDom k (ap ^^^ (2 ^ (k - 2) - 1)) aq (1 - dom) := by
  have h1lt : 1 < 2 ^ (k - 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  refine ⟨by have := h.1; omega, ?_⟩
  intro sig t bu bv hsig ht hbu hbv
  have h0 := h.2 (1 - sig) t bu (bv ^^^ 1) (by omega) ht hbu (xor_lt_two_pow hbv h1lt)
  have hS_iff := isSurvG8_comp_ap k ap aq sig t bu bv hk hap hsig ht
  dsimp only at hS_iff
  have hpar : (sig + t) % 2 = 1 - dom ↔ ((1 - sig) + t) % 2 = dom := by
    have := h.1; omega
  rw [Wmode_comp_ap k ap aq sig t bu bv hk hap hsig]
  by_cases hS : isSurvG8 k (ap ^^^ (2 ^ (k - 2) - 1)) aq sig t bu bv
  · have hS' : isSurvG8 k ap aq (1 - sig) t bu (bv ^^^ 1) := hS_iff.mp hS
    by_cases hp : (sig + t) % 2 = 1 - dom
    · have hp' : ((1 - sig) + t) % 2 = dom := hpar.mp hp
      simp only [hp, hS, and_self, ↓reduceIte]
      simp only [hp', hS', and_self, ↓reduceIte] at h0
      rw [int_div16_signBit _ _ (hdvd (1 - sig) t bu (bv ^^^ 1) (by omega) ht hbu (xor_lt_two_pow hbv h1lt))]
      intro hc; exact h0 ((int_signBit_mod2_eq _ _).mp hc)
    · have hp' : ¬ (((1 - sig) + t) % 2 = dom) := fun hc => hp (hpar.mpr hc)
      simp only [hp, hS, false_and, ↓reduceIte]
      simp only [hp', hS', false_and, ↓reduceIte] at h0
      exact int_dvd_mul_left _ h0
  · have hS' : ¬ isSurvG8 k ap aq (1 - sig) t bu (bv ^^^ 1) := fun hc => hS (hS_iff.mpr hc)
    simp only [hS, and_false, ↓reduceIte]
    simp only [hS', and_false, ↓reduceIte] at h0
    rw [h0, Int.mul_zero]

theorem dvd16_comp_aq {k ap aq : Nat} (hk : k ≥ 4) (haq : aq < 2 ^ (k - 2))
    (h : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap (aq ^^^ (2 ^ (k - 2) - 1)) sig t bu bv :=
  dvd16_swap (dvd16_comp_ap hk haq (dvd16_swap h))

theorem hasDom_comp_aq {k ap aq dom : Nat} (hk : k ≥ 4) (haq : aq < 2 ^ (k - 2))
    (hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv)
    (h : HasDom k ap aq dom) :
    HasDom k ap (aq ^^^ (2 ^ (k - 2) - 1)) (1 - dom) :=
  hasDom_swap (hasDom_comp_ap hk haq (dvd16_swap hdvd) (hasDom_swap h))

/-- **UNIVERSAL `D_4` QUADRANT-TO-FULL-GRID LIFT (`indHyp_of_quadrant`)**:
    Proving `16 ∣ Wmode` and `HasDom` on the fundamental quadrant `[0, H)^2` (plus the diagonal
    calibration) AUTOMATICALLY proves `IndHyp k` on the ENTIRE `[0, R)^2` grid! -/
theorem indHyp_of_quadrant (k : Nat) (hk : k ≥ 6)
    (hdvd_q : ∀ ap aq sig t bu bv, ap < 2 ^ (k - 3) → aq < 2 ^ (k - 3) →
      sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv)
    (hdom_q : ∀ ap aq, ap < 2 ^ (k - 3) → aq < 2 ^ (k - 3) → ¬ (ap = 0 ∧ aq = 0) →
      ∃ dom : Nat, HasDom k ap aq dom)
    (hdiag : ∀ d, 1 ≤ d → d ≤ 2 ^ (k - 3) - 2 → (32 : Int) ∣ Wmode k d d 0 (d % 2) 0 0)
    (hHm1 : (Wmode k (2 ^ (k - 3) - 1) (2 ^ (k - 3) - 1) 0 1 0 0 / 16) % 2 ≠ 0) :
    IndHyp k := by
  let R : Nat := 2 ^ (k - 2); let H : Nat := 2 ^ (k - 3)
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    conv => lhs; rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hfold : ∀ x, x < R → ¬ (x < H) → x ^^^ (R - 1) < H ∧ (x ^^^ (R - 1)) ^^^ (R - 1) = x := by
    intro x hx hge
    refine ⟨?_, xor_cancel_right x (R - 1)⟩
    rw [xor_pow_sub_one_eq_sub hx]; omega
  have hdvd_all : ∀ ap aq sig t bu bv, ap < R → aq < R → sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv := by
    intro ap aq sig t bu bv hap haq hsig ht hbu hbv
    by_cases hapH : ap < H <;> by_cases haqH : aq < H
    · exact hdvd_q ap aq sig t bu bv hapH haqH hsig ht hbu hbv
    · have ⟨hq', hinv⟩ := hfold aq haq haqH
      rw [← hinv]
      exact dvd16_comp_aq (by omega) (by change aq ^^^ (R - 1) < R; omega)
        (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q ap _ s t' b1 b2 hapH hq' hs ht' hb1 hb2)
        sig t bu bv hsig ht hbu hbv
    · have ⟨hp', hinv⟩ := hfold ap hap hapH
      rw [← hinv]
      exact dvd16_comp_ap (by omega) (by change ap ^^^ (R - 1) < R; omega)
        (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q _ aq s t' b1 b2 hp' haqH hs ht' hb1 hb2)
        sig t bu bv hsig ht hbu hbv
    · have ⟨hp', hinvp⟩ := hfold ap hap hapH
      have ⟨hq', hinvq⟩ := hfold aq haq haqH
      rw [← hinvp, ← hinvq]
      have hd1 := dvd16_comp_aq (by omega) (by change aq ^^^ (R - 1) < R; omega)
        (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q _ _ s t' b1 b2 hp' hq' hs ht' hb1 hb2)
      exact dvd16_comp_ap (by omega) (by change ap ^^^ (R - 1) < R; omega) hd1 sig t bu bv hsig ht hbu hbv
  refine ⟨hdvd_all, ?_, hdiag, hHm1⟩
  intro ap aq hap haq hnc
  by_cases hapH : ap < H <;> by_cases haqH : aq < H
  · have hne0 : ¬ (ap = 0 ∧ aq = 0) := fun ⟨h1, h2⟩ => hnc ⟨Or.inl h1, Or.inl h2⟩
    exact hdom_q ap aq hapH haqH hne0
  · have ⟨hq', hinv⟩ := hfold aq haq haqH
    have hne0 : ¬ (ap = 0 ∧ aq ^^^ (R - 1) = 0) := by
      intro ⟨h1, h2⟩
      have hqR : aq = R - 1 := by rw [← hinv, h2, Nat.zero_xor]
      exact hnc ⟨Or.inl h1, Or.inr hqR⟩
    rcases hdom_q ap (aq ^^^ (R - 1)) hapH hq' hne0 with ⟨dom, hdom⟩
    refine ⟨1 - dom, ?_⟩
    have h1 := hasDom_comp_aq (by omega) (by change aq ^^^ (R - 1) < R; omega)
      (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q ap _ s t' b1 b2 hapH hq' hs ht' hb1 hb2) hdom
    rwa [hinv] at h1
  · have ⟨hp', hinv⟩ := hfold ap hap hapH
    have hne0 : ¬ (ap ^^^ (R - 1) = 0 ∧ aq = 0) := by
      intro ⟨h1, h2⟩
      have hpR : ap = R - 1 := by rw [← hinv, h1, Nat.zero_xor]
      exact hnc ⟨Or.inr hpR, Or.inl h2⟩
    rcases hdom_q (ap ^^^ (R - 1)) aq hp' haqH hne0 with ⟨dom, hdom⟩
    refine ⟨1 - dom, ?_⟩
    have h1 := hasDom_comp_ap (by omega) (by change ap ^^^ (R - 1) < R; omega)
      (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q _ aq s t' b1 b2 hp' haqH hs ht' hb1 hb2) hdom
    rwa [hinv] at h1
  · have ⟨hp', hinvp⟩ := hfold ap hap hapH
    have ⟨hq', hinvq⟩ := hfold aq haq haqH
    have hne0 : ¬ (ap ^^^ (R - 1) = 0 ∧ aq ^^^ (R - 1) = 0) := by
      intro ⟨h1, h2⟩
      have hpR : ap = R - 1 := by rw [← hinvp, h1, Nat.zero_xor]
      have hqR : aq = R - 1 := by rw [← hinvq, h2, Nat.zero_xor]
      exact hnc ⟨Or.inr hpR, Or.inr hqR⟩
    rcases hdom_q (ap ^^^ (R - 1)) (aq ^^^ (R - 1)) hp' hq' hne0 with ⟨dom, hdom⟩
    have h1 := hasDom_comp_aq (by omega) (by change aq ^^^ (R - 1) < R; omega)
      (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q _ _ s t' b1 b2 hp' hq' hs ht' hb1 hb2) hdom
    have hd1 := dvd16_comp_aq (by omega) (by change aq ^^^ (R - 1) < R; omega)
      (fun s t' b1 b2 hs ht' hb1 hb2 => hdvd_q _ _ s t' b1 b2 hp' hq' hs ht' hb1 hb2)
    have h2 := hasDom_comp_ap (by omega) (by change ap ^^^ (R - 1) < R; omega) hd1 h1
    rw [hinvp, hinvq] at h2
    exact ⟨1 - (1 - dom), h2⟩

/-- Exact cardinality of `isSurvG8` for ANY non-corner `(ap, aq) ∈ [0, R)^2`:
    `∑_{bu, bv < R} (if isSurvG8 k ap aq sig t bu bv then 1 else 0) = 2^(2k - 7) = K / 2`! -/
theorem card_isSurvG8_noncorner (k ap aq sig t : Nat) (hk : k ≥ 5)
    (hap : ap < 2 ^ (k - 2)) (haq : aq < 2 ^ (k - 2))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 2) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 2) - 1))) :
    let R := 2 ^ (k - 2)
    2 * sumInt R (fun bu => sumInt R (fun bv =>
      if isSurvG8 k ap aq sig t bu bv then (1 : Int) else 0)) = (2 : Int) ^ (2 * k - 6) := by
  dsimp only
  let r : Nat := k - 2; let R : Nat := 2 ^ r
  let e1 : Int := signBit (t + aq % 2)
  let e2 : Int := signBit (t + ap % 2)
  let e3 : Int := signBit (sig * t)
  have h16 : 8 * sumInt R (fun bu => sumInt R (fun bv =>
      if isSurvG8 k ap aq sig t bu bv then (1 : Int) else 0)) =
      sumInt R (fun bu => sumInt R (fun bv =>
        (1 + e1 * chi r bu (R - 1)) * (1 + e2 * chi r bv (R - 1)) *
        (1 + e3 * chi r bu ap * chi r bv aq))) := by
    rw [← sumInt_mul_left]; apply sumInt_congr; intro bu _
    rw [← sumInt_mul_left]; apply sumInt_congr; intro bv _
    unfold isSurvG8; dsimp only [r, R, e1, e2, e3]
    have hc1 : chi (k - 2) bu (2 ^ (k - 2) - 1) = 1 ∨ chi (k - 2) bu (2 ^ (k - 2) - 1) = -1 := by
      unfold chi signBit; split <;> simp
    have hc2 : chi (k - 2) bv (2 ^ (k - 2) - 1) = 1 ∨ chi (k - 2) bv (2 ^ (k - 2) - 1) = -1 := by
      unfold chi signBit; split <;> simp
    have hc3 : chi (k - 2) bu ap = 1 ∨ chi (k - 2) bu ap = -1 := by unfold chi signBit; split <;> simp
    have hc4 : chi (k - 2) bv aq = 1 ∨ chi (k - 2) bv aq = -1 := by unfold chi signBit; split <;> simp
    have he1 := signBit_cases (t + aq % 2)
    have he2 := signBit_cases (t + ap % 2)
    have he3 := signBit_cases (sig * t)
    rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;>
    rcases hc3 with hc3 | hc3 <;> rcases hc4 with hc4 | hc4 <;>
    rcases he1 with he1 | he1 <;> rcases he2 with he2 | he2 <;> rcases he3 with he3 | he3 <;>
      simp [hc1, hc2, hc3, hc4, he1, he2, he3]
  -- Helper: ∑_{bu < R} chi r bu a * (∑_{bv < R} chi r bv b) = if a = 0 ∧ b = 0 then R*R else 0!
  have horth : ∀ a b, a < R → b < R →
      sumInt R (fun bu => chi r bu a * sumInt R (fun bv => chi r bv b)) =
      if a = 0 ∧ b = 0 then (R : Int) * (R : Int) else 0 := by
    intro a b ha hb
    rw [sumInt_mul_right, sumInt_chi_orthog r a ha, sumInt_chi_orthog r b hb]
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp [ha0, hb0, R]
  have hR1 : R - 1 < R := by have := Nat.two_pow_pos r; omega
  have hR1_ne : R - 1 ≠ 0 := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h8 : sumInt R (fun bu => sumInt R (fun bv =>
      (1 + e1 * chi r bu (R - 1)) * (1 + e2 * chi r bv (R - 1)) *
      (1 + e3 * chi r bu ap * chi r bv aq))) = (R : Int) * (R : Int) := by
    have hexp : ∀ bu bv,
        (1 + e1 * chi r bu (R - 1)) * (1 + e2 * chi r bv (R - 1)) *
        (1 + e3 * chi r bu ap * chi r bv aq) =
        chi r bu 0 * chi r bv 0 +
        e1 * (chi r bu (R - 1) * chi r bv 0) +
        e2 * (chi r bu 0 * chi r bv (R - 1)) +
        e1 * e2 * (chi r bu (R - 1) * chi r bv (R - 1)) +
        e3 * (chi r bu ap * chi r bv aq) +
        e1 * e3 * (chi r bu (ap ^^^ (R - 1)) * chi r bv aq) +
        e2 * e3 * (chi r bu ap * chi r bv (aq ^^^ (R - 1))) +
        e1 * e2 * e3 * (chi r bu (ap ^^^ (R - 1)) * chi r bv (aq ^^^ (R - 1))) := by
      intro bu bv
      rw [chi_zero_right, chi_zero_right,
          chi_xor_right r bu ap (R - 1), chi_xor_right r bv aq (R - 1)]
      grind
    rw [sumInt_congr (fun bu _ => sumInt_congr (fun bv _ => hexp bu bv))]
    simp only [sumInt_add, sumInt_mul_left]
    rw [horth 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _),
        horth (R - 1) 0 hR1 (Nat.two_pow_pos _),
        horth 0 (R - 1) (Nat.two_pow_pos _) hR1,
        horth (R - 1) (R - 1) hR1 hR1,
        horth ap aq hap haq,
        horth (ap ^^^ (R - 1)) aq (xor_lt_two_pow hap hR1) haq,
        horth ap (aq ^^^ (R - 1)) hap (xor_lt_two_pow haq hR1),
        horth (ap ^^^ (R - 1)) (aq ^^^ (R - 1)) (xor_lt_two_pow hap hR1) (xor_lt_two_pow haq hR1)]
    have h00 : ¬ (ap = 0 ∧ aq = 0) := fun ⟨h1, h2⟩ => hnc ⟨Or.inl h1, Or.inl h2⟩
    have h10 : ¬ (ap ^^^ (R - 1) = 0 ∧ aq = 0) := fun ⟨h1, h2⟩ => by
      have hp : ap = R - 1 := by rw [← xor_cancel_right ap (R - 1), h1, Nat.zero_xor]
      exact hnc ⟨Or.inr hp, Or.inl h2⟩
    have h01 : ¬ (ap = 0 ∧ aq ^^^ (R - 1) = 0) := fun ⟨h1, h2⟩ => by
      have hq : aq = R - 1 := by rw [← xor_cancel_right aq (R - 1), h2, Nat.zero_xor]
      exact hnc ⟨Or.inl h1, Or.inr hq⟩
    have h11 : ¬ (ap ^^^ (R - 1) = 0 ∧ aq ^^^ (R - 1) = 0) := fun ⟨h1, h2⟩ => by
      have hp : ap = R - 1 := by rw [← xor_cancel_right ap (R - 1), h1, Nat.zero_xor]
      have hq : aq = R - 1 := by rw [← xor_cancel_right aq (R - 1), h2, Nat.zero_xor]
      exact hnc ⟨Or.inr hp, Or.inr hq⟩
    simp [hR1_ne, h00, h10, h01, h11]
  have hR2 : (R : Int) * (R : Int) = 4 * (2 : Int) ^ (2 * k - 6) := by
    dsimp only [R, r]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  rw [h8, hR2] at h16; dsimp only [R, r] at h16; omega

-- ============================================================================
-- SECTION 2: REUSABLE `Jmode` `G_8'` & `H_4` SYMMETRY ENGINES + L2d BIJECTION
-- ============================================================================

/-- Helper: `(a + 2^m * b)` character factorization on `2*m` bits! -/
theorem chi_pack2D (m u v bu bv : Nat) (hu : u < 2 ^ m) (hbu : bu < 2 ^ m) :
    chi (2 * m) (bu + 2 ^ m * bv) (u + 2 ^ m * v) = chi m bu u * chi m bv v := by
  have h2 : 2 * m = m + m := Nat.two_mul m
  rw [h2]
  exact chi_add_split m m bu bv u v hbu hu

/-- Helper: `isSurvG8` at `(bu0 + H * ax, bv0 + H * ay)` rewritten cleanly in terms of `(bu0, bv0)` on `H = 2^(k-3)`! -/
theorem isSurvG8_topbit_iff (k ap aq sig t bu0 bv0 ax ay : Nat) (hk : k ≥ 5)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hbu0 : bu0 < 2 ^ (k - 3)) (hbv0 : bv0 < 2 ^ (k - 3)) (hax : ax < 2) (hay : ay < 2) :
    let H := 2 ^ (k - 3)
    isSurvG8 k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) ↔
      chi (k - 3) bu0 (H - 1) = signBit (t + aq % 2 + ax) ∧
      chi (k - 3) bv0 (H - 1) = signBit (t + ap % 2 + ay) ∧
      chi (k - 3) bu0 ap * chi (k - 3) bv0 aq = signBit (sig * t) := by
  dsimp only
  let H : Nat := 2 ^ (k - 3); let r : Nat := k - 2
  have hr : r = (k - 3) + 1 := by omega
  have hR1 : 2 ^ r - 1 = (H - 1) + H * 1 := by
    rw [hr, Nat.pow_succ]; have := Nat.two_pow_pos (k - 3); dsimp only [H]; omega
  have hchi_R1 : ∀ (b0 a : Nat), b0 < H → a < 2 →
      chi r (b0 + H * a) (2 ^ r - 1) = signBit a * chi (k - 3) b0 (H - 1) := by
    intro b0 a hb0 ha
    rw [hR1, hr, chi_add_split (k - 3) 1 b0 a (H - 1) 1 hb0 (by have := Nat.two_pow_pos (k - 3); omega)]
    have h1 : chi 1 a 1 = signBit a := by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> decide
    rw [h1, Int.mul_comm]
  have hchi_low : ∀ (b0 a c : Nat), b0 < H → c < H →
      chi r (b0 + H * a) c = chi (k - 3) b0 c := by
    intro b0 a c hb0 hc
    have hc' : c = c + H * 0 := by omega
    conv => lhs; arg 3; rw [hc']
    rw [hr, chi_add_split (k - 3) 1 b0 a c 0 hb0 hc, chi_zero_right, Int.mul_one]
  unfold isSurvG8; dsimp only [r, H]
  rw [hchi_R1 bu0 ax hbu0 hax, hchi_R1 bv0 ay hbv0 hay,
      hchi_low bu0 ax ap hbu0 hap, hchi_low bv0 ay aq hbv0 haq]
  have hmul_iff : ∀ (a c d : Int) (x y : Nat), a = signBit x →
      (a * c = signBit y ↔ c = signBit (y + x)) := by
    intro a c d x y ha; rw [ha, signBit_add]
    rcases signBit_cases x with hx | hx <;> rcases signBit_cases y with hy | hy <;>
      rw [hx, hy] <;> omega
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(hmul_iff _ _ 0 ax (t + aq % 2) rfl).mp h1,
           (hmul_iff _ _ 0 ay (t + ap % 2) rfl).mp h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(hmul_iff _ _ 0 ax (t + aq % 2) rfl).mpr h1,
           (hmul_iff _ _ 0 ay (t + ap % 2) rfl).mpr h2, h3⟩

/-- **REUSABLE ENGINE A (`Jmode_G8_reduce`)**:
    For ANY interior `(ap, aq) ∈ [0, H)^2 \ {(0,0),(0,H-1),(H-1,0),(H-1,H-1)}` and any `(sig, t, ax, ay)`
    whose `Jmode` takes values in `{-2, 0, +2}`, the 3-generator `G_8'` symmetry yields:
    1. `8 ∣ s` where `s = #{(u0, v0) < H : Jmode ≠ 0}`,
    2. `16 ∣ Wmode k ap aq sig t (bu0 + H*ax) (bv0 + H*ay)` for ALL `bu0, bv0 < H`,
    3. On `isSurvG8`, `(Wmode / 16) % 2 = (s / 8) % 2` (CONSTANT across the entire quadrant!),
    4. Outside `isSurvG8`, `Wmode = 0`! -/
theorem Jmode_G8_reduce (k ap aq sig t ax ay : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (ht : t < 2) (hax : ax < 2) (hay : ay < 2)
    (hJval : ∀ u0 v0, u0 < 2 ^ (k - 3) → v0 < 2 ^ (k - 3) →
      Jmode k ap aq sig t ax ay u0 v0 = 0 ∨
      Jmode k ap aq sig t ax ay u0 v0 = 2 ∨
      Jmode k ap aq sig t ax ay u0 v0 = -2) :
    let H := 2 ^ (k - 3)
    let s : Int := sumInt H (fun u0 => sumInt H (fun v0 =>
      if Jmode k ap aq sig t ax ay u0 v0 ≠ 0 then (1 : Int) else 0))
    (8 : Int) ∣ s ∧
    ∀ bu0 bv0, bu0 < H → bv0 < H →
      (16 : Int) ∣ Wmode k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) ∧
      (if isSurvG8 k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) then
         (Wmode k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) / 16) % 2 = (s / 8) % 2
       else
         Wmode k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) = 0) := by
  dsimp only
  let m : Nat := k - 3; let H : Nat := 2 ^ m; let K : Nat := 2 ^ (2 * m)
  have hm3 : m ≥ 3 := by omega
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hHge8 : H ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hKeq : K = H * H := by dsimp only [K, H]; rw [Nat.two_mul, Nat.pow_add]
  let f2D : Nat → Nat → Int := fun u0 v0 => Jmode k ap aq sig t ax ay u0 v0 / 2
  let f : Nat → Int := pack2D m f2D
  have hf_val : ∀ x, x < K → f x = 0 ∨ f x = 1 ∨ f x = -1 := by
    intro x hx
    have hxm : x % H < H := Nat.mod_lt x hHpos
    have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
    dsimp only [f, pack2D, f2D]
    rcases hJval (x % H) (x / H) hxm hxd with h | h | h <;> rw [h] <;> simp
  have hJ_eq2 : ∀ u0 v0, u0 < H → v0 < H → Jmode k ap aq sig t ax ay u0 v0 = 2 * f2D u0 v0 := by
    intro u0 v0 hu0 hv0; dsimp only [f2D]
    rcases hJval u0 v0 hu0 hv0 with h | h | h <;> rw [h] <;> decide
  let s1 : Nat := H - 1
  let s2 : Nat := H * (H - 1)
  let s3 : Nat := ap + H * aq
  have hs1 : s1 < K := by dsimp only [s1]; rw [hKeq]; have : H * 1 ≤ H * H := Nat.mul_le_mul_left H (by omega); omega
  have hs2 : s2 < K := by dsimp only [s2]; rw [hKeq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hHpos
  have hs3 : s3 < K := by
    dsimp only [s3]; rw [hKeq]
    have hap' : ap < H := hap; have haq' : aq < H := haq
    have : H * aq + H ≤ H * H := by
      have : aq + 1 ≤ H := haq'; have := Nat.mul_le_mul_left H this; omega
    omega
  have hs1_ne : s1 ≠ 0 := by dsimp only [s1]; omega
  have hs2_ne : s2 ≠ 0 := by dsimp only [s2]; have := Nat.mul_pos hHpos (by omega : 0 < H - 1); omega
  have hs12 : s1 ≠ s2 := by
    dsimp only [s1, s2]; intro h
    have : H * (H - 1) ≥ H := by have := Nat.mul_le_mul_left H (by omega : 1 ≤ H - 1); omega
    omega
  -- Check s3 ∉ {0, s1, s2, s1 ^^^ s2}!
  have hs12_xor : s1 ^^^ s2 = (H - 1) + H * (H - 1) := by
    have h := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 0) (a2 := 0) (b2 := H - 1) (by omega) hHpos
    simpa [s1, s2, H] using h
  have hs3_ne0 : s3 ≠ 0 := by
    intro h; have h1 : ap = 0 := by have := add_mul_pow_mod (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h] at this; omega
    have h2 : aq = 0 := by have := add_mul_pow_div (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h, Nat.zero_div] at this; omega
    exact hnc ⟨Or.inl h1, Or.inl h2⟩
  have hs3_ne1 : s3 ≠ s1 := by
    intro h; have h1 : ap = H - 1 := by
      have := add_mul_pow_mod (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h] at this
      rw [Nat.mod_eq_of_lt (by omega : H - 1 < H)] at this; omega
    have h2 : aq = 0 := by
      have := add_mul_pow_div (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h] at this
      rw [Nat.div_eq_of_lt (by omega : H - 1 < H)] at this; omega
    exact hnc ⟨Or.inr h1, Or.inl h2⟩
  have hs3_ne2 : s3 ≠ s2 := by
    intro h; have h1 : ap = 0 := by
      have := add_mul_pow_mod (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h] at this
      dsimp only [s2] at this; rw [Nat.mul_mod_right] at this; omega
    have h2 : aq = H - 1 := by
      have := add_mul_pow_div (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h] at this
      dsimp only [s2] at this; rw [Nat.mul_div_right _ hHpos] at this; omega
    exact hnc ⟨Or.inl h1, Or.inr h2⟩
  have hs3_ne12 : s3 ≠ s1 ^^^ s2 := by
    intro h; rw [hs12_xor] at h
    have h1 : ap = H - 1 := by
      have := add_mul_pow_mod (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h,
        add_mul_pow_mod (b := H - 1) (by omega : H - 1 < H)] at this; omega
    have h2 : aq = H - 1 := by
      have := add_mul_pow_div (b := aq) hap; rw [show ap + H * aq = s3 from rfl, h,
        add_mul_pow_div (b := H - 1) (by omega : H - 1 < H)] at this; omega
    exact hnc ⟨Or.inr h1, Or.inr h2⟩
  let e1 : Int := signBit (t + aq % 2 + ax)
  let e2 : Int := signBit (t + ap % 2 + ay)
  let e3 : Int := signBit (sig * t)
  have hsym1 : ∀ x, x < K → f (x ^^^ s1) = e1 * f x := by
    intro x hx
    have hxm : x % H < H := Nat.mod_lt x hHpos
    have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
    have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
    have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H) := by
      conv => lhs; arg 1; rw [hx_eq]
      have hs1' : s1 = (H - 1) + H * 0 := by dsimp only [s1]; omega
      conv => lhs; arg 2; rw [hs1']
      rw [xor_add_mul_pow (r := m) hxm (by omega), Nat.xor_zero]
    dsimp only [f, pack2D, f2D]
    rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm (by omega)), add_mul_pow_div (xor_lt_two_pow hxm (by omega))]
    have hJ := Jmode_symm_ubar k ap aq sig t ax ay (x % H) (x / H) (by omega) hap hxm ht
    dsimp only at hJ
    have h2a := hJ_eq2 (x % H) (x / H) hxm hxd
    have h2b := hJ_eq2 (x % H ^^^ (H - 1)) (x / H) (xor_lt_two_pow hxm (by omega)) hxd
    dsimp only [f2D] at h2a h2b; dsimp only [e1, H, m] at h2a h2b hJ ⊢
    rcases signBit_cases (t + aq % 2 + ax) with hs | hs <;> rw [hs] at hJ ⊢ <;> omega
  have hsym2 : ∀ x, x < K → f (x ^^^ s2) = e2 * f x := by
    intro x hx
    have hxm : x % H < H := Nat.mod_lt x hHpos
    have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
    have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
    have hxor : x ^^^ s2 = x % H + H * (x / H ^^^ (H - 1)) := by
      conv => lhs; arg 1; rw [hx_eq]
      have hs2' : s2 = 0 + H * (H - 1) := by dsimp only [s2]; omega
      conv => lhs; arg 2; rw [hs2']
      rw [xor_add_mul_pow (r := m) hxm hHpos, Nat.xor_zero]
    dsimp only [f, pack2D, f2D]
    rw [hxor, add_mul_pow_mod hxm, add_mul_pow_div hxm]
    have hJ := Jmode_symm_vbar k ap aq sig t ax ay (x % H) (x / H) (by omega) haq hxd ht
    dsimp only at hJ
    have h2a := hJ_eq2 (x % H) (x / H) hxm hxd
    have h2b := hJ_eq2 (x % H) (x / H ^^^ (H - 1)) hxm (xor_lt_two_pow hxd (by omega))
    dsimp only [f2D] at h2a h2b; dsimp only [e2, H, m] at h2a h2b hJ ⊢
    rcases signBit_cases (t + ap % 2 + ay) with hs | hs <;> rw [hs] at hJ ⊢ <;> omega
  have hsym3 : ∀ x, x < K → f (x ^^^ s3) = e3 * f x := by
    intro x hx
    have hxm : x % H < H := Nat.mod_lt x hHpos
    have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
    have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
    have hxor : x ^^^ s3 = (x % H ^^^ ap) + H * (x / H ^^^ aq) := by
      conv => lhs; arg 1; rw [hx_eq]
      exact xor_add_mul_pow (r := m) hxm hap
    dsimp only [f, pack2D, f2D]
    rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm hap), add_mul_pow_div (xor_lt_two_pow hxm hap)]
    have hJ := Jmode_symm_shift k ap aq sig t ax ay (x % H) (x / H) hap haq hxm hxd ht
    have h2a := hJ_eq2 (x % H) (x / H) hxm hxd
    have h2b := hJ_eq2 (x % H ^^^ ap) (x / H ^^^ aq) (xor_lt_two_pow hxm hap) (xor_lt_two_pow hxd haq)
    dsimp only [f2D] at h2a h2b; dsimp only [e3, H, m] at h2a h2b hJ ⊢
    rcases signBit_cases (sig * t) with hs | hs <;> rw [hs] at hJ ⊢ <;> omega
  rcases wht_three_symm_reduce (2 * m) s1 s2 s3 (by omega) hs1 hs2 hs3 hs1_ne ⟨hs2_ne, hs12.symm⟩
      ⟨hs3_ne0, hs3_ne1, hs3_ne2, hs3_ne12⟩ e1 e2 e3
      (signBit_cases _) (signBit_cases _) (signBit_cases _) f hsym1 hsym2 hsym3 with
    ⟨fq, hfq_val, hsupp_eq, _, hred⟩
  have hsupp_pack : sumInt K (fun x => f x * f x) =
      sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq sig t ax ay u0 v0 ≠ 0 then (1 : Int) else 0)) := by
    rw [hKeq, sumInt_mul_split, sumInt_swap]
    apply sumInt_congr; intro u0 hu0
    apply sumInt_congr; intro v0 hv0
    dsimp only [f, pack2D, f2D]
    rw [add_mul_pow_mod hu0, add_mul_pow_div hu0]
    rcases hJval u0 v0 hu0 hv0 with h | h | h <;> rw [h] <;> simp
  have hs_eq8 : sumInt H (fun u0 => sumInt H (fun v0 =>
      if Jmode k ap aq sig t ax ay u0 v0 ≠ 0 then (1 : Int) else 0)) =
      8 * sumInt (2 ^ (2 * m - 3)) (fun y => fq y * fq y) := by
    rw [← hsupp_pack, hsupp_eq]
  refine ⟨⟨_, hs_eq8⟩, ?_⟩
  intro bu0 bv0 hbu0 hbv0
  have hW_eq : Wmode k ap aq sig t (bu0 + H * ax) (bv0 + H * ay) =
      2 * wht (2 * m) f (bu0 + H * bv0) := by
    rw [Wmode_topbit_split k ap aq sig t bu0 bv0 ax ay (by omega) hbu0 hbv0]
    have h2 : wht2D m (Jmode k ap aq sig t ax ay) bu0 bv0 = 2 * wht2D m f2D bu0 bv0 := by
      rw [← wht2D_mul_const]; exact wht2D_congr (fun u0 v0 hu0 hv0 => hJ_eq2 u0 v0 hu0 hv0) bu0 bv0
    rw [h2, wht2D_eq_wht m f2D bu0 bv0 hbu0]
  have hchi1 : chi (2 * m) (bu0 + H * bv0) s1 = chi m bu0 (H - 1) := by
    have hs1' : s1 = (H - 1) + H * 0 := by dsimp only [s1]; omega
    rw [hs1', chi_pack2D m (H - 1) 0 bu0 bv0 (by omega) hbu0, chi_zero_right, Int.mul_one]
  have hchi2 : chi (2 * m) (bu0 + H * bv0) s2 = chi m bv0 (H - 1) := by
    have hs2' : s2 = 0 + H * (H - 1) := by dsimp only [s2]; omega
    rw [hs2', chi_pack2D m 0 (H - 1) bu0 bv0 hHpos hbu0, chi_zero_right, Int.one_mul]
  have hchi3 : chi (2 * m) (bu0 + H * bv0) s3 = chi m bu0 ap * chi m bv0 aq :=
    chi_pack2D m ap aq bu0 bv0 hap hbu0
  have hbv_lt : bu0 + H * bv0 < K := by
    change bu0 < H at hbu0; change bv0 < H at hbv0
    rw [hKeq]; have : H * bv0 + H ≤ H * H := by
      have := Nat.mul_le_mul_left H (by omega : bv0 + 1 ≤ H); omega
    omega
  have hS_iff := isSurvG8_topbit_iff k ap aq sig t bu0 bv0 ax ay (by omega) hap haq hbu0 hbv0 hax hay
  dsimp only at hS_iff
  rcases hred (bu0 + H * bv0) hbv_lt with hcase
  rw [hchi1, hchi2, hchi3] at hcase
  by_cases hS : isSurvG8 k ap aq sig t (bu0 + 2 ^ (k - 3) * ax) (bv0 + 2 ^ (k - 3) * ay)
  · have hcond : chi m bu0 (H - 1) = e1 ∧ chi m bv0 (H - 1) = e2 ∧ chi m bu0 ap * chi m bv0 aq = e3 :=
      hS_iff.mp hS
    simp only [hcond, and_self, ↓reduceIte] at hcase
    rcases hcase with ⟨y, hy, hwht_eq⟩
    rw [hW_eq, hwht_eq]
    have hd16 : (16 : Int) ∣ (2 * (8 * wht (2 * m - 3) fq y)) := ⟨wht (2 * m - 3) fq y, by omega⟩
    refine ⟨hd16, ?_⟩
    simp only [hS, ↓reduceIte]
    have hdiv16 : (2 * (8 * wht (2 * m - 3) fq y)) / 16 = wht (2 * m - 3) fq y := by omega
    have hdiv8 : (8 * sumInt (2 ^ (2 * m - 3)) (fun z => fq z * fq z)) / 8 =
        sumInt (2 ^ (2 * m - 3)) (fun z => fq z * fq z) := by omega
    rw [hs_eq8, hdiv16, hdiv8]
    have hfq01 : ∀ z, z < 2 ^ (2 * m - 3) → fq z = 0 ∨ fq z = 1 ∨ fq z = -1 := by
      intro z hz; rcases hfq_val z hz with ⟨x, hx, hfx⟩; rw [hfx]; exact hf_val x hx
    exact wht_zero_pm1_parity (2 * m - 3) fq hfq01 y
  · have hcond : ¬ (chi m bu0 (H - 1) = e1 ∧ chi m bv0 (H - 1) = e2 ∧ chi m bu0 ap * chi m bv0 aq = e3) :=
      fun hc => hS (hS_iff.mpr hc)
    simp only [hcond, ↓reduceIte] at hcase
    rw [hW_eq, hcase, Int.mul_zero]
    exact ⟨⟨0, by omega⟩, by simp only [hS, ↓reduceIte]⟩

theorem sumInt_mem_le_of_nonneg (n : Nat) (F : Nat → Int) (i : Nat) (hi : i < n)
    (hF : ∀ j, j < n → 0 ≤ F j) : F i ≤ sumInt n F := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [sumInt]
    by_cases him : i = n'
    · rw [him]
      have hs := sumInt_nonneg' n' F (fun j hj => hF j (by omega)); omega
    · have hs := ih (by omega) (fun j hj => hF j (by omega))
      have hm0 := hF n' (by omega); omega

/-- **REUSABLE ENGINE B (`Jpair_H4_star`)**:
    Given TWO disjoint-support `{-1, 0, +1}` functions `f1, f2` on `[0, H)^2` (`m = k - 3 ≥ 3`) whose
    transforms live on DISJOINT frequencies (opposite `u ↦ u ^^^ (H - 1)` parity), such that `g = f1 + f2`
    is `±1` everywhere and has TWO linearly independent `F_2` symmetries `s1, s2` on `2*m` bits:
    1. If every surviving frequency of `g` has `(wht2D g / 8)` ODD → `2 * K ∣ ∑ (sqdiff f1 + sqdiff f2)`!
    2. If every frequency has `16 ∣ wht2D f1` and `16 ∣ wht2D f2` → `2 * K ∣ ∑ ((wht2D f1 / 8)^4 + (wht2D f2 / 8)^4)`! -/
theorem Jpair_H4_star (m s1 s2 : Nat) (hm : m ≥ 3)
    (hs1 : s1 < 2 ^ (2 * m)) (hs2 : s2 < 2 ^ (2 * m)) (hs1_ne : s1 ≠ 0) (hs2_ne : s2 ≠ 0) (hs12 : s1 ≠ s2)
    (f1 f2 : Nat → Nat → Int) (e1 e2 : Int) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hdisj_freq : ∀ bu0 bv0, bu0 < 2 ^ m → bv0 < 2 ^ m →
      wht2D m f1 bu0 bv0 = 0 ∨ wht2D m f2 bu0 bv0 = 0)
    (hg_pm1 : ∀ u v, u < 2 ^ m → v < 2 ^ m → f1 u v + f2 u v = 1 ∨ f1 u v + f2 u v = -1)
    (hgsym1 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s1) =
      e1 * pack2D m (fun u v => f1 u v + f2 u v) x)
    (hgsym2 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s2) =
      e2 * pack2D m (fun u v => f1 u v + f2 u v) x) :
    let H := 2 ^ m; let K : Int := (2 : Int) ^ (2 * m)
    ((∀ bu0 bv0, bu0 < H → bv0 < H →
       chi (2 * m) (bu0 + H * bv0) s1 = e1 ∧ chi (2 * m) (bu0 + H * bv0) s2 = e2 →
       ((wht2D m f1 bu0 bv0 + wht2D m f2 bu0 bv0) / 8) % 2 ≠ 0) →
      (2 * K) ∣ sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (if (wht2D m f1 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f1 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0) +
        (if (wht2D m f2 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f2 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0)))) ∧
    ((∀ bu0 bv0, bu0 < H → bv0 < H →
       (16 : Int) ∣ wht2D m f1 bu0 bv0 ∧ (16 : Int) ∣ wht2D m f2 bu0 bv0) →
      (2 * K) ∣ sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (wht2D m f1 bu0 bv0 / 8) ^ 4 + (wht2D m f2 bu0 bv0 / 8) ^ 4))) := by
  dsimp only
  let H : Nat := 2 ^ m; let K : Int := (2 : Int) ^ (2 * m)
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hKeq : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  let g2D : Nat → Nat → Int := fun u v => f1 u v + f2 u v
  let g : Nat → Int := pack2D m g2D
  have hg_wht_add : ∀ bu0 bv0, bu0 < H → bv0 < H →
      wht (2 * m) g (bu0 + H * bv0) = wht2D m f1 bu0 bv0 + wht2D m f2 bu0 bv0 := by
    intro bu0 bv0 hbu0 _
    rw [← wht2D_eq_wht m g2D bu0 bv0 hbu0]
    unfold wht2D g2D; rw [← sumInt_add]; apply sumInt_congr; intro u _
    rw [← sumInt_add]; apply sumInt_congr; intro v _; rw [Int.add_mul, Int.add_mul]
  rcases wht_two_symm_reduce (2 * m) s1 s2 (by omega) hs1 hs2 hs1_ne ⟨hs2_ne, hs12.symm⟩
      e1 e2 he1 he2 g hgsym1 hgsym2 with ⟨gq, hgq_val, _, hsum_red, hred⟩
  have hgq_pm1 : ∀ y, y < 2 ^ (2 * m - 2) → gq y = 1 ∨ gq y = -1 := by
    intro y hy; rcases hgq_val y hy with ⟨x, hx, hgx⟩; rw [hgx]
    dsimp only [g, pack2D, g2D]
    have hxm : x % H < H := Nat.mod_lt x hHpos
    have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
    exact hg_pm1 (x % H) (x / H) hxm hxd
  have h8N : 8 * (2 : Int) ^ (2 * m - 2) = 2 * K := by
    dsimp only [K]; have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h8, ← Int.pow_add]; have h2 : (2 : Int) = 2 ^ 1 := rfl
    conv => rhs; arg 1; rw [h2]
    rw [← Int.pow_add]; congr 1; omega
  constructor
  · -- ODD CASE
    intro hodd
    have hgq_odd : ∀ y, y < 2 ^ (2 * m - 2) → (wht (2 * m - 2) gq y / 2) % 2 ≠ 0 := by
      let ψ : Int → Int := fun w => if (w / 8) % 2 ≠ 0 then 1 else 0
      have hsr_cnt := hsum_red ψ (by simp [ψ])
      -- Step 1: On the LHS, ψ(wht g b) = 1 iff b satisfies the two character conditions!
      have hL_surv : sumInt (2 ^ (2 * m)) (fun b => ψ (wht (2 * m) g b)) =
          sumInt (2 ^ (2 * m)) (fun b =>
            if chi (2 * m) b s1 = e1 ∧ chi (2 * m) b s2 = e2 then (1 : Int) else 0) := by
        apply sumInt_congr; intro b hb
        have hbm : b % H < H := Nat.mod_lt b hHpos
        have hbd : b / H < H := by rw [hKeq] at hb; exact Nat.div_lt_of_lt_mul hb
        have hb_eq : b = b % H + H * (b / H) := by have := Nat.div_add_mod b H; omega
        have hrc := hred b hb
        dsimp only [ψ]
        by_cases hc : chi (2 * m) b s1 = e1 ∧ chi (2 * m) b s2 = e2
        · have hc' : chi (2 * m) (b % H + H * (b / H)) s1 = e1 ∧
              chi (2 * m) (b % H + H * (b / H)) s2 = e2 := by rwa [← hb_eq]
          have ho := hodd (b % H) (b / H) hbm hbd hc'
          rw [hb_eq, hg_wht_add (b % H) (b / H) hbm hbd]; simp [ho, hc']
        · simp only [hc, ↓reduceIte] at hrc ⊢; rw [hrc]; simp
      -- Step 2: Count surviving b via character orthogonality: 4 * #surv = 2^(2m) = 4 * 2^(2m-2)!
      have hcnt4 : 4 * sumInt (2 ^ (2 * m)) (fun b =>
            if chi (2 * m) b s1 = e1 ∧ chi (2 * m) b s2 = e2 then (1 : Int) else 0) =
          (2 : Int) ^ (2 * m) := by
        rw [← sumInt_mul_left]
        have hpt : ∀ b, b < 2 ^ (2 * m) →
            4 * (if chi (2 * m) b s1 = e1 ∧ chi (2 * m) b s2 = e2 then (1 : Int) else 0) =
            1 + e1 * chi (2 * m) b s1 + e2 * chi (2 * m) b s2 +
              e1 * e2 * chi (2 * m) b (s1 ^^^ s2) := by
          intro b _
          rw [chi_xor_right (2 * m) b s1 s2]
          have hc1 : chi (2 * m) b s1 = 1 ∨ chi (2 * m) b s1 = -1 := by unfold chi signBit; split <;> simp
          have hc2 : chi (2 * m) b s2 = 1 ∨ chi (2 * m) b s2 = -1 := by unfold chi signBit; split <;> simp
          rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;>
          rcases he1 with he1' | he1' <;> rcases he2 with he2' | he2' <;>
            simp [hc1, hc2, he1', he2']
        rw [sumInt_congr hpt]
        simp only [sumInt_add, sumInt_mul_left]
        have hs12_xor_ne : s1 ^^^ s2 ≠ 0 := by
          intro h; apply hs12
          rw [← xor_cancel_right s1 s2, h, Nat.zero_xor]
        rw [sumInt_const, Int.mul_one,
            sumInt_chi_orthog (2 * m) s1 hs1,
            sumInt_chi_orthog (2 * m) s2 hs2,
            sumInt_chi_orthog (2 * m) (s1 ^^^ s2) (xor_lt_two_pow hs1 hs2)]
        simp [hs1_ne, hs2_ne, hs12_xor_ne]
      have hK4 : (2 : Int) ^ (2 * m) = 4 * (2 : Int) ^ (2 * m - 2) := by
        have h4 : (4 : Int) = 2 ^ 2 := rfl
        rw [h4, ← Int.pow_add]; congr 1; omega
      have hR_cnt : sumInt (2 ^ (2 * m - 2)) (fun z => ψ (4 * wht (2 * m - 2) gq z)) =
          (2 : Int) ^ (2 * m - 2) := by omega
      -- Step 3: Every term in the sum is ≤ 1 and the sum equals 2^(2m-2), so EVERY term is 1!
      have hdiff0 : sumInt (2 ^ (2 * m - 2)) (fun z => 1 - ψ (4 * wht (2 * m - 2) gq z)) = 0 := by
        rw [sumInt_sub, sumInt_const, Int.mul_one, hR_cnt]
        push_cast; omega
      intro y hy
      have hnn : ∀ z, z < 2 ^ (2 * m - 2) → 0 ≤ 1 - ψ (4 * wht (2 * m - 2) gq z) := by
        intro z _; dsimp only [ψ]; split <;> omega
      have hle := sumInt_mem_le_of_nonneg (2 ^ (2 * m - 2))
        (fun z => 1 - ψ (4 * wht (2 * m - 2) gq z)) y hy hnn
      have hy0 : 1 - ψ (4 * wht (2 * m - 2) gq y) = 0 := by have := hnn y hy; omega
      dsimp only [ψ] at hy0
      rcases wht_pm1_div2 (2 * m - 2) (by omega) gq hgq_pm1 y with ⟨q, hq⟩
      have hd8 : (4 * wht (2 * m - 2) gq y) / 8 = wht (2 * m - 2) gq y / 2 := by rw [hq]; omega
      rw [hd8] at hy0
      intro hnot; simp [hnot] at hy0
    -- Connect sum over (bu0, bv0) to sum over y via hsum_red!
    let φ : Int → Int := fun w => if (w / 8) % 2 ≠ 0 then ((w / 8) ^ 2 - 1) ^ 2 else 0
    have hsr := hsum_red φ (by simp [φ])
    have hL : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (if (wht2D m f1 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f1 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0) +
        (if (wht2D m f2 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f2 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0))) =
        sumInt (2 ^ (2 * m)) (fun b => φ (wht (2 * m) g b)) := by
      conv => rhs; rw [hKeq, sumInt_mul_split, sumInt_swap]
      apply sumInt_congr; intro bu0 hbu0
      apply sumInt_congr; intro bv0 hbv0
      rw [hg_wht_add bu0 bv0 hbu0 hbv0]; dsimp only [φ]
      rcases hdisj_freq bu0 bv0 hbu0 hbv0 with h0 | h0 <;> rw [h0] <;> simp
    have hR : sumInt (2 ^ (2 * m - 2)) (fun y => φ (4 * wht (2 * m - 2) gq y)) =
        sumInt (2 ^ (2 * m - 2)) (fun y => ((wht (2 * m - 2) gq y / 2) ^ 2 - 1) ^ 2) := by
      apply sumInt_congr; intro y hy; dsimp only [φ]
      rcases wht_pm1_div2 (2 * m - 2) (by omega) gq hgq_pm1 y with ⟨q, hq⟩
      have hd8 : (4 * wht (2 * m - 2) gq y) / 8 = wht (2 * m - 2) gq y / 2 := by rw [hq]; omega
      rw [hd8]; simp [hgq_odd y hy]
    have hcnt_odd : (sumInt (2 ^ (2 * m - 2)) (fun x => if gq x = -1 then (1 : Int) else 0)) % 2 = 1 := by
      have hp := wht_pm1_half_parity (2 * m - 2) (by omega) gq hgq_pm1 0 (Nat.two_pow_pos _)
      have ho := hgq_odd 0 (Nat.two_pow_pos _); omega
    rw [hL, hsr, hR, ← h8N]
    exact pm1_wht_odd_star (2 * m - 2) (by omega) gq hgq_pm1 hcnt_odd
  · -- EVEN CASE
    intro hev
    let φ : Int → Int := fun w => (w / 8) ^ 4
    have hsr := hsum_red φ (by simp [φ])
    have hL : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (wht2D m f1 bu0 bv0 / 8) ^ 4 + (wht2D m f2 bu0 bv0 / 8) ^ 4)) =
        sumInt (2 ^ (2 * m)) (fun b => φ (wht (2 * m) g b)) := by
      conv => rhs; rw [hKeq, sumInt_mul_split, sumInt_swap]
      apply sumInt_congr; intro bu0 hbu0
      apply sumInt_congr; intro bv0 hbv0
      rw [hg_wht_add bu0 bv0 hbu0 hbv0]; dsimp only [φ]
      rcases hdisj_freq bu0 bv0 hbu0 hbv0 with h0 | h0 <;> rw [h0] <;> simp
    have hR : sumInt (2 ^ (2 * m - 2)) (fun y => φ (4 * wht (2 * m - 2) gq y)) =
        sumInt (2 ^ (2 * m - 2)) (fun y => (wht (2 * m - 2) gq y / 2) ^ 4) := by
      apply sumInt_congr; intro y hy; dsimp only [φ]
      rcases wht_pm1_div2 (2 * m - 2) (by omega) gq hgq_pm1 y with ⟨q, hq⟩
      have hd8 : (4 * wht (2 * m - 2) gq y) / 8 = wht (2 * m - 2) gq y / 2 := by rw [hq]; omega
      rw [hd8]
    have hgq_ev : ∀ y, y < 2 ^ (2 * m - 2) → (wht (2 * m - 2) gq y / 2) % 2 = 0 := by
      let ψ : Int → Int := fun w => (w / 8) % 2
      have hsr2 := hsum_red ψ (by simp [ψ])
      have hL0 : sumInt (2 ^ (2 * m)) (fun b => ψ (wht (2 * m) g b)) = 0 := by
        rw [hKeq, sumInt_mul_split, sumInt_swap]
        have hpt : ∀ bu0 bv0, bu0 < H → bv0 < H → ψ (wht (2 * m) g (bu0 + H * bv0)) = 0 := by
          intro bu0 bv0 hbu0 hbv0; dsimp only [ψ]
          rw [hg_wht_add bu0 bv0 hbu0 hbv0]
          rcases (hev bu0 bv0 hbu0 hbv0).1 with ⟨q1, hq1⟩
          rcases (hev bu0 bv0 hbu0 hbv0).2 with ⟨q2, hq2⟩
          rw [hq1, hq2]; omega
        rw [sumInt_congr (fun bu0 hbu0 => sumInt_congr (fun bv0 hbv0 => hpt bu0 bv0 hbu0 hbv0)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const H 0)]
        simpa using sumInt_const H 0
      rw [hL0] at hsr2
      intro y hy
      have hnonneg : ∀ z, z < 2 ^ (2 * m - 2) → 0 ≤ ψ (4 * wht (2 * m - 2) gq z) := fun z _ => by
        dsimp only [ψ]; omega
      have hle := sumInt_mem_le_of_nonneg (2 ^ (2 * m - 2))
        (fun z => ψ (4 * wht (2 * m - 2) gq z)) y hy hnonneg
      have hterm0 : ψ (4 * wht (2 * m - 2) gq y) = 0 := by have := hnonneg y hy; omega
      dsimp only [ψ] at hterm0
      rcases wht_pm1_div2 (2 * m - 2) (by omega) gq hgq_pm1 y with ⟨q, hq⟩
      have hd8 : (4 * wht (2 * m - 2) gq y) / 8 = wht (2 * m - 2) gq y / 2 := by rw [hq]; omega
      rw [hd8] at hterm0; exact hterm0
    have hcnt_ev : (2 : Int) ∣ sumInt (2 ^ (2 * m - 2)) (fun x => if gq x = -1 then (1 : Int) else 0) := by
      have hp := wht_pm1_half_parity (2 * m - 2) (by omega) gq hgq_pm1 0 (Nat.two_pow_pos _)
      have he := hgq_ev 0 (Nat.two_pow_pos _)
      exact Int.dvd_of_emod_eq_zero (by omega)
    rw [hL, hsr, hR, ← h8N]
    exact pm1_wht_even_star (2 * m - 2) (by omega) gq hgq_pm1 hcnt_ev

-- ============================================================================
-- SECTION 3: FAMILY 3 COMPLETE INDUCTIVE STEP (`ap % 2 = aq % 2`, NON-CORNER)
-- ============================================================================

private def all1_g (f : Nat → Bool) : Bool := f 0 && f 1
private def all2_g (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3
private theorem all1_g_s {f : Nat → Bool} (h : all1_g f = true) {x : Nat} (hx : x < 2) : f x = true := by
  unfold all1_g at h; rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp_all
private theorem all2_g_s {f : Nat → Bool} (h : all2_g f = true) {x : Nat} (hx : x < 4) : f x = true := by
  unfold all2_g at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> simp_all

/-- Pure-kernel 512-state check: in Family 3 (`ap4 = d0 + 2*ap1`, `aq4 = d0 + 2*aq1`),
    `J4sum` at `(0, 1 - d0, 0, 1)` takes values in `{-2, 0, +2}` (even!). -/
private def check_f3_J01_all : Bool :=
  all1_g fun d0 => all1_g fun ap1 => all1_g fun aq1 =>
  all1_g fun u1 => all1_g fun v1 => all2_g fun P0 => all2_g fun P1 =>
    let j := J4sum P0 P1 u1 v1 (d0 + 2 * ap1) (d0 + 2 * aq1) 0 (1 - d0) 0 1
    decide (j = 0 ∨ j = 2 ∨ j = -2)

private theorem check_f3_J01_all_true : check_f3_J01_all = true := rfl

theorem J4sum_f3_01_val (d0 ap1 aq1 u4 v4 P0 P1 : Nat)
    (hd0 : d0 < 2) (hap1 : ap1 < 2) (haq1 : aq1 < 2) :
    let j := J4sum P0 P1 u4 v4 (d0 + 2 * ap1) (d0 + 2 * aq1) 0 (1 - d0) 0 1
    j = 0 ∨ j = 2 ∨ j = -2 := by
  dsimp only
  rw [J4sum_reduce P0 P1 u4 v4 _ _ 0 (1 - d0) 0 1]
  have h := check_f3_J01_all_true; unfold check_f3_J01_all at h
  have h := all1_g_s h hd0; have h := all1_g_s h hap1; have h := all1_g_s h haq1
  have h := all1_g_s h (by omega : u4 % 2 < 2); have h := all1_g_s h (by omega : v4 % 2 < 2)
  have h := all2_g_s h (by omega : P0 % 4 < 4); have h := all2_g_s h (by omega : P1 % 4 < 4)
  have hd := of_decide_eq_true h
  rcases signBit_cases (P0 / 4 + P1 / 4) with hs | hs
  · rw [signBit_eq_pm1] at hs; rw [hs]; rcases hd with hd | hd | hd <;> rw [hd] <;> simp
  · rw [signBit_eq_pm1] at hs; rw [hs]; rcases hd with hd | hd | hd <;> rw [hd] <;> simp

/-- Helper: `chi r 1 u = signBit (u % 2)` for `r ≥ 1`. -/
theorem chi_one_left (r u : Nat) (hr : r ≥ 1) : chi r 1 u = signBit (u % 2) := by
  have h := chi_pow2 r 0 u (by omega)
  simpa [bit] using h

/-- Helper: `x ∈ {-2, 0, +2}` from `x.natAbs = 0 ∨ x.natAbs = 2`. -/
theorem int_val_02_of_natAbs {x : Int} (h : x.natAbs = 0 ∨ x.natAbs = 2) : x = 0 ∨ x = 2 ∨ x = -2 := by
  omega

/-- Helper: `4 * (if x ≠ 0 then 1 else 0) = x ^ 2` for `x ∈ {-2, 0, +2}`. -/
theorem four_ind_eq_sq {x : Int} (h : x = 0 ∨ x = 2 ∨ x = -2) :
    4 * (if x ≠ 0 then (1 : Int) else 0) = x ^ 2 := by
  rcases h with rfl | rfl | rfl <;> decide

/-- Helper: `(if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) = 1` when `a, b ∈ {-2, 0, +2}` and `|a| + |b| = 2`. -/
theorem ind_add_eq_one_of_natAbs_two {a b : Int}
    (ha : a = 0 ∨ a = 2 ∨ a = -2) (hb : b = 0 ∨ b = 2 ∨ b = -2) (h : a.natAbs + b.natAbs = 2) :
    (if a ≠ 0 then (1 : Int) else 0) + (if b ≠ 0 then (1 : Int) else 0) = 1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- Helper: `sumInt (2*H) (fun bu => sumInt (2*H) (fun bv => G bu bv))` splits into the 4 top-bit quadrants! -/
theorem sumInt2D_topbit (H : Nat) (G : Nat → Nat → Int) :
    sumInt (2 * H) (fun bu => sumInt (2 * H) (fun bv => G bu bv)) =
    sumInt H (fun bu0 => sumInt H (fun bv0 =>
      G bu0 bv0 + G (bu0 + H) bv0 + G bu0 (bv0 + H) + G (bu0 + H) (bv0 + H))) := by
  have h1 : ∀ (F : Nat → Int), sumInt (2 * H) F = sumInt H (fun i => F i + F (i + H)) := by
    intro F; rw [sumInt_double]; apply sumInt_congr; intro i _; rw [Nat.add_comm]
  rw [h1]
  have h2 : ∀ bu0, sumInt (2 * H) (fun bv => G bu0 bv) + sumInt (2 * H) (fun bv => G (bu0 + H) bv) =
      sumInt H (fun bv0 => G bu0 bv0 + G (bu0 + H) bv0 + G bu0 (bv0 + H) + G (bu0 + H) (bv0 + H)) := by
    intro bu0
    rw [h1 (fun bv => G bu0 bv), h1 (fun bv => G (bu0 + H) bv), ← sumInt_add]
    apply sumInt_congr; intro bv0 _; omega
  exact sumInt_congr (fun bu0 _ => h2 bu0)

/-- Exact Family-3 secondary `G_16` symmetry: for `ap % 2 = aq % 2 = d0`, `sig < 2`, `t = (d0 + sig) % 2`,
    and ALL `u, v < R = 2^(k-2)`:
    `Fmode k ap aq sig t (u ^^^ H) (v ^^^ H) = signBit (ap / 2 % 2 + aq / 2 % 2) * Fmode k ap aq sig t u v`! -/
theorem Fmode_f3_sec_HH (k ap aq sig u v : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hpar : ap % 2 = aq % 2) (hsig : sig < 2)
    (hu : u < 2 ^ (k - 2)) (hv : v < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3)
    let t := (ap % 2 + sig) % 2
    Fmode k ap aq sig t (u ^^^ H) (v ^^^ H) =
      signBit (ap / 2 % 2 + aq / 2 % 2) * Fmode k ap aq sig t u v := by
  dsimp only
  let H : Nat := 2 ^ (k - 3); let R : Nat := 2 ^ (k - 2)
  let d0 : Nat := ap % 2; let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  let t : Nat := (d0 + sig) % 2
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
    have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hHpos : 0 < H := Nat.two_pow_pos (k - 3)
  have hap4 : ap % 4 = d0 + 2 * ap1 := by dsimp only [d0, ap1]; omega
  have haq4 : aq % 4 = d0 + 2 * aq1 := by dsimp only [d0, aq1]; omega
  have hbase : ∀ u0 v0, u0 < H → v0 < H →
      Fmode k ap aq sig t (u0 + H) (v0 + H) = signBit (ap1 + aq1) * Fmode k ap aq sig t u0 v0 := by
    intro u0 v0 hu0 hv0
    rw [Fmode_eq_modeVal8 k ap aq sig t (u0 + H) (v0 + H) (by omega),
        Fmode_eq_modeVal8 k ap aq sig t u0 v0 (by omega)]
    have hxu : (u0 + H) ^^^ ap = (u0 ^^^ ap) + H := by
      have h := xor_add_mul_pow (r := k - 3) (a1 := u0) (b1 := 1) (a2 := ap) (b2 := 0) hu0 hap
      simpa using h
    have hxv : (v0 + H) ^^^ aq = (v0 ^^^ aq) + H := by
      have h := xor_add_mul_pow (r := k - 3) (a1 := v0) (b1 := 1) (a2 := aq) (b2 := 0) hv0 haq
      simpa using h
    rw [hxu, hxv]
    have hp0 := P_val_shift_H k u0 v0 1 1 (by omega)
    have hp1 := P_val_shift_H k (u0 ^^^ ap) (v0 ^^^ aq) 1 1 (by omega)
    simp only [Nat.mul_one, Nat.one_mul] at hp0 hp1
    rw [hp0, hp1, xor_mod4_eq_xor2 u0 ap, xor_mod4_eq_xor2 v0 aq, hap4, haq4]
    have hL := (thm_F_L2c_offdiag_G16 d0 ap1 aq1 sig (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8)
      (by omega) (by omega) (by omega) hsig).1
    have hP0 : P_val k u0 v0 % 8 % 8 = P_val k u0 v0 % 8 := Nat.mod_mod _ 8
    have hP1 : P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8 % 8 = P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8 := Nat.mod_mod _ 8
    rw [hP0, hP1] at hL
    rw [signBit_eq_pm1]; exact hL
  have hxorH : ∀ w, w < R → (w < H ∧ w ^^^ H = w + H) ∨ (H ≤ w ∧ w ^^^ H = w - H) := by
    intro w hw
    by_cases h : w < H
    · left; refine ⟨h, ?_⟩
      have := xor_add_mul_pow (r := k - 3) (a1 := w) (b1 := 0) (a2 := 0) (b2 := 1) h hHpos
      simpa [H] using this
    · right; refine ⟨by omega, ?_⟩
      have hw0 : w - H < H := by omega
      have hw_eq : w = (w - H) + H * 1 := by omega
      have := xor_add_mul_pow (r := k - 3) (a1 := w - H) (b1 := 1) (a2 := 0) (b2 := 1) hw0 hHpos
      rw [← hw_eq] at this; simpa [H] using this
  have hs_sq : signBit (ap1 + aq1) * signBit (ap1 + aq1) = 1 := signBit_sq _
  have hcross : ∀ u0 v0, u0 < H → v0 < H →
      Fmode k ap aq sig t u0 (v0 + H) = signBit (ap1 + aq1) * Fmode k ap aq sig t (u0 + H) v0 := by
    intro u0 v0 hu0 hv0
    have hR1 : R - 1 = (H - 1) + H * 1 := by omega
    have hu_bar1 : (u0 + H) ^^^ (R - 1) = u0 ^^^ (H - 1) := by
      have h := xor_add_mul_pow (r := k - 3) (a1 := u0) (b1 := 1) (a2 := H - 1) (b2 := 1) hu0 (by omega)
      have h11 : (1 : Nat) ^^^ 1 = 0 := rfl
      rw [← hR1, h11] at h; simpa [H] using h
    have hu_bar2 : ((u0 ^^^ (H - 1)) + H) ^^^ (R - 1) = u0 := by
      have h := xor_add_mul_pow (r := k - 3) (a1 := u0 ^^^ (H - 1)) (b1 := 1) (a2 := H - 1) (b2 := 1)
        (xor_lt_two_pow hu0 (by omega)) (by omega)
      have h11 : (1 : Nat) ^^^ 1 = 0 := rfl
      rw [← hR1, h11, xor_cancel_right] at h; simpa [H] using h
    have hux_lt : u0 ^^^ (H - 1) < H := xor_lt_two_pow hu0 (by omega)
    have hapR : ap < R := by change ap < H at hap; omega
    have h1 := Fmode_symm_ubar k ap aq sig t (u0 + H) v0 (by omega) hapR (by change u0 + H < R; omega) (by omega)
    have h2 := Fmode_symm_ubar k ap aq sig t ((u0 ^^^ (H - 1)) + H) (v0 + H) (by omega)
      hapR (by change (u0 ^^^ (H - 1)) + H < R; omega) (by omega)
    dsimp only at h1 h2
    rw [hu_bar1] at h1; rw [hu_bar2] at h2
    have h3 := hbase (u0 ^^^ (H - 1)) v0 hux_lt hv0
    have hsym_sq : signBit (t + aq % 2) * signBit (t + aq % 2) = 1 := signBit_sq _
    rw [h2, h3, h1]; grind
  rcases hxorH u hu with ⟨hu0, hux⟩ | ⟨hu1, hux⟩ <;> rcases hxorH v hv with ⟨hv0, hvx⟩ | ⟨hv1, hvx⟩
  · rw [hux, hvx]; exact hbase u v hu0 hv0
  · rw [hux, hvx]
    have hv0 : v - H < H := by omega
    have hveq : v = (v - H) + H := by omega
    have hc := hcross u (v - H) hu0 hv0
    rw [← hveq] at hc
    have hmul : signBit (ap1 + aq1) * Fmode k ap aq sig t u v =
        signBit (ap1 + aq1) * (signBit (ap1 + aq1) * Fmode k ap aq sig t (u + H) (v - H)) :=
      congrArg (signBit (ap1 + aq1) * ·) hc
    rw [← Int.mul_assoc, hs_sq, Int.one_mul] at hmul; exact hmul.symm
  · rw [hux, hvx]
    have hu0 : u - H < H := by omega
    have hueq : u = (u - H) + H := by omega
    have hc := hcross (u - H) v hu0 hv0
    rw [← hueq] at hc; exact hc
  · rw [hux, hvx]
    have hu0 : u - H < H := by omega
    have hv0 : v - H < H := by omega
    have hueq : u = (u - H) + H := by omega
    have hveq : v = (v - H) + H := by omega
    have hb := hbase (u - H) (v - H) hu0 hv0
    rw [← hueq, ← hveq] at hb
    have hmul : signBit (ap1 + aq1) * Fmode k ap aq sig t u v =
        signBit (ap1 + aq1) * (signBit (ap1 + aq1) * Fmode k ap aq sig t (u - H) (v - H)) :=
      congrArg (signBit (ap1 + aq1) * ·) hb
    rw [← Int.mul_assoc, hs_sq, Int.one_mul] at hmul; exact hmul.symm

/-- **FAMILY 3 PART 1 (`family3_sec_G16`)**:
    Secondary modes `(0, d0)` and `(1, 1 - d0)` via the shared `G_16` transversal:
    `32 ∣ W_A`, `32 ∣ W_B`, vanishing outside `isSurvG8`, and `4 * K ∣ ∑ ((W_A/16)^4 + (W_B/16)^4)`! -/
theorem family3_sec_G16 (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (hpar : ap % 2 = aq % 2)
    (hI_dvd : (64 : Int) ∣ I_val k ap aq) :
    let R := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6); let d0 := ap % 2
    (∀ bu bv, bu < R → bv < R →
      (32 : Int) ∣ Wmode k ap aq 0 d0 bu bv ∧ (32 : Int) ∣ Wmode k ap aq 1 (1 - d0) bu bv ∧
      (¬ isSurvG8 k ap aq 0 d0 bu bv → Wmode k ap aq 0 d0 bu bv = 0) ∧
      (¬ isSurvG8 k ap aq 1 (1 - d0) bu bv → Wmode k ap aq 1 (1 - d0) bu bv = 0)) ∧
    (4 * K) ∣ (sumInt R (fun bu => sumInt R (fun bv =>
      (Wmode k ap aq 0 d0 bu bv / 16) ^ 4 + (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4))) := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 : Nat := ap % 2; let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have h64K : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    rw [← Int.pow_add]; congr 1; omega
  have hR2_eq : (R : Int) * (R : Int) = 4 * K := by
    dsimp only [R, r, K]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  have hRge16 : R ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hRR : 2 ^ (2 * r) = R * R := by dsimp only [R]; rw [Nat.two_mul, Nat.pow_add]
  have hapR : ap < R := by change ap < H at hap; omega
  have haqR : aq < R := by change aq < H at haq; omega
  let s1 : Nat := R - 1
  let s2 : Nat := R * (R - 1)
  let s3 : Nat := H + R * H
  let s4 : Nat := ap + R * aq
  have hs1 : s1 < 2 ^ (2 * r) := by dsimp only [s1]; rw [hRR]; have := Nat.mul_le_mul_left R (by omega : 1 ≤ R); omega
  have hs2 : s2 < 2 ^ (2 * r) := by dsimp only [s2]; rw [hRR]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hs3 : s3 < 2 ^ (2 * r) := by
    dsimp only [s3]; rw [hRR]
    have h1 : R * (H + 1) ≤ R * R := Nat.mul_le_mul_left R (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1; omega
  have hs4 : s4 < 2 ^ (2 * r) := by
    dsimp only [s4]; rw [hRR]
    have h1 : R * (aq + 1) ≤ R * R := Nat.mul_le_mul_left R (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1; omega
  have hind : ∀ c1 c2 c3 c4 : Nat, c1 < 2 → c2 < 2 → c3 < 2 → c4 < 2 →
      (c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4) = 0 →
      c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c1 c2 c3 c4 hc1 hc2 hc3 hc4 hzero
    have hsplit : c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4 =
        (c1 * (R - 1) ^^^ c3 * H ^^^ c4 * ap) + R * (c2 * (R - 1) ^^^ c3 * H ^^^ c4 * aq) := by
      have h1 : c1 * s1 = (c1 * (R - 1)) + R * 0 := by dsimp only [s1]; omega
      have h2 : c2 * s2 = 0 + R * (c2 * (R - 1)) := by dsimp only [s2]; grind
      have h3 : c3 * s3 = c3 * H + R * (c3 * H) := by dsimp only [s3]; grind
      have h4 : c4 * s4 = c4 * ap + R * (c4 * aq) := by dsimp only [s4]; grind
      have ha1 : c1 * (R - 1) < R := by rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;> omega
      have ha3 : c3 * H < R := by rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;> omega
      have ha4 : c4 * ap < R := by rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;> omega
      conv => lhs; rw [h1, h2, xor_add_mul_pow (r := r) ha1 (by omega : 0 < R), Nat.xor_zero, Nat.zero_xor,
          h3, xor_add_mul_pow (r := r) ha1 ha3,
          h4, xor_add_mul_pow (r := r) (xor_lt_two_pow ha1 ha3) ha4]
    rw [hsplit] at hzero
    have hu0 : c1 * (R - 1) ^^^ c3 * H ^^^ c4 * ap = 0 := by omega
    have hv0 : c2 * (R - 1) ^^^ c3 * H ^^^ c4 * aq = 0 := by
      have hmul0 : R * (c2 * (R - 1) ^^^ c3 * H ^^^ c4 * aq) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hmul0 with hR0 | hq0
      · omega
      · exact hq0
    have hR1 : R - 1 = (H - 1) + H * 1 := by omega
    have hsub : ∀ (a b c : Nat), a < 2 → b < 2 → c < 2 → ∀ z, z < H →
        a * (R - 1) ^^^ b * H ^^^ c * z = (a * (H - 1) ^^^ c * z) + H * (a ^^^ b) := by
      intro a b c ha hb hc z hz
      have hA : a * (R - 1) = a * (H - 1) + H * a := by rw [hR1]; grind
      have hB : b * H = 0 + H * b := by grind
      have hC : c * z = c * z + H * 0 := by omega
      have haH : a * (H - 1) < H := by rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
      have hcH : c * z < H := by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega
      conv => lhs; rw [hA, hB, xor_add_mul_pow (r := m) haH hHpos, Nat.xor_zero,
          hC, xor_add_mul_pow (r := m) haH hcH, Nat.xor_zero]
    rw [hsub c1 c3 c4 hc1 hc3 hc4 ap hap] at hu0
    rw [hsub c2 c3 c4 hc2 hc3 hc4 aq haq] at hv0
    have h13 : c1 ^^^ c3 = 0 := by
      have hm : H * (c1 ^^^ c3) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hm with h0 | h0
      · omega
      · exact h0
    have h23 : c2 ^^^ c3 = 0 := by
      have hm : H * (c2 ^^^ c3) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hm with h0 | h0
      · omega
      · exact h0
    have hc13 : c1 = c3 := by rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;> rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;> simp_all
    have hc23 : c2 = c3 := by rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl <;> rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;> simp_all
    rw [hc13] at hu0 ⊢; rw [hc23] at hv0 ⊢
    have hu_lo : c3 * (H - 1) ^^^ c4 * ap = 0 := by omega
    have hv_lo : c3 * (H - 1) ^^^ c4 * aq = 0 := by omega
    rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;>
    rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [Nat.zero_mul, Nat.zero_xor, Nat.one_mul] at hu_lo hv_lo
      exact False.elim (hnc ⟨Or.inl hu_lo, Or.inl hv_lo⟩)
    · simp only [Nat.one_mul, Nat.zero_mul, Nat.xor_zero] at hu_lo; omega
    · simp only [Nat.one_mul] at hu_lo hv_lo
      rw [Nat.xor_comm] at hu_lo hv_lo
      have hpH : ap = H - 1 := by rw [← xor_cancel_right ap (H - 1), hu_lo, Nat.zero_xor]
      have hqH : aq = H - 1 := by rw [← xor_cancel_right aq (H - 1), hv_lo, Nat.zero_xor]
      exact False.elim (hnc ⟨Or.inr hpH, Or.inr hqH⟩)
  rcases wht_four_symm_transversal (2 * r) s1 s2 s3 s4 (by omega) hs1 hs2 hs3 hs4 hind with
    ⟨emb, _, hspec⟩
  have hsym_sec : ∀ sig, sig < 2 →
      let t := (d0 + sig) % 2
      let f := pack2D r (Fmode k ap aq sig t)
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s1) = signBit (t + aq % 2) * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s2) = signBit (t + ap % 2) * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s3) = signBit (ap1 + aq1) * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s4) = signBit (sig * t) * f x) := by
    intro sig hsig; dsimp only
    have hRpos : 0 < R := Nat.two_pow_pos r
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxm : x % R < R := Nat.mod_lt x hRpos
      have hx_eq : x = x % R + R * (x / R) := by have := Nat.div_add_mod x R; omega
      have hxor : x ^^^ s1 = (x % R ^^^ (R - 1)) + R * (x / R) := by
        conv => lhs; arg 1; rw [hx_eq]
        have : s1 = (R - 1) + R * 0 := by dsimp only [s1]; omega
        conv => lhs; arg 2; rw [this]
        rw [xor_add_mul_pow (r := r) hxm (by omega), Nat.xor_zero]
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm (by omega)),
        add_mul_pow_div (xor_lt_two_pow hxm (by omega))]
      exact Fmode_symm_ubar k ap aq sig _ (x % R) (x / R) (by omega) hapR hxm (by omega)
    · intro x hx
      have hxm : x % R < R := Nat.mod_lt x hRpos
      have hxd : x / R < R := by rw [hRR] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % R + R * (x / R) := by have := Nat.div_add_mod x R; omega
      have hxor : x ^^^ s2 = x % R + R * (x / R ^^^ (R - 1)) := by
        conv => lhs; arg 1; rw [hx_eq]
        have : s2 = 0 + R * (R - 1) := by dsimp only [s2]; omega
        conv => lhs; arg 2; rw [this]
        rw [xor_add_mul_pow (r := r) hxm hRpos, Nat.xor_zero]
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod hxm, add_mul_pow_div hxm]
      exact Fmode_symm_vbar k ap aq sig _ (x % R) (x / R) (by omega) haqR hxd (by omega)
    · intro x hx
      have hxm : x % R < R := Nat.mod_lt x hRpos
      have hxd : x / R < R := by rw [hRR] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % R + R * (x / R) := by have := Nat.div_add_mod x R; omega
      have hxor : x ^^^ s3 = (x % R ^^^ H) + R * (x / R ^^^ H) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := r) hxm (by omega : H < R)
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm (by omega)),
        add_mul_pow_div (xor_lt_two_pow hxm (by omega))]
      exact Fmode_f3_sec_HH k ap aq sig (x % R) (x / R) hk hap haq hpar hsig hxm hxd
    · intro x hx
      have hxm : x % R < R := Nat.mod_lt x hRpos
      have hx_eq : x = x % R + R * (x / R) := by have := Nat.div_add_mod x R; omega
      have hxor : x ^^^ s4 = (x % R ^^^ ap) + R * (x / R ^^^ aq) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := r) hxm hapR
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm hapR),
        add_mul_pow_div (xor_lt_two_pow hxm hapR)]
      exact Fmode_symm_shift k ap aq sig _ (x % R) (x / R) (by omega)
  have hA_sym := hsym_sec 0 (by decide)
  have hB_sym := hsym_sec 1 (by decide)
  have ht0 : (d0 + 0) % 2 = d0 := by dsimp only [d0]; omega
  have ht1 : (d0 + 1) % 2 = 1 - d0 := by dsimp only [d0]; omega
  rw [ht0] at hA_sym; rw [ht1] at hB_sym
  let fA := pack2D r (Fmode k ap aq 0 d0)
  let fB := pack2D r (Fmode k ap aq 1 (1 - d0))
  let fAq := fun y => fA (emb y)
  let fBq := fun y => fB (emb y)
  rcases hspec _ _ _ _ (signBit_cases _) (signBit_cases _) (signBit_cases _) (signBit_cases _)
      fA hA_sym.1 hA_sym.2.1 hA_sym.2.2.1 hA_sym.2.2.2 with ⟨hAsq, hAG, hApt⟩
  rcases hspec _ _ _ _ (signBit_cases _) (signBit_cases _) (signBit_cases _) (signBit_cases _)
      fB hB_sym.1 hB_sym.2.1 hB_sym.2.2.1 hB_sym.2.2.2 with ⟨hBsq, hBG, hBpt⟩
  have hsupp_pack : ∀ sig t,
      sumInt (2 ^ (2 * r)) (fun x => pack2D r (Fmode k ap aq sig t) x * pack2D r (Fmode k ap aq sig t) x) =
      sumInt R (fun u => sumInt R (fun v => Fmode k ap aq sig t u v * Fmode k ap aq sig t u v)) := by
    intro sig t
    rw [hRR, sumInt_mul_split, sumInt_swap]
    apply sumInt_congr; intro u hu; apply sumInt_congr; intro v _
    dsimp only [pack2D]; rw [add_mul_pow_mod hu, add_mul_pow_div hu]
  have hAsupp := Fmode_supp_eq k ap aq 0 d0 (by omega)
  have hBsupp := Fmode_supp_eq k ap aq 1 (1 - d0) (by omega)
  dsimp only at hAsupp hBsupp
  rw [← hsupp_pack 0 d0, hAsq, hR2_eq] at hAsupp
  rw [← hsupp_pack 1 (1 - d0), hBsq, hR2_eq] at hBsupp
  have hsd1 : signBit (1 - d0) = - signBit d0 := by
    rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd <;> rw [hd] <;> decide
  rw [hsd1] at hBsupp
  change 2 * (16 * sumInt (2 ^ (2 * r - 4)) (fun y => fAq y * fAq y)) = 4 * K + signBit d0 * I_val k ap aq at hAsupp
  change 2 * (16 * sumInt (2 ^ (2 * r - 4)) (fun y => fBq y * fBq y)) = 4 * K + -signBit d0 * I_val k ap aq at hBsupp
  rcases hI_dvd with ⟨qI, hqI⟩
  rcases h64K with ⟨qK, hqK⟩
  have h2_fAq : (2 : Int) ∣ sumInt (2 ^ (2 * r - 4)) (fun y => fAq y * fAq y) := by
    apply Int.dvd_of_emod_eq_zero
    rcases signBit_cases d0 with hs | hs <;> rw [hs, hqI, hqK] at hAsupp <;> omega
  have h2_fBq : (2 : Int) ∣ sumInt (2 ^ (2 * r - 4)) (fun y => fBq y * fBq y) := by
    apply Int.dvd_of_emod_eq_zero
    rcases signBit_cases d0 with hs | hs <;> rw [hs, hqI, hqK] at hBsupp <;> omega
  have hbal : (4 : Int) ∣ sumInt (2 ^ (2 * r - 4)) (fun y => fAq y * fAq y - fBq y * fBq y) := by
    rw [sumInt_sub]; apply Int.dvd_of_emod_eq_zero
    rcases signBit_cases d0 with hs | hs <;> rw [hs, hqI] at hAsupp hBsupp <;> omega
  have hfval : ∀ sig t u v, Fmode k ap aq sig t u v = 0 ∨ Fmode k ap aq sig t u v = 1 ∨ Fmode k ap aq sig t u v = -1 := by
    intro sig t u v; unfold Fmode; dsimp only; split
    · rcases signBit_cases _ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl rfl
  have hfAq_val : ∀ y, y < 2 ^ (2 * r - 4) → fAq y = 0 ∨ fAq y = 1 ∨ fAq y = -1 := fun y _ => hfval _ _ _ _
  have hfBq_val : ∀ y, y < 2 ^ (2 * r - 4) → fBq y = 0 ∨ fBq y = 1 ∨ fBq y = -1 := fun y _ => hfval _ _ _ _
  have hpart : ∀ y, y < 2 ^ (2 * r - 4) → fAq y * fAq y + fBq y * fBq y = 1 := by
    intro y _; dsimp only [fAq, fBq, fA, fB, pack2D]; unfold Fmode; dsimp only
    have hne : d0 ≠ 1 - d0 := by omega
    by_cases hc : (multBit (k - 1) (emb y % 2 ^ r) (emb y / 2 ^ r) +
        multBit (k - 1) (emb y % 2 ^ r ^^^ ap) (emb y / 2 ^ r ^^^ aq)) % 2 = d0
    · simp only [hc, hne, ↓reduceIte]; rw [signBit_sq]; omega
    · have hc2 : (multBit (k - 1) (emb y % 2 ^ r) (emb y / 2 ^ r) +
          multBit (k - 1) (emb y % 2 ^ r ^^^ ap) (emb y / 2 ^ r ^^^ aq)) % 2 = 1 - d0 := by omega
      simp only [hc2, hne.symm, ↓reduceIte]; rw [signBit_sq]; omega
  constructor
  · intro bu bv hbu hbv
    change bu < R at hbu; change bv < R at hbv
    have hbv_lt : bu + R * bv < 2 ^ (2 * r) := by
      rw [hRR]; have h1 : R * (bv + 1) ≤ R * R := Nat.mul_le_mul_left R (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hWA_eq : Wmode k ap aq 0 d0 bu bv = wht (2 * r) fA (bu + R * bv) := wht2D_eq_wht r _ bu bv hbu
    have hWB_eq : Wmode k ap aq 1 (1 - d0) bu bv = wht (2 * r) fB (bu + R * bv) := wht2D_eq_wht r _ bu bv hbu
    have h32A : (32 : Int) ∣ Wmode k ap aq 0 d0 bu bv := by
      rw [hWA_eq]; have hpt := hApt (bu + R * bv) hbv_lt
      split at hpt
      · rcases hpt with ⟨y, _, hw⟩; rw [hw]
        have hp := wht_zero_pm1_parity (2 * r - 4) fAq hfAq_val y
        rcases h2_fAq with ⟨q, hq⟩; rw [hq] at hp
        have hev : wht (2 * r - 4) fAq y % 2 = 0 := by omega
        exact ⟨wht (2 * r - 4) fAq y / 2, by dsimp only [fAq] at hev ⊢; omega⟩
      · rw [hpt]; exact ⟨0, by omega⟩
    have h32B : (32 : Int) ∣ Wmode k ap aq 1 (1 - d0) bu bv := by
      rw [hWB_eq]; have hpt := hBpt (bu + R * bv) hbv_lt
      split at hpt
      · rcases hpt with ⟨y, _, hw⟩; rw [hw]
        have hp := wht_zero_pm1_parity (2 * r - 4) fBq hfBq_val y
        rcases h2_fBq with ⟨q, hq⟩; rw [hq] at hp
        have hev : wht (2 * r - 4) fBq y % 2 = 0 := by omega
        exact ⟨wht (2 * r - 4) fBq y / 2, by dsimp only [fBq] at hev ⊢; omega⟩
      · rw [hpt]; exact ⟨0, by omega⟩
    exact ⟨h32A, h32B,
      fun hns => Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 d0 bu bv (by omega) hapR haqR (by omega) hns,
      fun hns => Wmode_eq_zero_of_not_isSurvG8 k ap aq 1 (1 - d0) bu bv (by omega) hapR haqR (by omega) hns⟩
  · let G : Int → Int := fun w => (w / 16) ^ 4
    have hA4 := hAG G (by simp [G])
    have hB4 := hBG G (by simp [G])
    have hsum_eq : sumInt R (fun bu => sumInt R (fun bv =>
        (Wmode k ap aq 0 d0 bu bv / 16) ^ 4 + (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4)) =
        sumInt (2 ^ (2 * r - 4)) (fun y => wht (2 * r - 4) fAq y ^ 4 + wht (2 * r - 4) fBq y ^ 4) := by
      rw [sumInt_congr (fun bu _ => sumInt_add R _ _), sumInt_add]
      have hL1 : sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 0 d0 bu bv / 16) ^ 4)) =
          sumInt (2 ^ (2 * r)) (fun b => G (wht (2 * r) fA b)) := by
        conv => rhs; rw [hRR, sumInt_mul_split, sumInt_swap]
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
        rw [← wht2D_eq_wht r _ bu bv hbu]; rfl
      have hL2 : sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4)) =
          sumInt (2 ^ (2 * r)) (fun b => G (wht (2 * r) fB b)) := by
        conv => rhs; rw [hRR, sumInt_mul_split, sumInt_swap]
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
        rw [← wht2D_eq_wht r _ bu bv hbu]; rfl
      rw [hL1, hL2, hA4, hB4, ← sumInt_add]
      apply sumInt_congr; intro y _; dsimp only [G]
      rw [Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0),
          Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
    have h16N : 16 * ((2 ^ (2 * r - 4) : Nat) : Int) = 4 * K := by
      push_cast; dsimp only [K, r]
      have h16 : (16 : Int) = 2 ^ 4 := rfl; have h4 : (4 : Int) = 2 ^ 2 := rfl
      rw [h16, h4, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
    rw [hsum_eq, ← h16N]
    exact lemma_even_w4_div_16Nq (2 * r - 4) (by omega) fAq fBq hfAq_val hfBq_val hpart hbal

/-- Helper: Family-3 `L1a` identities and `Jmode ∈ {-2, 0, +2}` for all 4 `(ax, ay)` on both dominant modes! -/
theorem family3_Jdom_props (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3)) (hpar : ap % 2 = aq % 2) :
    let H := 2 ^ (k - 3); let d0 := ap % 2; let ap1 := ap / 2 % 2; let aq1 := aq / 2 % 2
    (∀ u0 v0, u0 < H → v0 < H →
      let sgn := signBit (ap1 + aq1 + u0 % 2 + v0 % 2)
      Jmode k ap aq 0 (1 - d0) 1 1 u0 v0 = -sgn * Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 ∧
      Jmode k ap aq 1 d0 1 1 u0 v0 = -sgn * Jmode k ap aq 1 d0 0 0 u0 v0 ∧
      Jmode k ap aq 0 (1 - d0) 1 0 u0 v0 = sgn * Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 ∧
      Jmode k ap aq 1 d0 1 0 u0 v0 = sgn * Jmode k ap aq 1 d0 0 1 u0 v0 ∧
      (Jmode k ap aq 0 (1 - d0) 0 0 u0 v0).natAbs + (Jmode k ap aq 1 d0 0 0 u0 v0).natAbs = 2 ∧
      (Jmode k ap aq 0 (1 - d0) 0 1 u0 v0).natAbs + (Jmode k ap aq 1 d0 0 1 u0 v0).natAbs = 2) ∧
    (∀ sig ax ay, sig < 2 → ax < 2 → ay < 2 →
      let t := if sig = 0 then 1 - d0 else d0
      ∀ u0 v0, u0 < H → v0 < H →
        Jmode k ap aq sig t ax ay u0 v0 = 0 ∨
        Jmode k ap aq sig t ax ay u0 v0 = 2 ∨
        Jmode k ap aq sig t ax ay u0 v0 = -2) := by
  dsimp only
  let H : Nat := 2 ^ (k - 3)
  let d0 : Nat := ap % 2; let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hap4 : ap % 4 = d0 + 2 * ap1 := by dsimp only [d0, ap1]; omega
  have haq4 : aq % 4 = d0 + 2 * aq1 := by dsimp only [d0, aq1]; omega
  have hL1a : ∀ u0 v0, u0 < H → v0 < H →
      let sgn := signBit (ap1 + aq1 + u0 % 2 + v0 % 2)
      Jmode k ap aq 0 (1 - d0) 1 1 u0 v0 = -sgn * Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 ∧
      Jmode k ap aq 1 d0 1 1 u0 v0 = -sgn * Jmode k ap aq 1 d0 0 0 u0 v0 ∧
      Jmode k ap aq 0 (1 - d0) 1 0 u0 v0 = sgn * Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 ∧
      Jmode k ap aq 1 d0 1 0 u0 v0 = sgn * Jmode k ap aq 1 d0 0 1 u0 v0 ∧
      (Jmode k ap aq 0 (1 - d0) 0 0 u0 v0).natAbs + (Jmode k ap aq 1 d0 0 0 u0 v0).natAbs = 2 ∧
      (Jmode k ap aq 0 (1 - d0) 0 1 u0 v0).natAbs + (Jmode k ap aq 1 d0 0 1 u0 v0).natAbs = 2 := by
    intro u0 v0 hu0 hv0; dsimp only
    simp only [Jmode_eq_J4sum k ap aq _ _ _ _ u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    have h := thm_F_L1a_jdom d0 ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (by omega) (by omega) (by omega)
    dsimp only at h
    have hm1 : u0 % 4 % 2 = u0 % 2 := by omega
    have hm2 : v0 % 4 % 2 = v0 % 2 := by omega
    rw [hm1, hm2, ← signBit_eq_pm1] at h; exact h
  refine ⟨hL1a, ?_⟩
  have hJA00_val : ∀ u0 v0, u0 < H → v0 < H →
      Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 = 0 ∨
      Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 = 2 ∨
      Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 = -2 := by
    intro u0 v0 hu0 hv0
    rw [Jmode_eq_J4sum k ap aq 0 (1 - d0) 0 0 u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    have h := thm_J00_f3_abs d0 ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (by omega) (by omega) (by omega)
    dsimp only at h
    split at h <;> rcases signBit_cases _ with hs | hs <;> rw [hs] at h <;> exact int_val_02_of_natAbs (by omega)
  have hJA01_val : ∀ u0 v0, u0 < H → v0 < H →
      Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 = 0 ∨
      Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 = 2 ∨
      Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 = -2 := by
    intro u0 v0 hu0 hv0
    rw [Jmode_eq_J4sum k ap aq 0 (1 - d0) 0 1 u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    exact J4sum_f3_01_val d0 ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (by omega) (by omega) (by omega)
  intro sig ax ay hsig hax hay u0 v0 hu0 hv0
  have hL := hL1a u0 v0 hu0 hv0; dsimp only at hL
  have hA00 := hJA00_val u0 v0 hu0 hv0; have hA01 := hJA01_val u0 v0 hu0 hv0
  have hB00 : Jmode k ap aq 1 d0 0 0 u0 v0 = 0 ∨ Jmode k ap aq 1 d0 0 0 u0 v0 = 2 ∨ Jmode k ap aq 1 d0 0 0 u0 v0 = -2 := by
    rcases hA00 with h | h | h <;> rw [h] at hL <;> exact int_val_02_of_natAbs (by omega)
  have hB01 : Jmode k ap aq 1 d0 0 1 u0 v0 = 0 ∨ Jmode k ap aq 1 d0 0 1 u0 v0 = 2 ∨ Jmode k ap aq 1 d0 0 1 u0 v0 = -2 := by
    rcases hA01 with h | h | h <;> rw [h] at hL <;> exact int_val_02_of_natAbs (by omega)
  have hflip : ∀ (s x : Int), (s = 1 ∨ s = -1) → (x = 0 ∨ x = 2 ∨ x = -2) → s * x = 0 ∨ s * x = 2 ∨ s * x = -2 := by
    intro s x hs hx; rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> omega
  have hneg : ∀ (s : Int), (s = 1 ∨ s = -1) → (-s = 1 ∨ -s = -1) := fun s hs => by rcases hs with rfl | rfl <;> omega
  have hs := signBit_cases (ap1 + aq1 + u0 % 2 + v0 % 2)
  rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
  rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;>
  rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;>
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  · exact hA00
  · exact hA01
  · rw [hL.2.2.1]; exact hflip _ _ hs hA01
  · rw [hL.1]; exact hflip _ _ (hneg _ hs) hA00
  · exact hB00
  · exact hB01
  · rw [hL.2.2.2.1]; exact hflip _ _ hs hB01
  · rw [hL.2.1]; exact hflip _ _ (hneg _ hs) hB00

/-- **FAMILY 3 PART 2 (`family3_dom_G8`)**:
    Proves `16 ∣ Wmode`, `HasDom k ap aq (1 - d0)`, AND `4 * K ∣ even_w4_sub k ap aq`! -/
theorem family3_dom_G8 (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (hpar : ap % 2 = aq % 2)
    (hI_dvd : (64 : Int) ∣ I_val k ap aq)
    (hW1_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 0 0 (ap % 2) (ap % 2))
    (hW2_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 0 1 (1 - ap % 2) (1 - ap % 2))
    (hprev_odd : ((Wmode (k - 1) ap aq 0 0 (ap % 2) (ap % 2) / 16) +
                  (Wmode (k - 1) ap aq 0 1 (1 - ap % 2) (1 - ap % 2) / 16)) % 2 ≠ 0) :
    let R := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
    HasDom k ap aq (1 - ap % 2) ∧
    (4 * K) ∣ even_w4_sub k ap aq := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 : Nat := ap % 2; let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have h64K : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    rw [← Int.pow_add]; congr 1; omega
  have hR2_eq : (R : Int) * (R : Int) = 4 * K := by
    dsimp only [R, r, K]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  have hsec := family3_sec_G16 k ap aq hk hap haq hnc hpar hI_dvd
  have ⟨hL1a, hJdom_val⟩ := family3_Jdom_props k ap aq hk hap haq hpar
  dsimp only at hsec hL1a hJdom_val
  let sA : Nat → Nat → Int := fun ax ay =>
    sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 (1 - d0) ax ay u0 v0 ≠ 0 then 1 else 0))
  let sB : Nat → Nat → Int := fun ax ay =>
    sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 1 d0 ax ay u0 v0 ≠ 0 then 1 else 0))
  have hG8_A := fun ax ay (hax : ax < 2) (hay : ay < 2) =>
    Jmode_G8_reduce k ap aq 0 (1 - d0) ax ay hk hap haq hnc (by omega) hax hay (hJdom_val 0 ax ay (by decide) hax hay)
  have hG8_B := fun ax ay (hax : ax < 2) (hay : ay < 2) =>
    Jmode_G8_reduce k ap aq 1 d0 ax ay hk hap haq hnc (by omega) hax hay (hJdom_val 1 ax ay (by decide) hax hay)
  have hKsum : K = sumInt H (fun _ => sumInt H (fun _ => (1 : Int))) := by
    rw [sumInt_congr (fun _ _ => sumInt_const H 1), sumInt_const, Int.mul_one]
    dsimp only [K, H, m]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hsA00_formula : 2 * sA 0 0 - K =
      signBit (1 + d0 * (ap1 + aq1)) * Wmode (k - 1) ap aq 0 0 d0 d0 +
      signBit ((1 - d0) * (ap1 + aq1)) * Wmode (k - 1) ap aq 0 1 (1 - d0) (1 - d0) := by
    have hLHS : 2 * sA 0 0 - K =
        sumInt H (fun u0 => sumInt H (fun v0 => ((Jmode k ap aq 0 (1 - d0) 0 0 u0 v0).natAbs : Int) - 1)) := by
      dsimp only [sA]; rw [hKsum, ← sumInt_mul_left,
        sumInt_congr (fun u0 _ => (sumInt_mul_left H 2 _).symm), ← sumInt_sub]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_sub]; apply sumInt_congr; intro v0 hv0
      have h00 := hJdom_val 0 0 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
      simp only [↓reduceIte] at h00
      rcases h00 with h | h | h <;> rw [h] <;> decide
    have hRHS : signBit (1 + d0 * (ap1 + aq1)) * Wmode (k - 1) ap aq 0 0 d0 d0 +
        signBit ((1 - d0) * (ap1 + aq1)) * Wmode (k - 1) ap aq 0 1 (1 - d0) (1 - d0) =
        sumInt H (fun u0 => sumInt H (fun v0 =>
          signBit (1 + d0 * (ap1 + aq1)) * (Fmode (k - 1) ap aq 0 0 u0 v0 * chi m d0 u0 * chi m d0 v0) +
          signBit ((1 - d0) * (ap1 + aq1)) * (Fmode (k - 1) ap aq 0 1 u0 v0 * chi m (1 - d0) u0 * chi m (1 - d0) v0))) := by
      unfold Wmode wht2D
      have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
      rw [hkm, ← sumInt_mul_left, ← sumInt_mul_left,
          sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm),
          sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm), ← sumInt_add]
      apply sumInt_congr; intro u0 _; rw [← sumInt_add]
    rw [hLHS, hRHS]
    apply sumInt_congr; intro u0 hu0; apply sumInt_congr; intro v0 hv0
    have hap4 : ap % 4 = d0 + 2 * ap1 := by dsimp only [d0, ap1]; omega
    have haq4 : aq % 4 = d0 + 2 * aq1 := by dsimp only [d0, aq1]; omega
    rw [Jmode_eq_J4sum k ap aq 0 (1 - d0) 0 0 u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    have h := thm_J00_f3_abs d0 ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (by omega) (by omega) (by omega)
    dsimp only at h; rw [h]
    have hP0m : P_val k u0 v0 % 8 % 2 = multBit (k - 2) u0 v0 := by rw [← P_val_mod2]; omega
    have hP1m : P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8 % 2 = multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq) := by rw [← P_val_mod2]; omega
    have hP0d : P_val k u0 v0 % 8 / 2 % 2 = multBit (k - 1) u0 v0 := by rw [← P_val_div2_mod2 k u0 v0 (by omega)]; omega
    have hP1d : P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8 / 2 % 2 = multBit (k - 1) (u0 ^^^ ap) (v0 ^^^ aq) := by
      rw [← P_val_div2_mod2 k (u0 ^^^ ap) (v0 ^^^ aq) (by omega)]; omega
    have hchi_bit : ∀ (c w : Nat), c < 2 → chi m c w = signBit (c * (w % 2)) := by
      intro c w hc
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [chi_zero_left]; simp [signBit]
      · rw [chi_one_left m w (by omega)]; simp [signBit]
    rw [hP0m, hP1m, hP0d, hP1d,
        hchi_bit d0 u0 (by omega), hchi_bit d0 v0 (by omega),
        hchi_bit (1 - d0) u0 (by omega), hchi_bit (1 - d0) v0 (by omega)]
    unfold Fmode
    have hk2 : k - 1 - 1 = k - 2 := by omega
    rw [hk2]; dsimp only
    have hm_u : u0 % 4 % 2 = u0 % 2 := by omega
    have hm_v : v0 % 4 % 2 = v0 % 2 := by omega
    rw [hm_u, hm_v]
    rcases (by omega : (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 0 ∨
                       (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1) with hc | hc
    · rw [hc]
      simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, Int.zero_mul, Int.mul_zero, Int.add_zero, Nat.zero_mul]
      rw [← Int.mul_assoc, ← signBit_add, ← signBit_add, ← signBit_add]
      apply signBit_eq_of_mod2; grind
    · rw [hc]
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, Int.zero_mul, Int.mul_zero, Int.zero_add, Nat.zero_mul]
      rw [← Int.mul_assoc, ← signBit_add, ← signBit_add, ← signBit_add]
      apply signBit_eq_of_mod2; grind
  have hsA00_odd : (sA 0 0 / 8) % 2 = 1 := by
    rcases (hG8_A 0 0 (by decide) (by decide)).1 with ⟨qs, hqs⟩
    rcases h64K with ⟨qK, hqK⟩
    rcases hW1_dvd with ⟨q1, hq1⟩
    rcases hW2_dvd with ⟨q2, hq2⟩
    dsimp only [sA] at hsA00_formula ⊢
    rw [hqs, hqK, hq1, hq2] at hsA00_formula
    rw [hq1, hq2] at hprev_odd
    have hd1 : (16 * q1) / 16 = q1 := by omega
    have hd2 : (16 * q2) / 16 = q2 := by omega
    have hds : (8 * qs) / 8 = qs := by omega
    rw [hd1, hd2] at hprev_odd; rw [hqs, hds]
    rcases signBit_cases (1 + d0 * (ap1 + aq1)) with hs1 | hs1 <;>
    rcases signBit_cases ((1 - d0) * (ap1 + aq1)) with hs2 | hs2 <;>
      rw [hs1, hs2] at hsA00_formula <;> omega
  have hsA11_eq : sA 1 1 = sA 0 0 := by
    dsimp only [sA]; apply sumInt_congr; intro u0 hu0; apply sumInt_congr; intro v0 hv0
    have hL := (hL1a u0 v0 hu0 hv0).1; rw [hL]
    have h00 := hJdom_val 0 0 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
    simp only [↓reduceIte] at h00
    rcases signBit_cases (ap1 + aq1 + u0 % 2 + v0 % 2) with hs | hs <;> rw [hs] <;>
    rcases h00 with h | h | h <;> rw [h] <;> decide
  have hsA10_eq : sA 1 0 = sA 0 1 := by
    dsimp only [sA]; apply sumInt_congr; intro u0 hu0; apply sumInt_congr; intro v0 hv0
    have hL := (hL1a u0 v0 hu0 hv0).2.2.1; rw [hL]
    have h01 := hJdom_val 0 0 1 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
    simp only [↓reduceIte] at h01
    rcases signBit_cases (ap1 + aq1 + u0 % 2 + v0 % 2) with hs | hs <;> rw [hs] <;>
    rcases h01 with h | h | h <;> rw [h] <;> decide
  have hsA_parseval : 2 * (sA 0 0 + sA 0 1) =
      sumInt R (fun u => sumInt R (fun v => Fmode k ap aq 0 (1 - d0) u v * Fmode k ap aq 0 (1 - d0) u v)) := by
    rw [hR2H, sumInt2D_topbit H]
    have hsum4 : 4 * (sA 0 0 + sA 0 1 + sA 1 0 + sA 1 1) =
        sumInt H (fun u0 => sumInt H (fun v0 =>
          Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 ^ 2 + Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 ^ 2 +
          Jmode k ap aq 0 (1 - d0) 1 0 u0 v0 ^ 2 + Jmode k ap aq 0 (1 - d0) 1 1 u0 v0 ^ 2)) := by
      dsimp only [sA]; simp only [← sumInt_add, ← sumInt_mul_left]
      apply sumInt_congr; intro u0 hu0; apply sumInt_congr; intro v0 hv0
      have h00 := hJdom_val 0 0 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
      have h01 := hJdom_val 0 0 1 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
      have h10 := hJdom_val 0 1 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
      have h11 := hJdom_val 0 1 1 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
      simp only [↓reduceIte] at h00 h01 h10 h11
      rw [Int.mul_add, Int.mul_add, Int.mul_add,
          four_ind_eq_sq h00, four_ind_eq_sq h01, four_ind_eq_sq h10, four_ind_eq_sq h11]
    have hpt : ∀ u0 v0, u0 < H → v0 < H →
        Jmode k ap aq 0 (1 - d0) 0 0 u0 v0 ^ 2 + Jmode k ap aq 0 (1 - d0) 0 1 u0 v0 ^ 2 +
        Jmode k ap aq 0 (1 - d0) 1 0 u0 v0 ^ 2 + Jmode k ap aq 0 (1 - d0) 1 1 u0 v0 ^ 2 =
        4 * (Fmode k ap aq 0 (1 - d0) u0 v0 * Fmode k ap aq 0 (1 - d0) u0 v0 +
             Fmode k ap aq 0 (1 - d0) (u0 + H) v0 * Fmode k ap aq 0 (1 - d0) (u0 + H) v0 +
             Fmode k ap aq 0 (1 - d0) u0 (v0 + H) * Fmode k ap aq 0 (1 - d0) u0 (v0 + H) +
             Fmode k ap aq 0 (1 - d0) (u0 + H) (v0 + H) * Fmode k ap aq 0 (1 - d0) (u0 + H) (v0 + H)) := by
      intro u0 v0 _ _; unfold Jmode; dsimp only [H, m]
      simp only [show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
                 show signBit (1 + 1) = 1 by decide]
      grind
    rw [sumInt_congr (fun u0 hu0 => sumInt_congr (fun v0 hv0 => hpt u0 v0 hu0 hv0)),
        sumInt_congr (fun u0 _ => sumInt_mul_left H 4 _), sumInt_mul_left] at hsum4
    rw [hsA11_eq, hsA10_eq] at hsum4; omega
  have hsA01_odd : (sA 0 1 / 8) % 2 = 1 := by
    have hsupp := Fmode_supp_eq k ap aq 0 (1 - d0) (by omega)
    dsimp only at hsupp; rw [← hsA_parseval, hR2_eq] at hsupp
    rcases (hG8_A 0 0 (by decide) (by decide)).1 with ⟨q00, hq00⟩
    rcases (hG8_A 0 1 (by decide) (by decide)).1 with ⟨q01, hq01⟩
    rcases h64K with ⟨qK, hqK⟩; rcases hI_dvd with ⟨qI, hqI⟩
    dsimp only [sA] at hsA00_odd hsupp ⊢
    rw [hq00, hq01, hqK, hqI] at hsupp; rw [hq00] at hsA00_odd; rw [hq01]
    rcases signBit_cases (1 - d0) with hs | hs <;> rw [hs] at hsupp <;> omega
  have hsB_eq : ∀ ax ay, ax < 2 → ay < 2 → sB ax ay = K - sA ax ay := by
    intro ax ay hax hay
    have hsumK : sA ax ay + sB ax ay = K := by
      dsimp only [sA, sB]; rw [hKsum, ← sumInt_add]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_add]; apply sumInt_congr; intro v0 hv0
      have hL := hL1a u0 v0 hu0 hv0
      have hA := hJdom_val 0 ax ay (by decide) hax hay u0 v0 hu0 hv0
      have hB := hJdom_val 1 ax ay (by decide) hax hay u0 v0 hu0 hv0
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hA hB
      have hnat2 : (Jmode k ap aq 0 (1 - d0) ax ay u0 v0).natAbs + (Jmode k ap aq 1 d0 ax ay u0 v0).natAbs = 2 := by
        have hpm : ∀ (s x : Int), (s = 1 ∨ s = -1) → (s * x).natAbs = x.natAbs := fun s x hs => by
          rcases hs with rfl | rfl <;> simp
        have hs := signBit_cases (ap1 + aq1 + u0 % 2 + v0 % 2)
        have hns : (-signBit (ap1 + aq1 + u0 % 2 + v0 % 2) = 1 ∨ -signBit (ap1 + aq1 + u0 % 2 + v0 % 2) = -1) := by
          rcases hs with h | h <;> rw [h] <;> decide
        rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;>
        rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
        · exact hL.2.2.2.2.1
        · exact hL.2.2.2.2.2
        · rw [hL.2.2.1, hL.2.2.2.1, hpm _ _ hs, hpm _ _ hs]; exact hL.2.2.2.2.2
        · rw [hL.1, hL.2.1, hpm _ _ hns, hpm _ _ hns]; exact hL.2.2.2.2.1
      exact ind_add_eq_one_of_natAbs_two hA hB hnat2
    omega
  have hsA_all_odd : ∀ ax ay, ax < 2 → ay < 2 → (sA ax ay / 8) % 2 = 1 := by
    intro ax ay hax hay
    rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;>
    rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
    · exact hsA00_odd
    · exact hsA01_odd
    · rw [hsA10_eq]; exact hsA01_odd
    · rw [hsA11_eq]; exact hsA00_odd
  have hsB_all_odd : ∀ ax ay, ax < 2 → ay < 2 → (sB ax ay / 8) % 2 = 1 := by
    intro ax ay hax hay
    rw [hsB_eq ax ay hax hay]
    rcases (hG8_A ax ay hax hay).1 with ⟨qs, hqs⟩
    rcases h64K with ⟨qK, hqK⟩
    have ho := hsA_all_odd ax ay hax hay
    dsimp only [sA] at ho ⊢; rw [hqs] at ho ⊢; rw [hqK]; omega
  have hdvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    change bu < R at hbu; change bv < R at hbv
    have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
    have hbv_eq : bv = bv % H + H * (bv / H) := by have := Nat.div_add_mod bv H; omega
    have hbm : bu % H < H := Nat.mod_lt bu hHpos
    have hbd : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbu)
    have hvm : bv % H < H := Nat.mod_lt bv hHpos
    have hvd : bv / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbv)
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · by_cases htd : t = d0
      · rw [htd]; rcases (hsec.1 bu bv hbu hbv).1 with ⟨q, hq⟩; exact ⟨2 * q, by rw [hq]; omega⟩
      · have htd' : t = 1 - d0 := by omega
        rw [htd', hbu_eq, hbv_eq]
        exact ((hG8_A (bu / H) (bv / H) hbd hvd).2 (bu % H) (bv % H) hbm hvm).1
    · by_cases htd : t = d0
      · rw [htd, hbu_eq, hbv_eq]
        exact ((hG8_B (bu / H) (bv / H) hbd hvd).2 (bu % H) (bv % H) hbm hvm).1
      · have htd' : t = 1 - d0 := by omega
        rw [htd']; rcases (hsec.1 bu bv hbu hbv).2.1 with ⟨q, hq⟩; exact ⟨2 * q, by rw [hq]; omega⟩
  have hHasDom : HasDom k ap aq (1 - d0) := by
    refine ⟨by omega, ?_⟩
    intro sig t bu bv hsig ht hbu hbv
    change bu < R at hbu; change bv < R at hbv
    have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
    have hbv_eq : bv = bv % H + H * (bv / H) := by have := Nat.div_add_mod bv H; omega
    have hbm : bu % H < H := Nat.mod_lt bu hHpos
    have hbd : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbu)
    have hvm : bv % H < H := Nat.mod_lt bv hHpos
    have hvd : bv / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbv)
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · by_cases htd : t = d0
      · subst htd
        have hne : ¬ ((0 + d0) % 2 = 1 - d0) := by omega
        by_cases hS : isSurvG8 k ap aq 0 d0 bu bv
        · simp only [hne, hS, false_and, ↓reduceIte]; exact (hsec.1 bu bv hbu hbv).1
        · simp only [hS, and_false, ↓reduceIte]; exact (hsec.1 bu bv hbu hbv).2.2.1 hS
      · have htd' : t = 1 - d0 := by omega
        subst htd'
        have hpar_eq : (0 + (1 - d0)) % 2 = 1 - d0 := by omega
        have hstep := ((hG8_A (bu / H) (bv / H) hbd hvd).2 (bu % H) (bv % H) hbm hvm).2
        have hodd := hsA_all_odd (bu / H) (bv / H) hbd hvd
        rw [← hbu_eq, ← hbv_eq] at hstep
        by_cases hS : isSurvG8 k ap aq 0 (1 - d0) bu bv
        · simp only [hpar_eq, hS, and_self, ↓reduceIte]
          simp only [hS, ↓reduceIte] at hstep; dsimp only [sA] at hodd; rw [hstep, hodd]; decide
        · simp only [hS, and_false, ↓reduceIte]
          simp only [hS, ↓reduceIte] at hstep; exact hstep
    · by_cases htd : t = d0
      · subst htd
        have hpar_eq : (1 + d0) % 2 = 1 - d0 := by omega
        have hstep := ((hG8_B (bu / H) (bv / H) hbd hvd).2 (bu % H) (bv % H) hbm hvm).2
        have hodd := hsB_all_odd (bu / H) (bv / H) hbd hvd
        rw [← hbu_eq, ← hbv_eq] at hstep
        by_cases hS : isSurvG8 k ap aq 1 d0 bu bv
        · simp only [hpar_eq, hS, and_self, ↓reduceIte]
          simp only [hS, ↓reduceIte] at hstep; dsimp only [sB] at hodd; rw [hstep, hodd]; decide
        · simp only [hS, and_false, ↓reduceIte]
          simp only [hS, ↓reduceIte] at hstep; exact hstep
      · have htd' : t = 1 - d0 := by omega
        subst htd'
        have hne : ¬ ((1 + (1 - d0)) % 2 = 1 - d0) := by omega
        by_cases hS : isSurvG8 k ap aq 1 (1 - d0) bu bv
        · simp only [hne, hS, false_and, ↓reduceIte]; exact (hsec.1 bu bv hbu hbv).2.1
        · simp only [hS, and_false, ↓reduceIte]; exact (hsec.1 bu bv hbu hbv).2.2.2 hS
  have heven_4K : (4 * K) ∣ even_w4_sub k ap aq := by
    have heq : even_w4_sub k ap aq = sumInt R (fun bu => sumInt R (fun bv =>
        (Wmode k ap aq 0 d0 bu bv / 16) ^ 4 + (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4)) := by
      unfold even_w4_sub
      simp only [sumInt, Int.zero_add]
      have h0A : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 0 (1 - d0) bu bv / 16) % 2 = 0 then (Wmode k ap aq 0 (1 - d0) bu bv / 16) ^ 4 else 0)) = 0 := by
        have hpt : ∀ bu bv, bu < R → bv < R →
            (if (Wmode k ap aq 0 (1 - d0) bu bv / 16) % 2 = 0 then (Wmode k ap aq 0 (1 - d0) bu bv / 16) ^ 4 else 0) = 0 := by
          intro bu bv hbu hbv
          have h0 := hHasDom.2 0 (1 - d0) bu bv (by decide) (by omega) hbu hbv
          have hp : (0 + (1 - d0)) % 2 = 1 - d0 := by omega
          by_cases hS : isSurvG8 k ap aq 0 (1 - d0) bu bv
          · simp only [hp, hS, and_self, ↓reduceIte] at h0; simp [h0]
          · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
        simpa using sumInt_const R 0
      have h0B : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 1 d0 bu bv / 16) % 2 = 0 then (Wmode k ap aq 1 d0 bu bv / 16) ^ 4 else 0)) = 0 := by
        have hpt : ∀ bu bv, bu < R → bv < R →
            (if (Wmode k ap aq 1 d0 bu bv / 16) % 2 = 0 then (Wmode k ap aq 1 d0 bu bv / 16) ^ 4 else 0) = 0 := by
          intro bu bv hbu hbv
          have h0 := hHasDom.2 1 d0 bu bv (by decide) (by omega) hbu hbv
          have hp : (1 + d0) % 2 = 1 - d0 := by omega
          by_cases hS : isSurvG8 k ap aq 1 d0 bu bv
          · simp only [hp, hS, and_self, ↓reduceIte] at h0; simp [h0]
          · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
        simpa using sumInt_const R 0
      have hsecA : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 0 d0 bu bv / 16) % 2 = 0 then (Wmode k ap aq 0 d0 bu bv / 16) ^ 4 else 0)) =
          sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 0 d0 bu bv / 16) ^ 4)) := by
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv hbv
        rcases (hsec.1 bu bv hbu hbv).1 with ⟨q, hq⟩; rw [hq]
        have h0 : (32 * q / 16) % 2 = 0 := by omega
        simp [h0]
      have hsecB : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 1 (1 - d0) bu bv / 16) % 2 = 0 then (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4 else 0)) =
          sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 4)) := by
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv hbv
        rcases (hsec.1 bu bv hbu hbv).2.1 with ⟨q, hq⟩; rw [hq]
        have h0 : (32 * q / 16) % 2 = 0 := by omega
        simp [h0]
      rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd
      · simp only [hd, show 1 - 0 = 1 by rfl] at h0A h0B hsecA hsecB ⊢
        rw [h0A, h0B, hsecA, hsecB, Int.add_zero, Int.zero_add,
            ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
      · simp only [hd, show 1 - 1 = 0 by rfl] at h0A h0B hsecA hsecB ⊢
        rw [h0A, h0B, hsecA, hsecB, Int.add_zero, Int.zero_add,
            ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
    rw [heq]; exact hsec.2
  exact ⟨hdvd16, hHasDom, heven_4K⟩

/-- **FAMILY 3 PART 3 (`family3_odd_sqdiff_4K`)**:
    Proves `4 * K ∣ odd_sqdiff_sub k ap aq` via `L1a` quadrant doubling + `Jpair_H4_star`! -/
theorem family3_odd_sqdiff_4K (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (hpar : ap % 2 = aq % 2)
    (hdvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv)
    (hHasDom : HasDom k ap aq (1 - ap % 2)) :
    (4 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_sub k ap aq := by
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 : Nat := ap % 2; let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hKeq : (2 ^ (2 * m) : Nat) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hKint : (2 : Int) ^ (2 * m) = K := by dsimp only [K, m]; congr 1; omega
  have hapR : ap < R := by change ap < H at hap; omega
  have haqR : aq < R := by change aq < H at haq; omega
  have ⟨hL1a, hJdom_val⟩ := family3_Jdom_props k ap aq hk hap haq hpar
  dsimp only at hL1a hJdom_val
  let sqQ : Nat → Nat → Int := fun ax ay =>
    sumInt H (fun bu0 => sumInt H (fun bv0 =>
      (if (Wmode k ap aq 0 (1 - d0) (bu0 + H * ax) (bv0 + H * ay) / 16) % 2 ≠ 0 then
        ((Wmode k ap aq 0 (1 - d0) (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) +
      (if (Wmode k ap aq 1 d0 (bu0 + H * ax) (bv0 + H * ay) / 16) % 2 ≠ 0 then
        ((Wmode k ap aq 1 d0 (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2 else 0)))
  have hsq11 : sqQ 1 1 = sqQ 0 0 := by
    have hWrel : ∀ sig, sig < 2 →
        let t := if sig = 0 then 1 - d0 else d0
        ∀ bu0 bv0, bu0 < H → bv0 < H →
          Wmode k ap aq sig t (bu0 + H) (bv0 + H) =
          - signBit (ap1 + aq1) * Wmode k ap aq sig t (bu0 ^^^ 1) (bv0 ^^^ 1) := by
      intro sig hsig t bu0 bv0 hbu0 hbv0
      have h1lt : 1 < H := by omega
      have htop1 := Wmode_topbit_split k ap aq sig t bu0 bv0 1 1 (by omega) hbu0 hbv0
      have htop0 := Wmode_topbit_split k ap aq sig t (bu0 ^^^ 1) (bv0 ^^^ 1) 0 0 (by omega)
        (xor_lt_two_pow hbu0 h1lt) (xor_lt_two_pow hbv0 h1lt)
      simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at htop1 htop0
      rw [htop1, htop0]
      unfold wht2D; rw [← sumInt_mul_left]
      apply sumInt_congr; intro u0 hu0
      rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
      have hL := hL1a u0 v0 hu0 hv0
      have hchi1 : chi m (bu0 ^^^ 1) u0 = signBit (u0 % 2) * chi m bu0 u0 := by
        rw [chi_xor_left, chi_one_left m u0 (by omega), Int.mul_comm]
      have hchi2 : chi m (bv0 ^^^ 1) v0 = signBit (v0 % 2) * chi m bv0 v0 := by
        rw [chi_xor_left, chi_one_left m v0 (by omega), Int.mul_comm]
      have hs_split : signBit (ap1 + aq1 + u0 % 2 + v0 % 2) =
          signBit (ap1 + aq1) * signBit (u0 % 2) * signBit (v0 % 2) := by
        rw [← signBit_add, ← signBit_add]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
      · dsimp only [t]; simp only [↓reduceIte]; rw [hL.1, hchi1, hchi2, hs_split]; grind
      · dsimp only [t]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hL.2.1, hchi1, hchi2, hs_split]; grind
    have h1lt : 1 < H := by omega
    dsimp only [sqQ]
    conv => rhs; rw [← sumInt_xor_reindex m 1 h1lt]
    apply sumInt_congr; intro bu0 hbu0
    conv => rhs; rw [← sumInt_xor_reindex m 1 h1lt]
    apply sumInt_congr; intro bv0 hbv0
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have hA := hWrel 0 (by decide) bu0 bv0 hbu0 hbv0
    have hB := hWrel 1 (by decide) bu0 bv0 hbu0 hbv0
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hA hB
    have hbu1 : bu0 ^^^ 1 < H := xor_lt_two_pow hbu0 h1lt
    have hbv1 : bv0 ^^^ 1 < H := xor_lt_two_pow hbv0 h1lt
    have hdA := hdvd16 0 (1 - d0) (bu0 ^^^ 1) (bv0 ^^^ 1) (by decide) (by omega)
      (by change bu0 ^^^ 1 < R; omega) (by change bv0 ^^^ 1 < R; omega)
    have hdB := hdvd16 1 d0 (bu0 ^^^ 1) (bv0 ^^^ 1) (by decide) (by omega)
      (by change bu0 ^^^ 1 < R; omega) (by change bv0 ^^^ 1 < R; omega)
    rcases hdA with ⟨qA, hqA⟩; rcases hdB with ⟨qB, hqB⟩
    rw [hA, hB, hqA, hqB]
    rcases signBit_cases (ap1 + aq1) with hs | hs <;> rw [hs]
    · have h1 : (-1 * (16 * qA)) / 16 = -qA := by omega
      have h2 : (-1 * (16 * qB)) / 16 = -qB := by omega
      have h3 : (16 * qA) / 16 = qA := by omega
      have h4 : (16 * qB) / 16 = qB := by omega
      rw [h1, h2, h3, h4]
      have hpA : ((-qA) % 2 ≠ 0) ↔ (qA % 2 ≠ 0) := by omega
      have hpB : ((-qB) % 2 ≠ 0) ↔ (qB % 2 ≠ 0) := by omega
      have hsqA : (-qA) ^ 2 = qA ^ 2 := by grind
      have hsqB : (-qB) ^ 2 = qB ^ 2 := by grind
      simp only [hpA, hpB, hsqA, hsqB]
    · have h1 : (- -1 * (16 * qA)) / 16 = qA := by omega
      have h2 : (- -1 * (16 * qB)) / 16 = qB := by omega
      have h3 : (16 * qA) / 16 = qA := by omega
      have h4 : (16 * qB) / 16 = qB := by omega
      rw [h1, h2, h3, h4]
  have hsq10 : sqQ 1 0 = sqQ 0 1 := by
    have hWrel : ∀ sig, sig < 2 →
        let t := if sig = 0 then 1 - d0 else d0
        ∀ bu0 bv0, bu0 < H → bv0 < H →
          Wmode k ap aq sig t (bu0 + H) bv0 =
          signBit (ap1 + aq1) * Wmode k ap aq sig t (bu0 ^^^ 1) ((bv0 ^^^ 1) + H) := by
      intro sig hsig t bu0 bv0 hbu0 hbv0
      have h1lt : 1 < H := by omega
      have htop1 := Wmode_topbit_split k ap aq sig t bu0 bv0 1 0 (by omega) hbu0 hbv0
      have htop0 := Wmode_topbit_split k ap aq sig t (bu0 ^^^ 1) (bv0 ^^^ 1) 0 1 (by omega)
        (xor_lt_two_pow hbu0 h1lt) (xor_lt_two_pow hbv0 h1lt)
      simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at htop1 htop0
      rw [htop1, htop0]
      unfold wht2D; rw [← sumInt_mul_left]
      apply sumInt_congr; intro u0 hu0
      rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
      have hL := hL1a u0 v0 hu0 hv0
      have hchi1 : chi m (bu0 ^^^ 1) u0 = signBit (u0 % 2) * chi m bu0 u0 := by
        rw [chi_xor_left, chi_one_left m u0 (by omega), Int.mul_comm]
      have hchi2 : chi m (bv0 ^^^ 1) v0 = signBit (v0 % 2) * chi m bv0 v0 := by
        rw [chi_xor_left, chi_one_left m v0 (by omega), Int.mul_comm]
      have hs_split : signBit (ap1 + aq1 + u0 % 2 + v0 % 2) =
          signBit (ap1 + aq1) * signBit (u0 % 2) * signBit (v0 % 2) := by
        rw [← signBit_add, ← signBit_add]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
      · dsimp only [t]; simp only [↓reduceIte]; rw [hL.2.2.1, hchi1, hchi2, hs_split]; grind
      · dsimp only [t]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hL.2.2.2.1, hchi1, hchi2, hs_split]; grind
    have h1lt : 1 < H := by omega
    dsimp only [sqQ]
    conv => rhs; rw [← sumInt_xor_reindex m 1 h1lt]
    apply sumInt_congr; intro bu0 hbu0
    conv => rhs; rw [← sumInt_xor_reindex m 1 h1lt]
    apply sumInt_congr; intro bv0 hbv0
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have hA := hWrel 0 (by decide) bu0 bv0 hbu0 hbv0
    have hB := hWrel 1 (by decide) bu0 bv0 hbu0 hbv0
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hA hB
    have hbu1 : bu0 ^^^ 1 < H := xor_lt_two_pow hbu0 h1lt
    have hbv1 : bv0 ^^^ 1 < H := xor_lt_two_pow hbv0 h1lt
    have hdA := hdvd16 0 (1 - d0) (bu0 ^^^ 1) ((bv0 ^^^ 1) + H) (by decide) (by omega)
      (by change bu0 ^^^ 1 < R; omega) (by change (bv0 ^^^ 1) + H < R; omega)
    have hdB := hdvd16 1 d0 (bu0 ^^^ 1) ((bv0 ^^^ 1) + H) (by decide) (by omega)
      (by change bu0 ^^^ 1 < R; omega) (by change (bv0 ^^^ 1) + H < R; omega)
    rcases hdA with ⟨qA, hqA⟩; rcases hdB with ⟨qB, hqB⟩
    rw [hA, hB, hqA, hqB]
    rcases signBit_cases (ap1 + aq1) with hs | hs <;> rw [hs]
    · have h1 : (1 * (16 * qA)) / 16 = qA := by omega
      have h2 : (1 * (16 * qB)) / 16 = qB := by omega
      have h3 : (16 * qA) / 16 = qA := by omega
      have h4 : (16 * qB) / 16 = qB := by omega
      rw [h1, h2, h3, h4]
    · have h1 : (-1 * (16 * qA)) / 16 = -qA := by omega
      have h2 : (-1 * (16 * qB)) / 16 = -qB := by omega
      have h3 : (16 * qA) / 16 = qA := by omega
      have h4 : (16 * qB) / 16 = qB := by omega
      rw [h1, h2, h3, h4]
      have hpA : ((-qA) % 2 ≠ 0) ↔ (qA % 2 ≠ 0) := by omega
      have hpB : ((-qB) % 2 ≠ 0) ↔ (qB % 2 ≠ 0) := by omega
      have hsqA : (-qA) ^ 2 = qA ^ 2 := by grind
      have hsqB : (-qB) ^ 2 = qB ^ 2 := by grind
      simp only [hpA, hpB, hsqA, hsqB]
  have hodd_split : odd_sqdiff_sub k ap aq = 2 * (sqQ 0 0 + sqQ 0 1) := by
    have hzero_sec : ∀ bu bv, bu < R → bv < R →
        (if (Wmode k ap aq 0 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0) = 0 ∧
        (if (Wmode k ap aq 1 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0) = 0 := by
      intro bu bv hbu hbv
      have h0A := hHasDom.2 0 d0 bu bv (by decide) (by omega) hbu hbv
      have h0B := hHasDom.2 1 (1 - d0) bu bv (by decide) (by omega) hbu hbv
      have hneA : ¬ ((0 + d0) % 2 = 1 - ap % 2) := by dsimp only [d0]; omega
      have hneB : ¬ ((1 + (1 - d0)) % 2 = 1 - ap % 2) := by dsimp only [d0]; omega
      constructor
      · by_cases hS : isSurvG8 k ap aq 0 d0 bu bv
        · simp only [hneA, hS, false_and, ↓reduceIte] at h0A
          rcases h0A with ⟨q, hq⟩; rw [hq]
          have : (32 * q / 16) % 2 = 0 := by omega
          simp [this]
        · simp only [hS, and_false, ↓reduceIte] at h0A; rw [h0A]; decide
      · by_cases hS : isSurvG8 k ap aq 1 (1 - d0) bu bv
        · simp only [hneB, hS, false_and, ↓reduceIte] at h0B
          rcases h0B with ⟨q, hq⟩; rw [hq]
          have : (32 * q / 16) % 2 = 0 := by omega
          simp [this]
        · simp only [hS, and_false, ↓reduceIte] at h0B; rw [h0B]; decide
    have hdom_sum : odd_sqdiff_sub k ap aq =
        sumInt R (fun bu => sumInt R (fun bv =>
          (if (Wmode k ap aq 0 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0) +
          (if (Wmode k ap aq 1 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0))) := by
      unfold odd_sqdiff_sub
      simp only [sumInt, Int.zero_add]
      have hzA : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 0 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = 0 := by
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => (hzero_sec bu bv hbu hbv).1)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      have hzB : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k ap aq 1 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = 0 := by
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => (hzero_sec bu bv hbu hbv).2)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd
      · simp only [hd, show 1 - 0 = 1 by rfl] at hzA hzB ⊢
        rw [hzA, hzB, Int.zero_add, Int.add_zero,
            ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
      · simp only [hd, show 1 - 1 = 0 by rfl] at hzA hzB ⊢
        rw [hzA, hzB, Int.zero_add, Int.add_zero,
            ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
    rw [hdom_sum, hR2H, sumInt2D_topbit H]
    have h4split : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        ((if (Wmode k ap aq 0 (1 - d0) bu0 bv0 / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 (1 - d0) bu0 bv0 / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k ap aq 1 d0 bu0 bv0 / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 d0 bu0 bv0 / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k ap aq 0 (1 - d0) (bu0 + H) bv0 / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 (1 - d0) (bu0 + H) bv0 / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k ap aq 1 d0 (bu0 + H) bv0 / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 d0 (bu0 + H) bv0 / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k ap aq 0 (1 - d0) bu0 (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 (1 - d0) bu0 (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k ap aq 1 d0 bu0 (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 d0 bu0 (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k ap aq 0 (1 - d0) (bu0 + H) (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k ap aq 0 (1 - d0) (bu0 + H) (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k ap aq 1 d0 (bu0 + H) (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k ap aq 1 d0 (bu0 + H) (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0)))) =
        sqQ 0 0 + sqQ 1 0 + sqQ 0 1 + sqQ 1 1 := by
      dsimp only [sqQ]; simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, sumInt_add]
    rw [h4split, hsq11, hsq10]; omega
  have hsqQ_2K : ∀ ay, ay < 2 → (2 * K) ∣ sqQ 0 ay := by
    intro ay hay
    let f1 : Nat → Nat → Int := fun u0 v0 => Jmode k ap aq 0 (1 - d0) 0 ay u0 v0 / 2
    let f2 : Nat → Nat → Int := fun u0 v0 => Jmode k ap aq 1 d0 0 ay u0 v0 / 2
    have hf1_eq : ∀ u0 v0, u0 < H → v0 < H → Jmode k ap aq 0 (1 - d0) 0 ay u0 v0 = 2 * f1 u0 v0 := by
      intro u0 v0 hu0 hv0; dsimp only [f1]
      have hv := hJdom_val 0 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      simp only [↓reduceIte] at hv; rcases hv with h | h | h <;> rw [h] <;> decide
    have hf2_eq : ∀ u0 v0, u0 < H → v0 < H → Jmode k ap aq 1 d0 0 ay u0 v0 = 2 * f2 u0 v0 := by
      intro u0 v0 hu0 hv0; dsimp only [f2]
      have hv := hJdom_val 1 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hv; rcases hv with h | h | h <;> rw [h] <;> decide
    have hW1 : ∀ bu0 bv0, bu0 < H → bv0 < H →
        Wmode k ap aq 0 (1 - d0) bu0 (bv0 + H * ay) = 2 * wht2D m f1 bu0 bv0 := by
      intro bu0 bv0 hbu0 hbv0
      have htop := Wmode_topbit_split k ap aq 0 (1 - d0) bu0 bv0 0 ay (by omega) hbu0 hbv0
      simp only [Nat.mul_zero, Nat.add_zero] at htop; rw [htop, ← wht2D_mul_const]
      exact wht2D_congr (fun u0 v0 hu0 hv0 => hf1_eq u0 v0 hu0 hv0) bu0 bv0
    have hW2 : ∀ bu0 bv0, bu0 < H → bv0 < H →
        Wmode k ap aq 1 d0 bu0 (bv0 + H * ay) = 2 * wht2D m f2 bu0 bv0 := by
      intro bu0 bv0 hbu0 hbv0
      have htop := Wmode_topbit_split k ap aq 1 d0 bu0 bv0 0 ay (by omega) hbu0 hbv0
      simp only [Nat.mul_zero, Nat.add_zero] at htop; rw [htop, ← wht2D_mul_const]
      exact wht2D_congr (fun u0 v0 hu0 hv0 => hf2_eq u0 v0 hu0 hv0) bu0 bv0
    let s1 : Nat := (H - 1) + H * (H - 1)
    let ap_s2 : Nat := if d0 = 0 then ap else ap ^^^ (H - 1)
    let s2 : Nat := ap_s2 + H * aq
    let e1 : Int := signBit ay
    let e2 : Int := if d0 = 0 then 1 else -1
    have hap_s2_lt : ap_s2 < H := by
      dsimp only [ap_s2]; split; exact hap; exact xor_lt_two_pow hap (by omega)
    have hs1 : s1 < 2 ^ (2 * m) := by
      dsimp only [s1]; rw [hKeq]
      have h1 : H * (H - 1 + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hs2 : s2 < 2 ^ (2 * m) := by
      dsimp only [s2]; rw [hKeq]
      have hap' : ap < H := hap; have haq' : aq < H := haq
      have h1 : H * (aq + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hs1_ne : s1 ≠ 0 := by dsimp only [s1]; omega
    have hs2_ne : s2 ≠ 0 := by
      intro h
      have h1 : ap_s2 = 0 := by have := add_mul_pow_mod (b := aq) hap_s2_lt; rw [show ap_s2 + H * aq = s2 from rfl, h] at this; omega
      have h2 : aq = 0 := by have := add_mul_pow_div (b := aq) hap_s2_lt; rw [show ap_s2 + H * aq = s2 from rfl, h, Nat.zero_div] at this; omega
      dsimp only [ap_s2] at h1; split at h1
      · exact hnc ⟨Or.inl h1, Or.inl h2⟩
      · have hp : ap = H - 1 := by rw [← xor_cancel_right ap (H - 1), h1, Nat.zero_xor]
        exact hnc ⟨Or.inr hp, Or.inl h2⟩
    have hs12 : s1 ≠ s2 := by
      intro h
      have h1 : ap_s2 = H - 1 := by
        have := add_mul_pow_mod (b := aq) hap_s2_lt
        rw [show ap_s2 + H * aq = s2 from rfl, ← h, add_mul_pow_mod (b := H - 1) (by omega : H - 1 < H)] at this; omega
      have h2 : aq = H - 1 := by
        have := add_mul_pow_div (b := aq) hap_s2_lt
        rw [show ap_s2 + H * aq = s2 from rfl, ← h, add_mul_pow_div (b := H - 1) (by omega : H - 1 < H)] at this; omega
      dsimp only [ap_s2] at h1; split at h1
      · exact hnc ⟨Or.inr h1, Or.inr h2⟩
      · have hp : ap = 0 := by rw [← xor_cancel_right ap (H - 1), h1, Nat.xor_self]
        exact hnc ⟨Or.inl hp, Or.inr h2⟩
    have hdisj : ∀ bu0 bv0, bu0 < H → bv0 < H → wht2D m f1 bu0 bv0 = 0 ∨ wht2D m f2 bu0 bv0 = 0 := by
      intro bu0 bv0 hbu0 hbv0
      by_cases hS : isSurvG8 k ap aq 0 (1 - d0) (bu0 + H * 0) (bv0 + H * ay)
      · right
        have hns : ¬ isSurvG8 k ap aq 1 d0 (bu0 + H * 0) (bv0 + H * ay) := by
          intro hS2
          have h1 := (isSurvG8_topbit_iff k ap aq 0 (1 - d0) bu0 bv0 0 ay (by omega) hap haq hbu0 hbv0 (by decide) hay).mp hS
          have h2 := (isSurvG8_topbit_iff k ap aq 1 d0 bu0 bv0 0 ay (by omega) hap haq hbu0 hbv0 (by decide) hay).mp hS2
          have heq := h1.1.symm.trans h2.1
          have : signBit (1 - d0 + aq % 2 + 0) = - signBit (d0 + aq % 2 + 0) := by
            rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd <;>
            rcases (by omega : aq % 2 = 0 ∨ aq % 2 = 1) with hq | hq <;> rw [hd, hq] <;> decide
          rw [this] at heq; rcases signBit_cases (d0 + aq % 2 + 0) with h | h <;> rw [h] at heq <;> omega
        have hw0 := Wmode_eq_zero_of_not_isSurvG8 k ap aq 1 d0 bu0 (bv0 + H * ay) (by omega) hapR haqR (by omega) (by simpa using hns)
        rw [hW2 bu0 bv0 hbu0 hbv0] at hw0; omega
      · left
        have hw0 := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 (1 - d0) bu0 (bv0 + H * ay) (by omega) hapR haqR (by omega) (by simpa using hS)
        rw [hW1 bu0 bv0 hbu0 hbv0] at hw0; omega
    have hg_pm1 : ∀ u0 v0, u0 < H → v0 < H → f1 u0 v0 + f2 u0 v0 = 1 ∨ f1 u0 v0 + f2 u0 v0 = -1 := by
      intro u0 v0 hu0 hv0
      have hL := hL1a u0 v0 hu0 hv0
      have h1 := hf1_eq u0 v0 hu0 hv0; have h2 := hf2_eq u0 v0 hu0 hv0
      have hA := hJdom_val 0 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      have hB := hJdom_val 1 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hA hB
      rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
      · rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> rw [hA] at h1 hL <;> rw [hB] at h2 hL <;> omega
      · rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> rw [hA] at h1 hL <;> rw [hB] at h2 hL <;> omega
    have hsym1 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s1) =
        e1 * pack2D m (fun u v => f1 u v + f2 u v) x := by
      intro x hx
      have hxm : x % H < H := Nat.mod_lt x hHpos
      have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H ^^^ (H - 1)) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := m) hxm (by omega)
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm (by omega)),
        add_mul_pow_div (xor_lt_two_pow hxm (by omega))]
      have hJ1u := Jmode_symm_ubar k ap aq 0 (1 - d0) 0 ay (x % H) (x / H ^^^ (H - 1)) (by omega) hap hxm (by omega)
      have hJ1v := Jmode_symm_vbar k ap aq 0 (1 - d0) 0 ay (x % H) (x / H) (by omega) haq hxd (by omega)
      have hJ2u := Jmode_symm_ubar k ap aq 1 d0 0 ay (x % H) (x / H ^^^ (H - 1)) (by omega) hap hxm (by omega)
      have hJ2v := Jmode_symm_vbar k ap aq 1 d0 0 ay (x % H) (x / H) (by omega) haq hxd (by omega)
      dsimp only at hJ1u hJ1v hJ2u hJ2v
      have h1a := hf1_eq (x % H) (x / H) hxm hxd
      have h1b := hf1_eq (x % H ^^^ (H - 1)) (x / H ^^^ (H - 1)) (xor_lt_two_pow hxm (by omega)) (xor_lt_two_pow hxd (by omega))
      have h2a := hf2_eq (x % H) (x / H) hxm hxd
      have h2b := hf2_eq (x % H ^^^ (H - 1)) (x / H ^^^ (H - 1)) (xor_lt_two_pow hxm (by omega)) (xor_lt_two_pow hxd (by omega))
      have hsA : signBit (1 - d0 + aq % 2 + 0) * signBit (1 - d0 + ap % 2 + ay) = e1 := by
        rw [← signBit_add]; apply signBit_eq_of_mod2; omega
      have hsB : signBit (d0 + aq % 2 + 0) * signBit (d0 + ap % 2 + ay) = e1 := by
        rw [← signBit_add]; apply signBit_eq_of_mod2; omega
      rw [hJ1v, ← Int.mul_assoc, hsA] at hJ1u
      rw [hJ2v, ← Int.mul_assoc, hsB] at hJ2u
      dsimp only [H, m] at h1a h1b h2a h2b hJ1u hJ2u ⊢
      rcases signBit_cases ay with hs | hs <;> dsimp only [e1] at hJ1u hJ2u ⊢ <;> rw [hs] at hJ1u hJ2u ⊢ <;> omega
    have hsym2 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s2) =
        e2 * pack2D m (fun u v => f1 u v + f2 u v) x := by
      intro x hx
      have hxm : x % H < H := Nat.mod_lt x hHpos
      have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s2 = (x % H ^^^ ap_s2) + H * (x / H ^^^ aq) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := m) hxm hap_s2_lt
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm hap_s2_lt),
        add_mul_pow_div (xor_lt_two_pow hxm hap_s2_lt)]
      have h1a := hf1_eq (x % H) (x / H) hxm hxd
      have h1b := hf1_eq (x % H ^^^ ap_s2) (x / H ^^^ aq) (xor_lt_two_pow hxm hap_s2_lt) (xor_lt_two_pow hxd haq)
      have h2a := hf2_eq (x % H) (x / H) hxm hxd
      have h2b := hf2_eq (x % H ^^^ ap_s2) (x / H ^^^ aq) (xor_lt_two_pow hxm hap_s2_lt) (xor_lt_two_pow hxd haq)
      by_cases hd0 : d0 = 0
      · have hap_eq : ap_s2 = ap := by simp [ap_s2, hd0]
        have he2_eq : e2 = 1 := by simp [e2, hd0]
        rw [hap_eq] at h1b h2b ⊢; rw [he2_eq]
        have hJ1 := Jmode_symm_shift k ap aq 0 (1 - d0) 0 ay (x % H) (x / H) hap haq hxm hxd (by omega)
        have hJ2 := Jmode_symm_shift k ap aq 1 d0 0 ay (x % H) (x / H) hap haq hxm hxd (by omega)
        simp only [hd0, Nat.zero_mul, Nat.mul_zero, show signBit 0 = 1 by decide, Int.one_mul] at hJ1 hJ2 h1a h1b h2a h2b
        dsimp only [H, m] at h1a h1b h2a h2b hJ1 hJ2 ⊢
        omega
      · have hd1 : d0 = 1 := by omega
        have hap_eq : ap_s2 = ap ^^^ (H - 1) := by simp [ap_s2, hd1]
        have he2_eq : e2 = -1 := by simp [e2, hd1]
        rw [hap_eq] at h1b h2b ⊢; rw [he2_eq]
        have hassoc : x % H ^^^ (ap ^^^ (H - 1)) = (x % H ^^^ ap) ^^^ (H - 1) := (Nat.xor_assoc _ _ _).symm
        rw [hassoc] at h1b h2b ⊢
        have hJ1u := Jmode_symm_ubar k ap aq 0 (1 - d0) 0 ay (x % H ^^^ ap) (x / H ^^^ aq) (by omega) hap (xor_lt_two_pow hxm hap) (by omega)
        have hJ1s := Jmode_symm_shift k ap aq 0 (1 - d0) 0 ay (x % H) (x / H) hap haq hxm hxd (by omega)
        have hJ2u := Jmode_symm_ubar k ap aq 1 d0 0 ay (x % H ^^^ ap) (x / H ^^^ aq) (by omega) hap (xor_lt_two_pow hxm hap) (by omega)
        have hJ2s := Jmode_symm_shift k ap aq 1 d0 0 ay (x % H) (x / H) hap haq hxm hxd (by omega)
        dsimp only at hJ1u hJ2u
        have hq1 : aq % 2 = 1 := by omega
        simp only [hd1, hq1, Nat.add_zero, Nat.zero_mul, Nat.mul_one,
          show 1 - 1 = 0 by rfl, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
          show signBit (1 + 1) = 1 by decide] at hJ1u hJ1s hJ2u hJ2s h1a h1b h2a h2b
        dsimp only [H, m] at h1a h1b h2a h2b hJ1u hJ1s hJ2u hJ2s ⊢
        omega
    have hodd_g : ∀ bu0 bv0, bu0 < H → bv0 < H →
        chi (2 * m) (bu0 + H * bv0) s1 = e1 ∧ chi (2 * m) (bu0 + H * bv0) s2 = e2 →
        ((wht2D m f1 bu0 bv0 + wht2D m f2 bu0 bv0) / 8) % 2 ≠ 0 := by
      intro bu0 bv0 hbu0 hbv0 ⟨hc1, hc2⟩
      have hch1 : chi (2 * m) (bu0 + H * bv0) s1 = chi m bu0 (H - 1) * chi m bv0 (H - 1) :=
        chi_pack2D m (H - 1) (H - 1) bu0 bv0 (by omega) hbu0
      have hch2 : chi (2 * m) (bu0 + H * bv0) s2 = chi m bu0 ap_s2 * chi m bv0 aq :=
        chi_pack2D m ap_s2 aq bu0 bv0 hap_s2_lt hbu0
      rw [hch1] at hc1; rw [hch2] at hc2
      have hcb : chi m bu0 (H - 1) = 1 ∨ chi m bu0 (H - 1) = -1 := by unfold chi signBit; split <;> simp
      have hiffA := isSurvG8_topbit_iff k ap aq 0 (1 - d0) bu0 bv0 0 ay (by omega) hap haq hbu0 hbv0 (by decide) hay
      have hiffB := isSurvG8_topbit_iff k ap aq 1 d0 bu0 bv0 0 ay (by omega) hap haq hbu0 hbv0 (by decide) hay
      dsimp only at hiffA hiffB
      have hSA_or_SB : isSurvG8 k ap aq 0 (1 - d0) (bu0 + H * 0) (bv0 + H * ay) ∨
          isSurvG8 k ap aq 1 d0 (bu0 + H * 0) (bv0 + H * ay) := by
        rw [hiffA, hiffB]
        by_cases hd0 : d0 = 0
        · have hq0 : aq % 2 = 0 := by omega
          have hp0 : ap % 2 = 0 := by omega
          have hap_eq : ap_s2 = ap := by simp [ap_s2, hd0]
          have he2_eq : e2 = 1 := by simp [e2, hd0]
          rw [hap_eq, he2_eq] at hc2
          simp only [hd0, hq0, hp0, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_zero,
            show 1 - 0 = 1 by rfl, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide]
          rcases hcb with hcb | hcb
          · right; refine ⟨hcb, ?_, hc2⟩
            dsimp only [e1] at hc1; rw [hcb, Int.one_mul] at hc1; exact hc1
          · left; refine ⟨hcb, ?_, hc2⟩
            dsimp only [e1, m, H] at hc1; rw [hcb] at hc1
            have hsb : signBit (1 + ay) = - signBit ay := by
              rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> decide
            rw [hsb]; omega
        · have hd1 : d0 = 1 := by omega
          have hq1 : aq % 2 = 1 := by omega
          have hp1 : ap % 2 = 1 := by omega
          have hap_eq : ap_s2 = ap ^^^ (H - 1) := by simp [ap_s2, hd1]
          have he2_eq : e2 = -1 := by simp [e2, hd1]
          rw [hap_eq, he2_eq, chi_xor_right m bu0 ap (H - 1)] at hc2
          simp only [hd1, hq1, hp1, Nat.add_zero, Nat.zero_add, Nat.zero_mul, Nat.mul_one,
            show 1 - 1 = 0 by rfl, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
            show signBit (1 + 1) = 1 by decide]
          rcases hcb with hcb | hcb
          · right; refine ⟨hcb, ?_, ?_⟩
            · dsimp only [e1] at hc1; rw [hcb, Int.one_mul] at hc1
              have h2 : signBit (1 + 1 + ay) = signBit ay := by
                rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> decide
              rw [h2]; exact hc1
            · rw [hcb, Int.mul_one] at hc2; exact hc2
          · left; refine ⟨hcb, ?_, ?_⟩
            · dsimp only [e1, m, H] at hc1; rw [hcb] at hc1
              have hsb : signBit (1 + ay) = - signBit ay := by
                rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> decide
              rw [hsb]; omega
            · rw [hcb] at hc2
              have hc_prod : chi m bu0 ap * chi m bv0 aq = 1 ∨ chi m bu0 ap * chi m bv0 aq = -1 := by
                have h1 : chi m bu0 ap = 1 ∨ chi m bu0 ap = -1 := by unfold chi signBit; split <;> simp
                have h2 : chi m bv0 aq = 1 ∨ chi m bv0 aq = -1 := by unfold chi signBit; split <;> simp
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
              rcases hc_prod with hp | hp <;> grind
      have hbu0R : bu0 < R := by omega
      have hbv_ayR : bv0 + H * ay < R := by rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
      rcases hSA_or_SB with hSA | hSA
      · have hnsB : ¬ isSurvG8 k ap aq 1 d0 (bu0 + H * 0) (bv0 + H * ay) := by
          intro hSB
          have h1 := hiffA.mp hSA
          have h2 := hiffB.mp hSB
          have heq := h1.1.symm.trans h2.1
          have : signBit (1 - d0 + aq % 2 + 0) = - signBit (d0 + aq % 2 + 0) := by
            rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd <;>
            rcases (by omega : aq % 2 = 0 ∨ aq % 2 = 1) with hq | hq <;> rw [hd, hq] <;> decide
          rw [this] at heq; rcases signBit_cases (d0 + aq % 2 + 0) with h | h <;> rw [h] at heq <;> omega
        have hw20 : wht2D m f2 bu0 bv0 = 0 := by
          have := Wmode_eq_zero_of_not_isSurvG8 k ap aq 1 d0 bu0 (bv0 + H * ay) (by omega) hapR haqR (by omega) (by simpa using hnsB)
          rw [hW2 bu0 bv0 hbu0 hbv0] at this; omega
        have hdomA := hHasDom.2 0 (1 - d0) bu0 (bv0 + H * ay) (by decide) (by omega) hbu0R hbv_ayR
        have hpA : (0 + (1 - d0)) % 2 = 1 - ap % 2 := by dsimp only [d0]; omega
        simp only [Nat.mul_zero, Nat.add_zero] at hSA
        simp only [hpA, hSA, and_self, ↓reduceIte] at hdomA
        rw [hW1 bu0 bv0 hbu0 hbv0] at hdomA
        rw [hw20, Int.add_zero]
        have hdiv : (2 * wht2D m f1 bu0 bv0) / 16 = wht2D m f1 bu0 bv0 / 8 := by omega
        rwa [hdiv] at hdomA
      · have hnsA : ¬ isSurvG8 k ap aq 0 (1 - d0) (bu0 + H * 0) (bv0 + H * ay) := by
          intro hSB
          have h1 := hiffA.mp hSB
          have h2 := hiffB.mp hSA
          have heq := h1.1.symm.trans h2.1
          have : signBit (1 - d0 + aq % 2 + 0) = - signBit (d0 + aq % 2 + 0) := by
            rcases (by omega : d0 = 0 ∨ d0 = 1) with hd | hd <;>
            rcases (by omega : aq % 2 = 0 ∨ aq % 2 = 1) with hq | hq <;> rw [hd, hq] <;> decide
          rw [this] at heq; rcases signBit_cases (d0 + aq % 2 + 0) with h | h <;> rw [h] at heq <;> omega
        have hw10 : wht2D m f1 bu0 bv0 = 0 := by
          have := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 (1 - d0) bu0 (bv0 + H * ay) (by omega) hapR haqR (by omega) (by simpa using hnsA)
          rw [hW1 bu0 bv0 hbu0 hbv0] at this; omega
        have hdomB := hHasDom.2 1 d0 bu0 (bv0 + H * ay) (by decide) (by omega) hbu0R hbv_ayR
        have hpB : (1 + d0) % 2 = 1 - ap % 2 := by dsimp only [d0]; omega
        simp only [Nat.mul_zero, Nat.add_zero] at hSA
        simp only [hpB, hSA, and_self, ↓reduceIte] at hdomB
        rw [hW2 bu0 bv0 hbu0 hbv0] at hdomB
        rw [hw10, Int.zero_add]
        have hdiv : (2 * wht2D m f2 bu0 bv0) / 16 = wht2D m f2 bu0 bv0 / 8 := by omega
        rwa [hdiv] at hdomB
    have he2_cases : e2 = 1 ∨ e2 = -1 := by dsimp only [e2]; split <;> simp
    have hstar := (Jpair_H4_star m s1 s2 (by omega) hs1 hs2 hs1_ne hs2_ne hs12 f1 f2 e1 e2
      (signBit_cases ay) he2_cases hdisj hg_pm1 hsym1 hsym2).1 hodd_g
    rw [hKint] at hstar
    have hsq_eq : sqQ 0 ay = sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (if (wht2D m f1 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f1 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0) +
        (if (wht2D m f2 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f2 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0))) := by
      dsimp only [sqQ]; apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 hbv0
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [hW1 bu0 bv0 hbu0 hbv0, hW2 bu0 bv0 hbu0 hbv0]
      have hd1 : (2 * wht2D m f1 bu0 bv0) / 16 = wht2D m f1 bu0 bv0 / 8 := by omega
      have hd2 : (2 * wht2D m f2 bu0 bv0) / 16 = wht2D m f2 bu0 bv0 / 8 := by omega
      rw [hd1, hd2]
    rw [hsq_eq]; exact hstar
  rw [hodd_split]
  rcases hsqQ_2K 0 (by decide) with ⟨q0, hq0⟩
  rcases hsqQ_2K 1 (by decide) with ⟨q1, hq1⟩
  exact ⟨q0 + q1, by rw [hq0, hq1]; grind⟩

/-- **FAMILY 3 COMPLETE INDUCTIVE STEP (`family3_step`)**:
    Combines `family3_dom_G8` and `family3_odd_sqdiff_4K`! -/
theorem family3_step (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (hpar : ap % 2 = aq % 2)
    (hI_dvd : (64 : Int) ∣ I_val k ap aq)
    (hW1_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 0 0 (ap % 2) (ap % 2))
    (hW2_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 0 1 (1 - ap % 2) (1 - ap % 2))
    (hprev_odd : ((Wmode (k - 1) ap aq 0 0 (ap % 2) (ap % 2) / 16) +
                  (Wmode (k - 1) ap aq 0 1 (1 - ap % 2) (1 - ap % 2) / 16)) % 2 ≠ 0) :
    let R := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
    HasDom k ap aq (1 - ap % 2) ∧
    (4 * K) ∣ odd_sqdiff_sub k ap aq ∧
    (4 * K) ∣ even_w4_sub k ap aq := by
  have ⟨hdvd, hdom, hev⟩ := family3_dom_G8 k ap aq hk hap haq hnc hpar hI_dvd hW1_dvd hW2_dvd hprev_odd
  exact ⟨hdvd, hdom, family3_odd_sqdiff_4K k ap aq hk hap haq hnc hpar hdvd hdom, hev⟩

-- ============================================================================
-- SECTION 4: FAMILY 4 COMPLETE INDUCTIVE STEP (`ap % 2 = 0, aq % 2 = 1`, `(ap,aq) ≠ (0,H-1)`)
-- ============================================================================

/-- Exact `P_val` mod 8 under `(u0, v0) ↦ (u0 ^^^ (H - 1), v0 ^^^ (H - 1))` with top bits `(x2, y2)` (`k ≥ 5`)! -/
theorem P_val_xor_Hm1_Hm1 (k u0 v0 x2 y2 : Nat) (hk : k ≥ 5)
    (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) (hx2 : x2 < 2) (hy2 : y2 < 2) :
    let H := 2 ^ (k - 3)
    P_val k ((u0 ^^^ (H - 1)) + H * x2) ((v0 ^^^ (H - 1)) + H * y2) % 8 =
    (P_val k u0 v0 % 8 + 32 - (1 + 2 * (u0 % 4)) - (1 + 2 * (v0 % 4)) -
      x2 * (1 + 2 * (v0 % 4)) - y2 * (1 + 2 * (u0 % 4))) % 8 := by
  dsimp only
  let H : Nat := 2 ^ (k - 3)
  have hHpos : 0 < H := Nat.two_pow_pos (k - 3)
  have h4H : 4 ∣ H := by
    refine ⟨2 ^ (k - 5), ?_⟩
    show 2 ^ (k - 3) = 4 * 2 ^ (k - 5)
    have h : k - 3 = (k - 5) + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_comm]
  have h2H_eq : 2 ^ (k - 2) = 2 * H := by
    have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hu_sub : u0 ^^^ (H - 1) = H - 1 - u0 := xor_pow_sub_one_eq_sub hu0
  have hv_sub : v0 ^^^ (H - 1) = H - 1 - v0 := xor_pow_sub_one_eq_sub hv0
  let A : Nat := 1 + 2 * u0; let B : Nat := 1 + 2 * v0
  have hA_lt : A < 2 * H := by dsimp only [A, H]; omega
  have hB_lt : B < 2 * H := by dsimp only [B, H]; omega
  have hU : 1 + 2 * ((u0 ^^^ (H - 1)) + H * x2) = 2 * H * (1 + x2) - A := by
    rw [hu_sub]; dsimp only [A, H]
    rcases (by omega : x2 = 0 ∨ x2 = 1) with rfl | rfl <;> omega
  have hV : 1 + 2 * ((v0 ^^^ (H - 1)) + H * y2) = 2 * H * (1 + y2) - B := by
    rw [hv_sub]; dsimp only [B, H]
    rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;> omega
  have hprod : (2 * H * (1 + x2) - A) * (2 * H * (1 + y2) - B) +
      (2 * H) * ((1 + x2) * B + (1 + y2) * A) =
      (2 * H) * (2 * H * (1 + x2) * (1 + y2)) + A * B := by
    have h1 : A ≤ 2 * H * (1 + x2) := by
      have : 2 * H * 1 ≤ 2 * H * (1 + x2) := Nat.mul_le_mul_left (2 * H) (by omega); omega
    have h2 : B ≤ 2 * H * (1 + y2) := by
      have : 2 * H * 1 ≤ 2 * H * (1 + y2) := Nat.mul_le_mul_left (2 * H) (by omega); omega
    apply Int.ofNat.inj
    push_cast [Int.ofNat_sub h1, Int.ofNat_sub h2]
    grind
  have hdiv : P_val k ((u0 ^^^ (H - 1)) + H * x2) ((v0 ^^^ (H - 1)) + H * y2) +
      ((1 + x2) * B + (1 + y2) * A) =
      2 * H * (1 + x2) * (1 + y2) + P_val k u0 v0 := by
    unfold P_val
    rw [hU, hV, h2H_eq]
    have hL := Nat.add_mul_div_left ((2 * H * (1 + x2) - A) * (2 * H * (1 + y2) - B))
      ((1 + x2) * B + (1 + y2) * A) (by omega : 0 < 2 * H)
    have hR := Nat.add_mul_div_left (A * B) (2 * H * (1 + x2) * (1 + y2)) (by omega : 0 < 2 * H)
    rw [hprod] at hL; rw [Nat.add_comm] at hR; dsimp only [A, B] at hL hR ⊢; omega
  rcases h4H with ⟨qH, hqH⟩
  have h8_term : (2 * H * (1 + x2) * (1 + y2)) % 8 = 0 := by
    rw [hqH]; have : 2 * (4 * qH) * (1 + x2) * (1 + y2) = 8 * (qH * (1 + x2) * (1 + y2)) := by grind
    rw [this]; omega
  dsimp only [H, A, B] at hdiv h8_term ⊢
  rcases (by omega : x2 = 0 ∨ x2 = 1) with rfl | rfl <;>
  rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hdiv h8_term ⊢ <;> omega

/-- Exact `L2d` pointwise bijection for Family 4 (`ap % 2 = 0, aq % 2 = 1`, ALL `k ≥ 6`):
    `Fmode k ap aq 0 t (u ^^^ (H - 1)) (v ^^^ (H - 1))`
    `= signBit (1 + ap1 + aq1 + t) * chi r du u * chi r dv v * Fmode k ap aq 1 (1 - t) u v`
    where `(du, dv) = if t = 0 then (H, 1) else (1, H)`! -/
theorem Fmode_f4_L2d_bijection (k ap aq t u v : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (ht : t < 2)
    (hu : u < 2 ^ (k - 2)) (hv : v < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3); let r := k - 2
    let du := if t = 0 then H else 1
    let dv := if t = 0 then 1 else H
    Fmode k ap aq 0 t (u ^^^ (H - 1)) (v ^^^ (H - 1)) =
      signBit (1 + ap / 2 % 2 + aq / 2 % 2 + t) *
      chi r du u * chi r dv v * Fmode k ap aq 1 (1 - t) u v := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r
  let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  let u0 := u % H; let x2 := u / H
  let v0 := v % H; let y2 := v / H
  have hu0 : u0 < H := Nat.mod_lt u hHpos
  have hv0 : v0 < H := Nat.mod_lt v hHpos
  have hx2 : x2 < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hu)
  have hy2 : y2 < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hv)
  have hu_eq : u = u0 + H * x2 := by dsimp only [u0, x2]; have := Nat.div_add_mod u H; omega
  have hv_eq : v = v0 + H * y2 := by dsimp only [v0, y2]; have := Nat.div_add_mod v H; omega
  have hu_bar : u ^^^ (H - 1) = (u0 ^^^ (H - 1)) + H * x2 := by
    have h1 : H - 1 = (H - 1) + H * 0 := by omega
    conv => lhs; arg 1; rw [hu_eq]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) hu0 (by omega), Nat.xor_zero]
  have hv_bar : v ^^^ (H - 1) = (v0 ^^^ (H - 1)) + H * y2 := by
    have h1 : H - 1 = (H - 1) + H * 0 := by omega
    conv => lhs; arg 1; rw [hv_eq]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) hv0 (by omega), Nat.xor_zero]
  have hxu : u ^^^ ap = (u0 ^^^ ap) + H * x2 := by
    have h1 : ap = ap + H * 0 := by omega
    conv => lhs; arg 1; rw [hu_eq]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) hu0 hap, Nat.xor_zero]
  have hxv : v ^^^ aq = (v0 ^^^ aq) + H * y2 := by
    have h1 : aq = aq + H * 0 := by omega
    conv => lhs; arg 1; rw [hv_eq]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) hv0 haq, Nat.xor_zero]
  have hxu_bar : (u ^^^ (H - 1)) ^^^ ap = ((u0 ^^^ ap) ^^^ (H - 1)) + H * x2 := by
    have h1 : ap = ap + H * 0 := by omega
    rw [hu_bar]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) (xor_lt_two_pow hu0 (by omega)) hap, Nat.xor_zero,
        Nat.xor_assoc u0 (H - 1) ap, Nat.xor_comm (H - 1) ap, ← Nat.xor_assoc]
  have hxv_bar : (v ^^^ (H - 1)) ^^^ aq = ((v0 ^^^ aq) ^^^ (H - 1)) + H * y2 := by
    have h1 : aq = aq + H * 0 := by omega
    rw [hv_bar]
    conv => lhs; arg 2; rw [h1]
    rw [xor_add_mul_pow (r := m) (xor_lt_two_pow hv0 (by omega)) haq, Nat.xor_zero,
        Nat.xor_assoc v0 (H - 1) aq, Nat.xor_comm (H - 1) aq, ← Nat.xor_assoc]
  rw [Fmode_eq_modeVal8 k ap aq 0 t _ _ (by omega), Fmode_eq_modeVal8 k ap aq 1 (1 - t) u v (by omega)]
  rw [hxu_bar, hxv_bar, hu_bar, hv_bar]
  conv => rhs; arg 2; rw [hu_eq, hv_eq]
  rw [show ((u0 + H * x2) ^^^ ap) = (u0 ^^^ ap) + H * x2 by rw [← hu_eq, hxu],
      show ((v0 + H * y2) ^^^ aq) = (v0 ^^^ aq) + H * y2 by rw [← hv_eq, hxv]]
  rw [P_val_xor_Hm1_Hm1 k u0 v0 x2 y2 (by omega) hu0 hv0 hx2 hy2,
      P_val_xor_Hm1_Hm1 k (u0 ^^^ ap) (v0 ^^^ aq) x2 y2 (by omega) (xor_lt_two_pow hu0 hap) (xor_lt_two_pow hv0 haq) hx2 hy2,
      P_val_shift_H k u0 v0 x2 y2 (by omega),
      P_val_shift_H k (u0 ^^^ ap) (v0 ^^^ aq) x2 y2 (by omega)]
  have hap4 : ap % 4 = 2 * ap1 := by dsimp only [ap1]; omega
  have haq4 : aq % 4 = 1 + 2 * aq1 := by dsimp only [aq1]; omega
  rw [xor_mod4_eq_xor2 u0 ap, xor_mod4_eq_xor2 v0 aq, hap4, haq4]
  have hL := thm_F_L2d_offdiag_ne_bijection ap1 aq1 t (u0 % 4) (v0 % 4) x2 y2
    (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8)
    (by omega) (by omega) ht (by omega) (by omega) hx2 hy2
  dsimp only at hL
  rw [hL, ← signBit_eq_pm1]
  have hchi_H : ∀ w, chi r H w = signBit (w / H) := by
    intro w; have h := chi_pow2 r m w (by omega)
    unfold bit at h; rw [signBit_mod2] at h; exact h
  have hchi_1 : ∀ w, chi r 1 w = signBit (w % 2) := fun w => chi_one_left r w (by omega)
  have h4H : 4 ∣ H := by
    refine ⟨2 ^ (k - 5), ?_⟩
    show 2 ^ (k - 3) = 4 * 2 ^ (k - 5)
    have h : k - 3 = (k - 5) + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_comm]
  have hm_u : u0 % 4 % 2 = u % 2 := by
    dsimp only [u0]; rcases h4H with ⟨qH, hqH⟩
    have hd := Nat.div_add_mod u H
    rw [hqH] at hd ⊢
    have h2 : (4 * qH) * (u / (4 * qH)) = 2 * (2 * qH * (u / (4 * qH))) := by grind
    omega
  have hm_v : v0 % 4 % 2 = v % 2 := by
    dsimp only [v0]; rcases h4H with ⟨qH, hqH⟩
    have hd := Nat.div_add_mod v H
    rw [hqH] at hd ⊢
    have h2 : (4 * qH) * (v / (4 * qH)) = 2 * (2 * qH * (v / (4 * qH))) := by grind
    omega
  dsimp only [r, H, m] at hchi_H hchi_1
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · simp only [↓reduceIte, hchi_H, hchi_1, hm_v]
    rw [← signBit_add, ← signBit_add]; congr 1; apply signBit_eq_of_mod2; dsimp only [x2, H, m]; omega
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hchi_H, hchi_1, hm_u]
    rw [← signBit_add, ← signBit_add]; congr 1; apply signBit_eq_of_mod2; dsimp only [y2, H, m]; omega

/-- Exact `Wmode` `L2d` bijection for Family 4 (`ap % 2 = 0, aq % 2 = 1`, ALL `k ≥ 6`):
    `Wmode k ap aq 0 t bu bv`
    `= chi r bu (H - 1) * chi r bv (H - 1) * signBit (1 + ap1 + aq1 + t) * Wmode k ap aq 1 (1 - t) (bu ^^^ du) (bv ^^^ dv)`! -/
theorem Wmode_f4_L2d_bijection (k ap aq t bu bv : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (ht : t < 2) :
    let H := 2 ^ (k - 3); let r := k - 2
    let du := if t = 0 then H else 1
    let dv := if t = 0 then 1 else H
    Wmode k ap aq 0 t bu bv =
      chi r bu (H - 1) * chi r bv (H - 1) * signBit (1 + ap / 2 % 2 + aq / 2 % 2 + t) *
      Wmode k ap aq 1 (1 - t) (bu ^^^ du) (bv ^^^ dv) := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r
  let du : Nat := if t = 0 then H else 1
  let dv : Nat := if t = 0 then 1 else H
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hH1_lt : H - 1 < R := by omega
  unfold Wmode wht2D
  conv => lhs; rw [← sumInt_xor_reindex r (H - 1) hH1_lt]
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro u hu
  conv => lhs; rw [← sumInt_xor_reindex r (H - 1) hH1_lt]
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro v hv
  rw [Fmode_f4_L2d_bijection k ap aq t u v hk hap haq hp0 hq1 ht hu hv,
      chi_xor_right r bu u (H - 1), chi_xor_right r bv v (H - 1),
      chi_xor_left r bu du u, chi_xor_left r bv dv v]
  dsimp only [du, dv, H, r]; grind

/-- Exact `isSurvG8` bijection under `L2d` for Family 4! -/
theorem isSurvG8_f4_L2d_iff (k ap aq t bu bv : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (ht : t < 2) :
    let H := 2 ^ (k - 3)
    let du := if t = 0 then H else 1
    let dv := if t = 0 then 1 else H
    isSurvG8 k ap aq 0 t bu bv ↔ isSurvG8 k ap aq 1 (1 - t) (bu ^^^ du) (bv ^^^ dv) := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2; let H : Nat := 2 ^ m; let R : Nat := 2 ^ r
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hchi_H_R1 : chi r H (R - 1) = -1 := by
    have h := chi_pow2 r m (R - 1) (by omega)
    have hbit : bit m (R - 1) = 1 := by
      unfold bit
      have hR1 : R - 1 = (H - 1) + H * 1 := by omega
      have hd : (R - 1) / 2 ^ m = 1 := by rw [hR1]; exact add_mul_pow_div (by omega : H - 1 < 2 ^ m)
      rw [hd]
    rw [hbit] at h; simpa [H, signBit] using h
  have hchi_1_R1 : chi r 1 (R - 1) = -1 := by
    rw [chi_one_left r (R - 1) (by omega)]
    have hodd : (R - 1) % 2 = 1 := by omega
    rw [hodd]; decide
  have hchi_H_lt : ∀ c, c < H → chi r H c = 1 := by
    intro c hc; have h := chi_pow2 r m c (by omega)
    have hbit : bit m c = 0 := by unfold bit; rw [Nat.div_eq_of_lt hc]
    rw [hbit] at h; simpa [H, signBit] using h
  have hchi_1_ap : chi r 1 ap = 1 := by rw [chi_one_left r ap (by omega), hp0]; decide
  have hchi_1_aq : chi r 1 aq = -1 := by rw [chi_one_left r aq (by omega), hq1]; decide
  dsimp only [r, R, H, m] at hchi_H_R1 hchi_1_R1 hchi_H_lt hchi_1_ap hchi_1_aq
  unfold isSurvG8
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · simp only [↓reduceIte, show 1 - 0 = 1 by rfl, hp0, hq1,
      chi_xor_left (k - 2) bu (2 ^ (k - 3)), chi_xor_left (k - 2) bv 1,
      hchi_H_R1, hchi_1_R1, hchi_H_lt ap hap, hchi_1_aq,
      show signBit (0 + 1) = -1 by decide, show signBit (1 + 1) = 1 by decide,
      show signBit (0 + 0) = 1 by decide,
      Int.mul_one, Int.mul_neg]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by omega, by omega, by omega⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, show 1 - 1 = 0 by rfl, hp0, hq1,
      chi_xor_left (k - 2) bu 1, chi_xor_left (k - 2) bv (2 ^ (k - 3)),
      hchi_H_R1, hchi_1_R1, hchi_1_ap, hchi_H_lt aq haq,
      show signBit (1 + 1) = 1 by decide, show signBit (0 + 1) = -1 by decide,
      show signBit (0 + 0) = 1 by decide,
      Int.mul_one, Int.mul_neg]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by omega, by omega, by omega⟩

/-- **FAMILY 4 CORE ENGINE (`family4_step_core`)**:
    For ALL `k ≥ 6` and ANY `(ap, aq) ∈ [0, H)^2` with `ap % 2 = 0, aq % 2 = 1, (ap, aq) ≠ (0, H - 1)`,
    given the quadrant parity witness `hdom_s` on `s_{0, t, 0, ay}`:
    1. `16 ∣ Wmode k ap aq sig t bu bv` everywhere,
    2. `HasDom k ap aq dom`,
    3. `4 * K ∣ odd_sqdiff_sub k ap aq`,
    4. `4 * K ∣ even_w4_sub k ap aq`! -/
theorem family4_step_core (k ap aq dom : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (hne : ¬ (ap = 0 ∧ aq = 2 ^ (k - 3) - 1))
    (hdom_lt : dom < 2)
    (hdom_s : ∀ t ay, t < 2 → ay < 2 →
      (sumInt (2 ^ (k - 3)) (fun u0 => sumInt (2 ^ (k - 3)) (fun v0 =>
        if Jmode k ap aq 0 t 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) / 8) % 2 =
      if t = dom then 1 else 0) :
    let R := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
    HasDom k ap aq dom ∧
    (4 * K) ∣ odd_sqdiff_sub k ap aq ∧
    (4 * K) ∣ even_w4_sub k ap aq := by
  dsimp only
  let m : Nat := k - 3; let r : Nat := k - 2
  let H : Nat := 2 ^ m; let R : Nat := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hKeq : (2 ^ (2 * m) : Nat) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hKint : (2 : Int) ^ (2 * m) = K := by dsimp only [K, m]; congr 1; omega
  have h64K : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  have hapR : ap < R := by change ap < H at hap; omega
  have haqR : aq < R := by change aq < H at haq; omega
  have hnc : ¬ ((ap = 0 ∨ ap = H - 1) ∧ (aq = 0 ∨ aq = H - 1)) := by
    have hH1_odd : (H - 1) % 2 = 1 := by
      have h2H : 2 ∣ H := ⟨2 ^ (k - 4), by
        show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
        rw [h, Nat.pow_succ, Nat.mul_comm]⟩
      omega
    rintro ⟨hp | hp, hq | hq⟩
    · omega
    · exact hne ⟨hp, hq⟩
    · omega
    · omega
  have hap4 : ap % 4 = 2 * ap1 := by dsimp only [ap1]; omega
  have haq4 : aq % 4 = 1 + 2 * aq1 := by dsimp only [aq1]; omega
  -- Step 1: L1b identities and Jmode ∈ {-2, 0, +2} for ALL (t, ax, ay) at sig = 0!
  have hL1b : ∀ t u0 v0, t < 2 → u0 < H → v0 < H →
      (Jmode k ap aq 0 t 0 0 u0 v0).natAbs + (Jmode k ap aq 0 t 1 1 u0 v0).natAbs = 2 ∧
      (Jmode k ap aq 0 t 0 1 u0 v0).natAbs + (Jmode k ap aq 0 t 1 0 u0 v0).natAbs = 2 := by
    intro t u0 v0 ht hu0 hv0
    simp only [Jmode_eq_J4sum k ap aq 0 t _ _ u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    exact thm_F_L1b_ne_abs ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) t (by omega) (by omega) ht
  have hJ0_val : ∀ t ax ay, t < 2 → ax < 2 → ay < 2 → ∀ u0 v0, u0 < H → v0 < H →
      Jmode k ap aq 0 t ax ay u0 v0 = 0 ∨
      Jmode k ap aq 0 t ax ay u0 v0 = 2 ∨
      Jmode k ap aq 0 t ax ay u0 v0 = -2 := by
    intro t ax ay ht hax hay u0 v0 hu0 hv0
    have h0ay : ∀ ay', ay' < 2 → Jmode k ap aq 0 t 0 ay' u0 v0 = 0 ∨
        Jmode k ap aq 0 t 0 ay' u0 v0 = 2 ∨ Jmode k ap aq 0 t 0 ay' u0 v0 = -2 := by
      intro ay' hay'
      rw [Jmode_eq_J4sum k ap aq 0 t 0 ay' u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
      have h := thm_J00_f4_abs ap1 aq1 (u0 % 4) (v0 % 4)
        (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) t ay' (by omega) (by omega) ht hay'
      dsimp only at h
      split at h <;> split at h <;> rcases signBit_cases _ with hs | hs <;> rw [hs] at h <;>
        exact int_val_02_of_natAbs (by omega)
    have hL := hL1b t u0 v0 ht hu0 hv0
    rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl
    · exact h0ay ay hay
    · rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
      · rcases h0ay 1 (by decide) with h | h | h <;> rw [h] at hL <;> exact int_val_02_of_natAbs (by omega)
      · rcases h0ay 0 (by decide) with h | h | h <;> rw [h] at hL <;> exact int_val_02_of_natAbs (by omega)
  -- Step 2: Apply Jmode_G8_reduce to ALL (0, t, ax, ay)!
  let s0 : Nat → Nat → Nat → Int := fun t ax ay =>
    sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 t ax ay u0 v0 ≠ 0 then 1 else 0))
  have hG8 := fun t ax ay (ht : t < 2) (hax : ax < 2) (hay : ay < 2) =>
    Jmode_G8_reduce k ap aq 0 t ax ay hk hap haq hnc ht hax hay (hJ0_val t ax ay ht hax hay)
  have hKsum : K = sumInt H (fun _ => sumInt H (fun _ => (1 : Int))) := by
    rw [sumInt_congr (fun _ _ => sumInt_const H 1), sumInt_const, Int.mul_one]
    dsimp only [K, H, m]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hs0_all : ∀ t ax ay, t < 2 → ax < 2 → ay < 2 →
      (s0 t ax ay / 8) % 2 = if t = dom then 1 else 0 := by
    intro t ax ay ht hax hay
    rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl
    · exact hdom_s t ay ht hay
    · have hsumK : s0 t 0 (1 - ay) + s0 t 1 ay = K := by
        dsimp only [s0]; rw [hKsum, ← sumInt_add]
        apply sumInt_congr; intro u0 hu0; rw [← sumInt_add]; apply sumInt_congr; intro v0 hv0
        have hL := hL1b t u0 v0 ht hu0 hv0
        have hA := hJ0_val t 0 (1 - ay) ht (by decide) (by omega) u0 v0 hu0 hv0
        have hB := hJ0_val t 1 ay ht (by decide) hay u0 v0 hu0 hv0
        rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
        · exact ind_add_eq_one_of_natAbs_two hA hB hL.2
        · exact ind_add_eq_one_of_natAbs_two hA hB hL.1
      rcases (hG8 t 0 (1 - ay) ht (by decide) (by omega)).1 with ⟨q0, hq0⟩
      rcases (hG8 t 1 ay ht (by decide) hay).1 with ⟨q1, hq1⟩
      rcases h64K with ⟨qK, hqK⟩
      have h0 := hdom_s t (1 - ay) ht (by omega)
      dsimp only [s0] at hsumK ⊢
      rw [hq0, hq1, hqK] at hsumK; rw [hq0] at h0; rw [hq1]
      by_cases htd : t = dom
      · simp only [htd, ↓reduceIte] at h0 ⊢; omega
      · simp only [htd, ↓reduceIte] at h0 ⊢; omega
  -- Step 3: Exact 16 ∣ Wmode and HasDom for sig = 0, then lift to sig = 1 via L2d bijection!
  have hsig0 : ∀ t bu bv, t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k ap aq 0 t bu bv ∧
      (if t = dom ∧ isSurvG8 k ap aq 0 t bu bv then
         (Wmode k ap aq 0 t bu bv / 16) % 2 ≠ 0
       else if isSurvG8 k ap aq 0 t bu bv then
         (32 : Int) ∣ Wmode k ap aq 0 t bu bv
       else Wmode k ap aq 0 t bu bv = 0) := by
    intro t bu bv ht hbu hbv
    have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
    have hbv_eq : bv = bv % H + H * (bv / H) := by have := Nat.div_add_mod bv H; omega
    have hbm : bu % H < H := Nat.mod_lt bu hHpos
    have hbd : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbu)
    have hvm : bv % H < H := Nat.mod_lt bv hHpos
    have hvd : bv / H < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hR2H]; exact hbv)
    have hstep := (hG8 t (bu / H) (bv / H) ht hbd hvd).2 (bu % H) (bv % H) hbm hvm
    have hpar := hs0_all t (bu / H) (bv / H) ht hbd hvd
    dsimp only [s0, H, m] at hpar
    rw [← hbu_eq, ← hbv_eq] at hstep
    refine ⟨hstep.1, ?_⟩
    by_cases hS : isSurvG8 k ap aq 0 t bu bv
    · have h2 := hstep.2; simp only [hS, ↓reduceIte] at h2; dsimp only [H, m] at h2
      by_cases htd : t = dom
      · simp only [hS, and_true]; simp only [htd, ↓reduceIte]
        simp only [htd, ↓reduceIte] at hpar; rw [htd] at h2; rw [h2, hpar]; decide
      · simp only [hS, and_true]; simp only [htd, ↓reduceIte]
        simp only [htd, ↓reduceIte] at hpar
        rcases hstep.1 with ⟨q, hq⟩; rw [hq] at h2 ⊢
        have : q % 2 = 0 := by omega
        exact ⟨q / 2, by omega⟩
    · have h2 := hstep.2; simp only [hS, and_false, ↓reduceIte] at h2 ⊢; exact h2
  -- Helper: L2d bijection flips (1, t) back to (0, 1 - t) with ±1 factor!
  have hL2d_inv : ∀ t bu bv, t < 2 →
      let du := if 1 - t = 0 then H else 1
      let dv := if 1 - t = 0 then 1 else H
      ∃ s : Int, (s = 1 ∨ s = -1) ∧
        Wmode k ap aq 1 t bu bv = s * Wmode k ap aq 0 (1 - t) (bu ^^^ du) (bv ^^^ dv) ∧
        (isSurvG8 k ap aq 1 t bu bv ↔ isSurvG8 k ap aq 0 (1 - t) (bu ^^^ du) (bv ^^^ dv)) := by
    intro t bu bv ht; dsimp only
    let du := if 1 - t = 0 then H else 1
    let dv := if 1 - t = 0 then 1 else H
    have hb := Wmode_f4_L2d_bijection k ap aq (1 - t) (bu ^^^ du) (bv ^^^ dv) hk hap haq hp0 hq1 (by omega)
    have hS := isSurvG8_f4_L2d_iff k ap aq (1 - t) (bu ^^^ du) (bv ^^^ dv) hk hap haq hp0 hq1 (by omega)
    dsimp only at hb hS
    have h1t : 1 - (1 - t) = t := by omega
    rw [h1t, xor_cancel_right bu du, xor_cancel_right bv dv] at hb hS
    let c := chi r (bu ^^^ du) (H - 1) * chi r (bv ^^^ dv) (H - 1) * signBit (1 + ap / 2 % 2 + aq / 2 % 2 + (1 - t))
    have hc : c = 1 ∨ c = -1 := by
      have h1 : chi r (bu ^^^ du) (H - 1) = 1 ∨ chi r (bu ^^^ du) (H - 1) = -1 := by unfold chi signBit; split <;> simp
      have h2 : chi r (bv ^^^ dv) (H - 1) = 1 ∨ chi r (bv ^^^ dv) (H - 1) = -1 := by unfold chi signBit; split <;> simp
      have h3 := signBit_cases (1 + ap / 2 % 2 + aq / 2 % 2 + (1 - t))
      dsimp only [c]; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
    refine ⟨c, hc, ?_, hS.symm⟩
    have hcsq : c * c = 1 := by rcases hc with h | h <;> rw [h] <;> decide
    have hmul : c * Wmode k ap aq 0 (1 - t) (bu ^^^ du) (bv ^^^ dv) =
        c * (c * Wmode k ap aq 1 t bu bv) := congrArg (c * ·) hb
    rw [← Int.mul_assoc, hcsq, Int.one_mul] at hmul; exact hmul.symm
  have hdvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    change bu < R at hbu; change bv < R at hbv
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · exact (hsig0 t bu bv ht hbu hbv).1
    · rcases hL2d_inv t bu bv ht with ⟨s, _, hW, _⟩
      have hdu : (if 1 - t = 0 then H else 1) < R := by split <;> omega
      have hdv : (if 1 - t = 0 then 1 else H) < R := by split <;> omega
      rw [hW]
      exact int_dvd_mul_left s (hsig0 (1 - t) _ _ (by omega) (xor_lt_two_pow hbu hdu) (xor_lt_two_pow hbv hdv)).1
  have hHasDom : HasDom k ap aq dom := by
    refine ⟨hdom_lt, ?_⟩
    intro sig t bu bv hsig ht hbu hbv
    change bu < R at hbu; change bv < R at hbv
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · have h0 := (hsig0 t bu bv ht hbu hbv).2
      have hp : (0 + t) % 2 = dom ↔ t = dom := by omega
      by_cases hS : isSurvG8 k ap aq 0 t bu bv <;> by_cases htd : t = dom
      · simp only [hS, and_true] at h0; simp only [htd, ↓reduceIte] at h0
        simp only [hS, and_true]; simp only [hp.mpr htd, ↓reduceIte]; rwa [htd]
      · have hne' : ¬ ((0 + t) % 2 = dom) := fun hc => htd (hp.mp hc)
        simp only [hS, and_true] at h0; simp only [htd, ↓reduceIte] at h0
        simp only [hS, and_true]; simp only [hne', ↓reduceIte]; exact h0
      · simp only [hS, and_false, ↓reduceIte] at h0 ⊢; exact h0
      · simp only [hS, and_false, ↓reduceIte] at h0 ⊢; exact h0
    · rcases hL2d_inv t bu bv ht with ⟨s, hs, hW, hSiff⟩
      have hdu : (if 1 - t = 0 then H else 1) < R := by split <;> omega
      have hdv : (if 1 - t = 0 then 1 else H) < R := by split <;> omega
      have h0 := hsig0 (1 - t) _ _ (by omega) (xor_lt_two_pow hbu hdu) (xor_lt_two_pow hbv hdv)
      have hp : (1 + t) % 2 = dom ↔ 1 - t = dom := by omega
      rw [hW]
      by_cases hS : isSurvG8 k ap aq 1 t bu bv
      · have hS' := hSiff.mp hS
        by_cases htd : 1 - t = dom
        · simp only [hS, and_true]; simp only [hp.mpr htd, ↓reduceIte]
          have h0' := h0.2; rcases h0.1 with ⟨q, hq⟩
          rw [hq] at h0' ⊢; simp only [hS', and_true] at h0'; simp only [htd, ↓reduceIte] at h0'
          rcases hs with rfl | rfl <;> omega
        · have hne' : ¬ ((1 + t) % 2 = dom) := fun hc => htd (hp.mp hc)
          simp only [hS, and_true]; simp only [hne', ↓reduceIte]
          have h0' := h0.2; simp only [hS', and_true] at h0'; simp only [htd, ↓reduceIte] at h0'
          exact int_dvd_mul_left s h0'
      · have hS' : ¬ isSurvG8 k ap aq 0 (1 - t) _ _ := fun hc => hS (hSiff.mpr hc)
        simp only [hS, and_false, ↓reduceIte]
        have h0' := h0.2; simp only [hS', and_false, ↓reduceIte] at h0'
        rw [h0', Int.mul_zero]
  -- Step 4: By L2d bijection, odd_sqdiff_sub = 2 * odd_mode(0, dom) and even_w4_sub = 2 * even_mode(0, 1 - dom)!
  -- And BOTH modes are divisible by 2 * K via Jpair_H4_star on pairs {(0,0)+(1,1)} and {(0,1)+(1,0)}!
  have hpair_2K : ∀ t ay0, t < 2 → ay0 < 2 →
      let ax1 := 1; let ay1 := 1 - ay0
      let sum_sq := sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (if (Wmode k ap aq 0 t bu0 (bv0 + H * ay0) / 16) % 2 ≠ 0 then
          ((Wmode k ap aq 0 t bu0 (bv0 + H * ay0) / 16) ^ 2 - 1) ^ 2 else 0) +
        (if (Wmode k ap aq 0 t (bu0 + H) (bv0 + H * ay1) / 16) % 2 ≠ 0 then
          ((Wmode k ap aq 0 t (bu0 + H) (bv0 + H * ay1) / 16) ^ 2 - 1) ^ 2 else 0)))
      let sum_ev := sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (Wmode k ap aq 0 t bu0 (bv0 + H * ay0) / 16) ^ 4 +
        (Wmode k ap aq 0 t (bu0 + H) (bv0 + H * ay1) / 16) ^ 4))
      (t = dom → (2 * K) ∣ sum_sq) ∧ (t ≠ dom → (2 * K) ∣ sum_ev) := by
    intro t ay0 ht hay0 ax1 ay1 sum_sq sum_ev
    let f1 : Nat → Nat → Int := fun u0 v0 => Jmode k ap aq 0 t 0 ay0 u0 v0 / 2
    let f2 : Nat → Nat → Int := fun u0 v0 => Jmode k ap aq 0 t 1 ay1 u0 v0 / 2
    have hf1_eq : ∀ u0 v0, u0 < H → v0 < H → Jmode k ap aq 0 t 0 ay0 u0 v0 = 2 * f1 u0 v0 := by
      intro u0 v0 hu0 hv0; dsimp only [f1]
      rcases hJ0_val t 0 ay0 ht (by decide) hay0 u0 v0 hu0 hv0 with h | h | h <;> rw [h] <;> decide
    have hf2_eq : ∀ u0 v0, u0 < H → v0 < H → Jmode k ap aq 0 t 1 ay1 u0 v0 = 2 * f2 u0 v0 := by
      intro u0 v0 hu0 hv0; dsimp only [f2]
      rcases hJ0_val t 1 ay1 ht (by decide) (by omega) u0 v0 hu0 hv0 with h | h | h <;> rw [h] <;> decide
    have hW1 : ∀ bu0 bv0, bu0 < H → bv0 < H →
        Wmode k ap aq 0 t bu0 (bv0 + H * ay0) = 2 * wht2D m f1 bu0 bv0 := by
      intro bu0 bv0 hbu0 hbv0
      have htop := Wmode_topbit_split k ap aq 0 t bu0 bv0 0 ay0 (by omega) hbu0 hbv0
      simp only [Nat.mul_zero, Nat.add_zero] at htop; rw [htop, ← wht2D_mul_const]
      exact wht2D_congr (fun u0 v0 hu0 hv0 => hf1_eq u0 v0 hu0 hv0) bu0 bv0
    have hW2 : ∀ bu0 bv0, bu0 < H → bv0 < H →
        Wmode k ap aq 0 t (bu0 + H) (bv0 + H * ay1) = 2 * wht2D m f2 bu0 bv0 := by
      intro bu0 bv0 hbu0 hbv0
      have htop := Wmode_topbit_split k ap aq 0 t bu0 bv0 1 ay1 (by omega) hbu0 hbv0
      simp only [Nat.mul_one] at htop; rw [htop, ← wht2D_mul_const]
      exact wht2D_congr (fun u0 v0 hu0 hv0 => hf2_eq u0 v0 hu0 hv0) bu0 bv0
    let s1 : Nat := (H - 1) + H * (H - 1)
    let s2 : Nat := ap + H * aq
    let e1 : Int := signBit (1 + ay0)
    have hs1 : s1 < 2 ^ (2 * m) := by
      dsimp only [s1]; rw [hKeq]
      have h1 : H * (H - 1 + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hs2 : s2 < 2 ^ (2 * m) := by
      dsimp only [s2]; rw [hKeq]
      have hap' : ap < H := hap; have haq' : aq < H := haq
      have h1 : H * (aq + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hs1_ne : s1 ≠ 0 := by dsimp only [s1]; omega
    have hs2_ne : s2 ≠ 0 := by
      intro h
      have h2 : aq = 0 := by have := add_mul_pow_div (b := aq) hap; rw [show ap + H * aq = s2 from rfl, h, Nat.zero_div] at this; omega
      omega
    have hs12 : s1 ≠ s2 := by
      intro h
      have h1 : ap = H - 1 := by
        have := add_mul_pow_mod (b := aq) hap
        rw [show ap + H * aq = s2 from rfl, ← h, add_mul_pow_mod (b := H - 1) (by omega : H - 1 < H)] at this; omega
      have h2 : aq = H - 1 := by
        have := add_mul_pow_div (b := aq) hap
        rw [show ap + H * aq = s2 from rfl, ← h, add_mul_pow_div (b := H - 1) (by omega : H - 1 < H)] at this; omega
      exact hnc ⟨Or.inr h1, Or.inr h2⟩
    have hdisj : ∀ bu0 bv0, bu0 < H → bv0 < H → wht2D m f1 bu0 bv0 = 0 ∨ wht2D m f2 bu0 bv0 = 0 := by
      intro bu0 bv0 hbu0 hbv0
      have hiff1 := isSurvG8_topbit_iff k ap aq 0 t bu0 bv0 0 ay0 (by omega) hap haq hbu0 hbv0 (by decide) hay0
      have hiff2 := isSurvG8_topbit_iff k ap aq 0 t bu0 bv0 1 ay1 (by omega) hap haq hbu0 hbv0 (by decide) (by omega)
      dsimp only at hiff1 hiff2
      by_cases hS : isSurvG8 k ap aq 0 t (bu0 + H * 0) (bv0 + H * ay0)
      · right
        have hns : ¬ isSurvG8 k ap aq 0 t (bu0 + H * 1) (bv0 + H * ay1) := by
          intro hS2
          have h1 := (hiff1.mp hS).1; have h2 := (hiff2.mp hS2).1
          have heq := h1.symm.trans h2
          rw [hq1] at heq
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [signBit] at heq
        have hw0 := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 t (bu0 + H) (bv0 + H * ay1) (by omega) hapR haqR ht (by simpa using hns)
        rw [hW2 bu0 bv0 hbu0 hbv0] at hw0; omega
      · left
        have hw0 := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 t bu0 (bv0 + H * ay0) (by omega) hapR haqR ht (by simpa using hS)
        rw [hW1 bu0 bv0 hbu0 hbv0] at hw0; omega
    have hg_pm1 : ∀ u0 v0, u0 < H → v0 < H → f1 u0 v0 + f2 u0 v0 = 1 ∨ f1 u0 v0 + f2 u0 v0 = -1 := by
      intro u0 v0 hu0 hv0
      have hL := hL1b t u0 v0 ht hu0 hv0
      have h1 := hf1_eq u0 v0 hu0 hv0; have h2 := hf2_eq u0 v0 hu0 hv0
      have hA := hJ0_val t 0 ay0 ht (by decide) hay0 u0 v0 hu0 hv0
      have hB := hJ0_val t 1 ay1 ht (by decide) (by omega) u0 v0 hu0 hv0
      rcases (by omega : ay0 = 0 ∨ ay0 = 1) with rfl | rfl
      · dsimp only [ay1] at h2 hB; simp only [show 1 - 0 = 1 by rfl] at h2 hB
        rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> rw [hA] at h1 hL <;> rw [hB] at h2 hL <;> omega
      · dsimp only [ay1] at h2 hB; simp only [show 1 - 1 = 0 by rfl] at h2 hB
        rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> rw [hA] at h1 hL <;> rw [hB] at h2 hL <;> omega
    have hsym1 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s1) =
        e1 * pack2D m (fun u v => f1 u v + f2 u v) x := by
      intro x hx
      have hxm : x % H < H := Nat.mod_lt x hHpos
      have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H ^^^ (H - 1)) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := m) hxm (by omega)
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm (by omega)),
        add_mul_pow_div (xor_lt_two_pow hxm (by omega))]
      have hJ1u := Jmode_symm_ubar k ap aq 0 t 0 ay0 (x % H) (x / H ^^^ (H - 1)) (by omega) hap hxm ht
      have hJ1v := Jmode_symm_vbar k ap aq 0 t 0 ay0 (x % H) (x / H) (by omega) haq hxd ht
      have hJ2u := Jmode_symm_ubar k ap aq 0 t 1 ay1 (x % H) (x / H ^^^ (H - 1)) (by omega) hap hxm ht
      have hJ2v := Jmode_symm_vbar k ap aq 0 t 1 ay1 (x % H) (x / H) (by omega) haq hxd ht
      dsimp only at hJ1u hJ1v hJ2u hJ2v
      have h1a := hf1_eq (x % H) (x / H) hxm hxd
      have h1b := hf1_eq (x % H ^^^ (H - 1)) (x / H ^^^ (H - 1)) (xor_lt_two_pow hxm (by omega)) (xor_lt_two_pow hxd (by omega))
      have h2a := hf2_eq (x % H) (x / H) hxm hxd
      have h2b := hf2_eq (x % H ^^^ (H - 1)) (x / H ^^^ (H - 1)) (xor_lt_two_pow hxm (by omega)) (xor_lt_two_pow hxd (by omega))
      have hs1_eq : signBit (t + aq % 2 + 0) * signBit (t + ap % 2 + ay0) = e1 := by
        rw [← signBit_add]; apply signBit_eq_of_mod2; omega
      have hs2_eq : signBit (t + aq % 2 + 1) * signBit (t + ap % 2 + ay1) = e1 := by
        rw [← signBit_add]; apply signBit_eq_of_mod2; dsimp only [ay1]; omega
      rw [hJ1v, ← Int.mul_assoc, hs1_eq] at hJ1u
      rw [hJ2v, ← Int.mul_assoc, hs2_eq] at hJ2u
      dsimp only [H, m] at h1a h1b h2a h2b hJ1u hJ2u ⊢
      rcases signBit_cases (1 + ay0) with hs | hs <;> dsimp only [e1] at hJ1u hJ2u ⊢ <;> rw [hs] at hJ1u hJ2u ⊢ <;> omega
    have hsym2 : ∀ x, x < 2 ^ (2 * m) → pack2D m (fun u v => f1 u v + f2 u v) (x ^^^ s2) =
        1 * pack2D m (fun u v => f1 u v + f2 u v) x := by
      intro x hx
      have hxm : x % H < H := Nat.mod_lt x hHpos
      have hxd : x / H < H := by rw [hKeq] at hx; exact Nat.div_lt_of_lt_mul hx
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s2 = (x % H ^^^ ap) + H * (x / H ^^^ aq) := by
        conv => lhs; arg 1; rw [hx_eq]
        exact xor_add_mul_pow (r := m) hxm hap
      dsimp only [pack2D]; rw [hxor, add_mul_pow_mod (xor_lt_two_pow hxm hap),
        add_mul_pow_div (xor_lt_two_pow hxm hap)]
      have h1a := hf1_eq (x % H) (x / H) hxm hxd
      have h1b := hf1_eq (x % H ^^^ ap) (x / H ^^^ aq) (xor_lt_two_pow hxm hap) (xor_lt_two_pow hxd haq)
      have h2a := hf2_eq (x % H) (x / H) hxm hxd
      have h2b := hf2_eq (x % H ^^^ ap) (x / H ^^^ aq) (xor_lt_two_pow hxm hap) (xor_lt_two_pow hxd haq)
      have hJ1 := Jmode_symm_shift k ap aq 0 t 0 ay0 (x % H) (x / H) hap haq hxm hxd ht
      have hJ2 := Jmode_symm_shift k ap aq 0 t 1 ay1 (x % H) (x / H) hap haq hxm hxd ht
      simp only [Nat.zero_mul, show signBit 0 = 1 by decide, Int.one_mul] at hJ1 hJ2
      dsimp only [H, m] at h1a h1b h2a h2b hJ1 hJ2 ⊢; omega
    have hstar := Jpair_H4_star m s1 s2 (by omega) hs1 hs2 hs1_ne hs2_ne hs12 f1 f2 e1 1
      (signBit_cases _) (Or.inl rfl) hdisj hg_pm1 hsym1 hsym2
    rw [hKint] at hstar
    constructor
    · intro htd
      have hodd_g : ∀ bu0 bv0, bu0 < H → bv0 < H →
          chi (2 * m) (bu0 + H * bv0) s1 = e1 ∧ chi (2 * m) (bu0 + H * bv0) s2 = 1 →
          ((wht2D m f1 bu0 bv0 + wht2D m f2 bu0 bv0) / 8) % 2 ≠ 0 := by
        intro bu0 bv0 hbu0 hbv0 ⟨hc1, hc2⟩
        have hch1 : chi (2 * m) (bu0 + H * bv0) s1 = chi m bu0 (H - 1) * chi m bv0 (H - 1) :=
          chi_pack2D m (H - 1) (H - 1) bu0 bv0 (by omega) hbu0
        have hch2 : chi (2 * m) (bu0 + H * bv0) s2 = chi m bu0 ap * chi m bv0 aq :=
          chi_pack2D m ap aq bu0 bv0 hap hbu0
        rw [hch1] at hc1; rw [hch2] at hc2
        have hiff1 := isSurvG8_topbit_iff k ap aq 0 t bu0 bv0 0 ay0 (by omega) hap haq hbu0 hbv0 (by decide) hay0
        have hiff2 := isSurvG8_topbit_iff k ap aq 0 t bu0 bv0 1 ay1 (by omega) hap haq hbu0 hbv0 (by decide) (by omega)
        dsimp only at hiff1 hiff2
        have hcb : chi m bu0 (H - 1) = signBit (t + 1) ∨ chi m bu0 (H - 1) = signBit (t + 2) := by
          have hpm : chi m bu0 (H - 1) = 1 ∨ chi m bu0 (H - 1) = -1 := by unfold chi signBit; split <;> simp
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rcases hpm with h | h <;> simp [h, signBit]
        have hbu0R : bu0 < R := by omega
        have hbu1R : bu0 + H < R := by omega
        have hbv0R : bv0 + H * ay0 < R := by rcases (by omega : ay0 = 0 ∨ ay0 = 1) with rfl | rfl <;> omega
        have hbv1R : bv0 + H * ay1 < R := by dsimp only [ay1]; rcases (by omega : ay0 = 0 ∨ ay0 = 1) with rfl | rfl <;> omega
        rcases hcb with hcb | hcb
        · -- Surviving in f1 (ax = 0, ay = ay0)!
          have hS1 : isSurvG8 k ap aq 0 t bu0 (bv0 + H * ay0) := by
            have h := hiff1.mpr ⟨by rw [hq1, Nat.add_zero]; exact hcb, ?_, by rw [Nat.zero_mul]; exact hc2⟩
            · simpa using h
            · dsimp only [e1, m, H] at hc1 hcb ⊢; rw [hcb] at hc1
              have hprod : signBit (t + 1) * signBit (t + ap % 2 + ay0) = signBit (1 + ay0) := by
                rw [← signBit_add]; apply signBit_eq_of_mod2; omega
              rcases signBit_cases (t + 1) with hs | hs <;> rw [hs] at hc1 hprod <;> omega
          have hw20 : wht2D m f2 bu0 bv0 = 0 := by
            have hns : ¬ isSurvG8 k ap aq 0 t (bu0 + H) (bv0 + H * ay1) := by
              intro hS2; have h2 := (hiff2.mp (by simpa using hS2)).1
              rw [hq1] at h2; dsimp only [m, H] at hcb; rw [hcb] at h2
              rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [signBit] at h2
            have := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 t (bu0 + H) (bv0 + H * ay1) (by omega) hapR haqR ht hns
            rw [hW2 bu0 bv0 hbu0 hbv0] at this; omega
          have h0 := (hsig0 t bu0 (bv0 + H * ay0) ht hbu0R hbv0R).2
          rw [hW1 bu0 bv0 hbu0 hbv0] at h0
          simp only [hS1, and_true] at h0; simp only [htd, ↓reduceIte] at h0
          rw [hw20, Int.add_zero]
          have : (2 * wht2D m f1 bu0 bv0) / 16 = wht2D m f1 bu0 bv0 / 8 := by omega
          rwa [this] at h0
        · -- Surviving in f2 (ax = 1, ay = ay1)!
          have hS2 : isSurvG8 k ap aq 0 t (bu0 + H) (bv0 + H * ay1) := by
            have h := hiff2.mpr ⟨by rw [hq1, show t + 1 + 1 = t + 2 by omega]; exact hcb, ?_, by rw [Nat.zero_mul]; exact hc2⟩
            · simpa using h
            · dsimp only [e1, ay1, m, H] at hc1 hcb ⊢; rw [hcb] at hc1
              have hprod : signBit (t + 2) * signBit (t + ap % 2 + (1 - ay0)) = signBit (1 + ay0) := by
                rw [← signBit_add]; apply signBit_eq_of_mod2; omega
              rcases signBit_cases (t + 2) with hs | hs <;> rw [hs] at hc1 hprod <;> omega
          have hw10 : wht2D m f1 bu0 bv0 = 0 := by
            have hns : ¬ isSurvG8 k ap aq 0 t bu0 (bv0 + H * ay0) := by
              intro hS1; have h1 := (hiff1.mp (by simpa using hS1)).1
              rw [hq1] at h1; dsimp only [m, H] at hcb; rw [hcb] at h1
              rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [signBit] at h1
            have := Wmode_eq_zero_of_not_isSurvG8 k ap aq 0 t bu0 (bv0 + H * ay0) (by omega) hapR haqR ht hns
            rw [hW1 bu0 bv0 hbu0 hbv0] at this; omega
          have h0 := (hsig0 t (bu0 + H) (bv0 + H * ay1) ht hbu1R hbv1R).2
          rw [hW2 bu0 bv0 hbu0 hbv0] at h0
          simp only [hS2, and_true] at h0; simp only [htd, ↓reduceIte] at h0
          rw [hw10, Int.zero_add]
          have : (2 * wht2D m f2 bu0 bv0) / 16 = wht2D m f2 bu0 bv0 / 8 := by omega
          rwa [this] at h0
      have hres := hstar.1 hodd_g
      have hsum_eq : sum_sq = sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (if (wht2D m f1 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f1 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0) +
          (if (wht2D m f2 bu0 bv0 / 8) % 2 ≠ 0 then ((wht2D m f2 bu0 bv0 / 8) ^ 2 - 1) ^ 2 else 0))) := by
        dsimp only [sum_sq]; apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 hbv0
        rw [hW1 bu0 bv0 hbu0 hbv0, hW2 bu0 bv0 hbu0 hbv0]
        have hd1 : (2 * wht2D m f1 bu0 bv0) / 16 = wht2D m f1 bu0 bv0 / 8 := by omega
        have hd2 : (2 * wht2D m f2 bu0 bv0) / 16 = wht2D m f2 bu0 bv0 / 8 := by omega
        rw [hd1, hd2]
      rw [hsum_eq]; exact hres
    · intro hne_dom
      have hev_g : ∀ bu0 bv0, bu0 < H → bv0 < H →
          (16 : Int) ∣ wht2D m f1 bu0 bv0 ∧ (16 : Int) ∣ wht2D m f2 bu0 bv0 := by
        intro bu0 bv0 hbu0 hbv0
        have hbu0R : bu0 < R := by omega
        have hbu1R : bu0 + H < R := by omega
        have hbv0R : bv0 + H * ay0 < R := by rcases (by omega : ay0 = 0 ∨ ay0 = 1) with rfl | rfl <;> omega
        have hbv1R : bv0 + H * ay1 < R := by dsimp only [ay1]; rcases (by omega : ay0 = 0 ∨ ay0 = 1) with rfl | rfl <;> omega
        have h1 := (hsig0 t bu0 (bv0 + H * ay0) ht hbu0R hbv0R).2
        have h2 := (hsig0 t (bu0 + H) (bv0 + H * ay1) ht hbu1R hbv1R).2
        constructor
        · by_cases hS : isSurvG8 k ap aq 0 t bu0 (bv0 + H * ay0)
          · simp only [hne_dom, hS, false_and, ↓reduceIte] at h1
            rcases h1 with ⟨q, hq⟩; rw [hW1 bu0 bv0 hbu0 hbv0] at hq; exact ⟨q, by omega⟩
          · simp only [hS, and_false, ↓reduceIte] at h1
            rw [hW1 bu0 bv0 hbu0 hbv0] at h1; exact ⟨0, by omega⟩
        · by_cases hS : isSurvG8 k ap aq 0 t (bu0 + H) (bv0 + H * ay1)
          · simp only [hne_dom, hS, false_and, ↓reduceIte] at h2
            rcases h2 with ⟨q, hq⟩; rw [hW2 bu0 bv0 hbu0 hbv0] at hq; exact ⟨q, by omega⟩
          · simp only [hS, and_false, ↓reduceIte] at h2
            rw [hW2 bu0 bv0 hbu0 hbv0] at h2; exact ⟨0, by omega⟩
      have hres := hstar.2 hev_g
      have hsum_eq : sum_ev = sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (wht2D m f1 bu0 bv0 / 8) ^ 4 + (wht2D m f2 bu0 bv0 / 8) ^ 4)) := by
        dsimp only [sum_ev]; apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 hbv0
        rw [hW1 bu0 bv0 hbu0 hbv0, hW2 bu0 bv0 hbu0 hbv0]
        have hd1 : (2 * wht2D m f1 bu0 bv0) / 16 = wht2D m f1 bu0 bv0 / 8 := by omega
        have hd2 : (2 * wht2D m f2 bu0 bv0) / 16 = wht2D m f2 bu0 bv0 / 8 := by omega
        rw [hd1, hd2]
      rw [hsum_eq]; exact hres
  -- Helper: L2d bijection shows ANY even function G of (Wmode / 16) has equal sum on (0, t) and (1, 1 - t)!
  have hL2d_sum_eq : ∀ (G : Int → Int), (∀ w, G (-w) = G w) → ∀ t, t < 2 →
      sumInt R (fun bu => sumInt R (fun bv => G (Wmode k ap aq 1 (1 - t) bu bv / 16))) =
      sumInt R (fun bu => sumInt R (fun bv => G (Wmode k ap aq 0 t bu bv / 16))) := by
    intro G hGev t ht
    let du := if t = 0 then H else 1
    let dv := if t = 0 then 1 else H
    have hdu : du < R := by dsimp only [du]; split <;> omega
    have hdv : dv < R := by dsimp only [dv]; split <;> omega
    conv => lhs; rw [← sumInt_xor_reindex r du hdu]
    apply sumInt_congr; intro bu hbu
    conv => lhs; rw [← sumInt_xor_reindex r dv hdv]
    apply sumInt_congr; intro bv hbv
    have hb := Wmode_f4_L2d_bijection k ap aq t bu bv hk hap haq hp0 hq1 ht
    dsimp only at hb
    have hW16 := hdvd16 1 (1 - t) (bu ^^^ du) (bv ^^^ dv) (by decide) (by omega)
      (xor_lt_two_pow hbu hdu) (xor_lt_two_pow hbv hdv)
    rcases hW16 with ⟨q, hq⟩
    have hpm : chi r bu (H - 1) * chi r bv (H - 1) * signBit (1 + ap / 2 % 2 + aq / 2 % 2 + t) = 1 ∨
        chi r bu (H - 1) * chi r bv (H - 1) * signBit (1 + ap / 2 % 2 + aq / 2 % 2 + t) = -1 := by
      have h1 : chi r bu (H - 1) = 1 ∨ chi r bu (H - 1) = -1 := by unfold chi signBit; split <;> simp
      have h2 : chi r bv (H - 1) = 1 ∨ chi r bv (H - 1) = -1 := by unfold chi signBit; split <;> simp
      have h3 := signBit_cases (1 + ap / 2 % 2 + aq / 2 % 2 + t)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
    change G (Wmode k ap aq 1 (1 - t) (bu ^^^ du) (bv ^^^ dv) / 16) = G (Wmode k ap aq 0 t bu bv / 16)
    rw [hb, hq]
    rcases hpm with hpm | hpm <;> rw [hpm]
    · have h1 : (1 * (16 * q)) / 16 = q := by omega
      have h2 : (16 * q) / 16 = q := by omega
      rw [h1, h2]
    · have h1 : (-1 * (16 * q)) / 16 = -q := by omega
      have h2 : (16 * q) / 16 = q := by omega
      rw [h1, h2, hGev]
  -- Assemble 4 * K ∣ odd_sqdiff_sub!
  have hodd_4K : (4 * K) ∣ odd_sqdiff_sub k ap aq := by
    let F_odd : Int → Int := fun w => if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0
    have hF_ev : ∀ w, F_odd (-w) = F_odd w := fun w => by
      dsimp only [F_odd]
      have hp : ((-w) % 2 ≠ 0) ↔ (w % 2 ≠ 0) := by omega
      have hsq : (-w) ^ 2 = w ^ 2 := by grind
      simp only [hp, hsq]
    have hzero0 : sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 0 (1 - dom) bu bv / 16))) = 0 := by
      have hpt : ∀ bu bv, bu < R → bv < R → F_odd (Wmode k ap aq 0 (1 - dom) bu bv / 16) = 0 := by
        intro bu bv hbu hbv
        have h0 := (hsig0 (1 - dom) bu bv (by omega) hbu hbv).2
        have hne' : ¬ (1 - dom = dom) := by omega
        dsimp only [F_odd]
        by_cases hS : isSurvG8 k ap aq 0 (1 - dom) bu bv
        · simp only [hne', hS, false_and, ↓reduceIte] at h0
          rcases h0 with ⟨q, hq⟩; rw [hq]
          have : (32 * q / 16) % 2 = 0 := by omega
          simp [this]
        · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
    have hzero1 : sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 1 dom bu bv / 16))) = 0 := by
      have h := hL2d_sum_eq F_odd hF_ev (1 - dom) (by omega)
      rw [show 1 - (1 - dom) = dom by omega] at h; rw [h, hzero0]
    have heq2 : odd_sqdiff_sub k ap aq =
        2 * sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 0 dom bu bv / 16))) := by
      unfold odd_sqdiff_sub; simp only [sumInt, Int.zero_add]
      have hmir := hL2d_sum_eq F_odd hF_ev dom hdom_lt
      change sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 0 0 bu bv / 16))) +
             sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 0 1 bu bv / 16))) +
            (sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 1 0 bu bv / 16))) +
             sumInt R (fun bu => sumInt R (fun bv => F_odd (Wmode k ap aq 1 1 bu bv / 16)))) = _
      rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
      · simp only [show 1 - 0 = 1 by rfl] at hzero0 hzero1 hmir
        rw [hzero0, hzero1, hmir]; omega
      · simp only [show 1 - 1 = 0 by rfl] at hzero0 hzero1 hmir
        rw [hzero0, hzero1, hmir]; omega
    rw [heq2, hR2H, sumInt2D_topbit H]
    rcases (hpair_2K dom 0 hdom_lt (by decide)).1 rfl with ⟨q0, hq0⟩
    rcases (hpair_2K dom 1 hdom_lt (by decide)).1 rfl with ⟨q1, hq1⟩
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show 1 - 0 = 1 by rfl, show 1 - 1 = 0 by rfl] at hq0 hq1
    have hsplit : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        F_odd (Wmode k ap aq 0 dom bu0 bv0 / 16) +
        F_odd (Wmode k ap aq 0 dom (bu0 + H) bv0 / 16) +
        F_odd (Wmode k ap aq 0 dom bu0 (bv0 + H) / 16) +
        F_odd (Wmode k ap aq 0 dom (bu0 + H) (bv0 + H) / 16))) =
        2 * K * q0 + 2 * K * q1 := by
      rw [← hq0, ← hq1, ← sumInt_add]
      apply sumInt_congr; intro bu0 _; rw [← sumInt_add]; apply sumInt_congr; intro bv0 _
      dsimp only [F_odd]; omega
    rw [hsplit]; exact ⟨q0 + q1, by grind⟩
  -- Assemble 4 * K ∣ even_w4_sub!
  have heven_4K : (4 * K) ∣ even_w4_sub k ap aq := by
    let F_ev : Int → Int := fun w => if w % 2 = 0 then w ^ 4 else 0
    have hF_ev : ∀ w, F_ev (-w) = F_ev w := fun w => by
      dsimp only [F_ev]
      have hp : ((-w) % 2 = 0) ↔ (w % 2 = 0) := by omega
      have h4 : (-w) ^ 4 = w ^ 4 := by grind
      simp only [hp, h4]
    have hzero0 : sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 0 dom bu bv / 16))) = 0 := by
      have hpt : ∀ bu bv, bu < R → bv < R → F_ev (Wmode k ap aq 0 dom bu bv / 16) = 0 := by
        intro bu bv hbu hbv
        have h0 := (hsig0 dom bu bv hdom_lt hbu hbv).2
        dsimp only [F_ev]
        by_cases hS : isSurvG8 k ap aq 0 dom bu bv
        · simp only [hS, and_self, ↓reduceIte] at h0; simp [h0]
        · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
    have hzero1 : sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 1 (1 - dom) bu bv / 16))) = 0 := by
      rw [hL2d_sum_eq F_ev hF_ev dom hdom_lt, hzero0]
    have heq2 : even_w4_sub k ap aq =
        2 * sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 0 (1 - dom) bu bv / 16) ^ 4)) := by
      unfold even_w4_sub; simp only [sumInt, Int.zero_add]
      have hmir := hL2d_sum_eq F_ev hF_ev (1 - dom) (by omega)
      rw [show 1 - (1 - dom) = dom by omega] at hmir
      have hall_ev : sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 0 (1 - dom) bu bv / 16))) =
          sumInt R (fun bu => sumInt R (fun bv => (Wmode k ap aq 0 (1 - dom) bu bv / 16) ^ 4)) := by
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv hbv
        have h0 := (hsig0 (1 - dom) bu bv (by omega) hbu hbv).2
        have hne' : ¬ (1 - dom = dom) := by omega
        dsimp only [F_ev]
        by_cases hS : isSurvG8 k ap aq 0 (1 - dom) bu bv
        · simp only [hne', hS, false_and, ↓reduceIte] at h0
          rcases h0 with ⟨q, hq⟩; rw [hq]
          have : (32 * q / 16) % 2 = 0 := by omega
          simp [this]
        · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
      change sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 0 0 bu bv / 16))) +
             sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 0 1 bu bv / 16))) +
            (sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 1 0 bu bv / 16))) +
             sumInt R (fun bu => sumInt R (fun bv => F_ev (Wmode k ap aq 1 1 bu bv / 16)))) = _
      rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
      · simp only [show 1 - 0 = 1 by rfl] at hzero0 hzero1 hmir hall_ev ⊢
        rw [hzero0, hzero1, hmir, hall_ev]; omega
      · simp only [show 1 - 1 = 0 by rfl] at hzero0 hzero1 hmir hall_ev ⊢
        rw [hzero0, hzero1, hmir, hall_ev]; omega
    rw [heq2, hR2H, sumInt2D_topbit H]
    rcases (hpair_2K (1 - dom) 0 (by omega) (by decide)).2 (by omega) with ⟨q0, hq0⟩
    rcases (hpair_2K (1 - dom) 1 (by omega) (by decide)).2 (by omega) with ⟨q1, hq1⟩
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show 1 - 0 = 1 by rfl, show 1 - 1 = 0 by rfl] at hq0 hq1
    have hsplit : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (Wmode k ap aq 0 (1 - dom) bu0 bv0 / 16) ^ 4 +
        (Wmode k ap aq 0 (1 - dom) (bu0 + H) bv0 / 16) ^ 4 +
        (Wmode k ap aq 0 (1 - dom) bu0 (bv0 + H) / 16) ^ 4 +
        (Wmode k ap aq 0 (1 - dom) (bu0 + H) (bv0 + H) / 16) ^ 4)) =
        2 * K * q0 + 2 * K * q1 := by
      rw [← hq0, ← hq1, ← sumInt_add]
      apply sumInt_congr; intro bu0 _; rw [← sumInt_add]; apply sumInt_congr; intro bv0 _; omega
    rw [hsplit]; exact ⟨q0 + q1, by grind⟩
  exact ⟨hdvd16, hHasDom, hodd_4K, heven_4K⟩

/-- Exact Family-4 `s_{0, t, 0, ay}` formulas from `thm_J00_f4_abs` (`k ≥ 6`):
    - `4 * s_{0, 0, 0, ay} - 2 * K = signBit (ap1 + ay) * (K + I_val (k - 1) ap aq) + 2 * signBit aq1 * Wmode (k - 1) ap aq 1 1 0 1`
    - `4 * s_{0, 1, 0, ay} - 2 * K = 2 * signBit (1 + ap1 + ay) * Wmode (k - 1) ap aq 1 0 1 0 - signBit aq1 * (K - I_val (k - 1) ap aq)`! -/
theorem family4_s0_formula (k ap aq ay : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (hay : ay < 2) :
    let H := 2 ^ (k - 3); let K : Int := (2 : Int) ^ (2 * k - 6)
    let ap1 := ap / 2 % 2; let aq1 := aq / 2 % 2
    let s00 := sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 0 0 ay u0 v0 ≠ 0 then (1 : Int) else 0))
    let s01 := sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 1 0 ay u0 v0 ≠ 0 then (1 : Int) else 0))
    4 * s00 - 2 * K = signBit (ap1 + ay) * (K + I_val (k - 1) ap aq) +
      2 * signBit aq1 * Wmode (k - 1) ap aq 1 1 0 1 ∧
    4 * s01 - 2 * K = 2 * signBit (1 + ap1 + ay) * Wmode (k - 1) ap aq 1 0 1 0 -
      signBit aq1 * (K - I_val (k - 1) ap aq) := by
  dsimp only
  let m : Nat := k - 3; let H : Nat := 2 ^ m; let K : Int := (2 : Int) ^ (2 * k - 6)
  let ap1 : Nat := ap / 2 % 2; let aq1 : Nat := aq / 2 % 2
  have hap4 : ap % 4 = 2 * ap1 := by dsimp only [ap1]; omega
  have haq4 : aq % 4 = 1 + 2 * aq1 := by dsimp only [aq1]; omega
  have hKsum : K = sumInt H (fun _ => sumInt H (fun _ => (1 : Int))) := by
    rw [sumInt_congr (fun _ _ => sumInt_const H 1), sumInt_const, Int.mul_one]
    dsimp only [K, H, m]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hH2 : (H : Int) * (H : Int) = K := by
    dsimp only [K, H, m]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hcnt0 : 2 * sumInt H (fun u0 => sumInt H (fun v0 =>
      if (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 0 then (1 : Int) else 0)) =
      K + I_val (k - 1) ap aq := by
    have h := Fmode_supp_eq (k - 1) ap aq 0 0 (by decide)
    dsimp only at h
    have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
    rw [hkm] at h; rw [show (2 ^ m : Nat) = H from rfl, hH2] at h
    simp only [show signBit 0 = 1 by decide, Int.one_mul] at h
    rw [← h]; congr 1; apply sumInt_congr; intro u0 _; apply sumInt_congr; intro v0 _
    unfold Fmode
    have hk2 : k - 1 - 1 = k - 2 := by omega
    rw [hk2]; dsimp only
    split
    · exact (signBit_sq _).symm
    · decide
  have hcnt1 : 2 * sumInt H (fun u0 => sumInt H (fun v0 =>
      if (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1 then (1 : Int) else 0)) =
      K - I_val (k - 1) ap aq := by
    have h := Fmode_supp_eq (k - 1) ap aq 0 1 (by decide)
    dsimp only at h
    have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
    rw [hkm] at h; rw [show (2 ^ m : Nat) = H from rfl, hH2] at h
    simp only [show signBit 1 = -1 by decide] at h
    have heq : K + -1 * I_val (k - 1) ap aq = K - I_val (k - 1) ap aq := by omega
    rw [heq] at h; rw [← h]; congr 1; apply sumInt_congr; intro u0 _; apply sumInt_congr; intro v0 _
    unfold Fmode
    have hk2 : k - 1 - 1 = k - 2 := by omega
    rw [hk2]; dsimp only
    split
    · exact (signBit_sq _).symm
    · decide
  have hLHS : ∀ t, t < 2 →
      2 * sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 t 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) - K =
      sumInt H (fun u0 => sumInt H (fun v0 => ((Jmode k ap aq 0 t 0 ay u0 v0).natAbs : Int) - 1)) := by
    intro t ht
    rw [hKsum, ← sumInt_mul_left, sumInt_congr (fun u0 _ => (sumInt_mul_left H 2 _).symm), ← sumInt_sub]
    apply sumInt_congr; intro u0 hu0; rw [← sumInt_sub]; apply sumInt_congr; intro v0 hv0
    rw [Jmode_eq_J4sum k ap aq 0 t 0 ay u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
    have h := thm_J00_f4_abs ap1 aq1 (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) t ay (by omega) (by omega) ht hay
    dsimp only at h
    have hv : J4sum (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (u0 % 4) (v0 % 4) (2 * ap1) (1 + 2 * aq1) 0 t 0 ay = 0 ∨
        J4sum (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (u0 % 4) (v0 % 4) (2 * ap1) (1 + 2 * aq1) 0 t 0 ay = 2 ∨
        J4sum (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) (u0 % 4) (v0 % 4) (2 * ap1) (1 + 2 * aq1) 0 t 0 ay = -2 := by
      split at h <;> split at h <;> rcases signBit_cases _ with hs | hs <;> rw [hs] at h <;>
        exact int_val_02_of_natAbs (by omega)
    rcases hv with hv | hv | hv <;> rw [hv] <;> decide
  have hP0m : ∀ u0 v0, P_val k u0 v0 % 8 % 2 = multBit (k - 2) u0 v0 := fun u0 v0 => by rw [← P_val_mod2]; omega
  have hP0d : ∀ u0 v0, P_val k u0 v0 % 8 / 2 % 2 = multBit (k - 1) u0 v0 := fun u0 v0 => by
    rw [← P_val_div2_mod2 k u0 v0 (by omega)]; omega
  have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
  have hk2 : k - 1 - 1 = k - 2 := by omega
  constructor
  · have h2 : 2 * sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 0 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) - K =
        signBit (ap1 + ay) * sumInt H (fun u0 => sumInt H (fun v0 =>
          if (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 0 then (1 : Int) else 0)) +
        signBit aq1 * Wmode (k - 1) ap aq 1 1 0 1 := by
      rw [hLHS 0 (by decide)]
      unfold Wmode wht2D; rw [hkm, ← sumInt_mul_left, ← sumInt_mul_left,
        sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm),
        sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm), ← sumInt_add]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_add]; apply sumInt_congr; intro v0 hv0
      rw [Jmode_eq_J4sum k ap aq 0 0 0 ay u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
      have h := thm_J00_f4_abs ap1 aq1 (u0 % 4) (v0 % 4)
        (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) 0 ay (by omega) (by omega) (by decide) hay
      dsimp only at h; simp only [↓reduceIte] at h; rw [h, hP0m, hP0m, hP0d, hP0d]
      rw [chi_zero_left, chi_one_left m v0 (by omega)]
      unfold Fmode; rw [hk2]; dsimp only
      have hm_v : v0 % 4 % 2 = v0 % 2 := by omega
      rw [hm_v]
      rcases (by omega : (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 0 ∨
                         (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1) with hc | hc
      · rw [hc]; simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero]
      · rw [hc]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, Int.mul_one, Int.mul_zero, Int.zero_add, Nat.one_mul]
        rw [← Int.mul_assoc, ← signBit_add, ← signBit_add]; apply signBit_eq_of_mod2; omega
    have hmul := congrArg (2 * ·) h2
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 (signBit (ap1 + ay)), Int.mul_assoc, hcnt0] at hmul
    grind
  · have h2 : 2 * sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 1 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) - K =
        signBit (1 + ap1 + ay) * Wmode (k - 1) ap aq 1 0 1 0 -
        signBit aq1 * sumInt H (fun u0 => sumInt H (fun v0 =>
          if (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1 then (1 : Int) else 0)) := by
      rw [hLHS 1 (by decide)]
      unfold Wmode wht2D; rw [hkm, ← sumInt_mul_left, ← sumInt_mul_left,
        sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm),
        sumInt_congr (fun u0 _ => (sumInt_mul_left H _ _).symm), ← sumInt_sub]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_sub]; apply sumInt_congr; intro v0 hv0
      rw [Jmode_eq_J4sum k ap aq 0 1 0 ay u0 v0 (by omega) hap haq hu0 hv0, hap4, haq4]
      have h := thm_J00_f4_abs ap1 aq1 (u0 % 4) (v0 % 4)
        (P_val k u0 v0 % 8) (P_val k (u0 ^^^ ap) (v0 ^^^ aq) % 8) 1 ay (by omega) (by omega) (by decide) hay
      dsimp only at h; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h
      rw [h, hP0m, hP0m, hP0d, hP0d]
      rw [chi_one_left m u0 (by omega), chi_zero_left]
      unfold Fmode; rw [hk2]; dsimp only
      have hm_u : u0 % 4 % 2 = u0 % 2 := by omega
      rw [hm_u]
      rcases (by omega : (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 0 ∨
                         (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1) with hc | hc
      · rw [hc]; simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, Int.mul_one, Int.mul_zero, Int.sub_zero, Nat.one_mul]
        rw [← signBit_add, ← signBit_add]; apply signBit_eq_of_mod2; omega
      · rw [hc]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.zero_sub]
        have : signBit (1 + aq1) = - signBit aq1 := by
          rcases (by omega : aq1 = 0 ∨ aq1 = 1) with ha | ha <;> rw [ha] <;> decide
        exact this
    have hmul := congrArg (2 * ·) h2
    have h2b : 2 * (signBit aq1 * sumInt H (fun u0 => sumInt H (fun v0 =>
        if (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ ap) (v0 ^^^ aq)) % 2 = 1 then (1 : Int) else 0))) =
        signBit aq1 * (K - I_val (k - 1) ap aq) := by
      rw [← hcnt1]; grind
    rw [Int.mul_sub, Int.mul_sub, h2b] at hmul; grind

/-- **FAMILY 4 INDUCTIVE STEP (`k ≥ 7`)**:
    Given `IndHyp (k - 1)` and `(64 : Int) ∣ I_val (k - 1) ap aq`, proves ALL 4 conclusions for Family 4! -/
theorem family4_step_from_prev (k ap aq : Nat) (hk : k ≥ 7)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (hne : ¬ (ap = 0 ∧ aq = 2 ^ (k - 3) - 1))
    (ih : IndHyp (k - 1)) (hI_prev : (64 : Int) ∣ I_val (k - 1) ap aq) :
    let R := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
    (∃ dom, HasDom k ap aq dom) ∧
    (4 * K) ∣ odd_sqdiff_sub k ap aq ∧
    (4 * K) ∣ even_w4_sub k ap aq := by
  dsimp only
  let m : Nat := k - 3; let H : Nat := 2 ^ m; let K : Int := (2 : Int) ^ (2 * k - 6)
  have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
  have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have h64K : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  have hnc_prev : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 1 - 2) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 1 - 2) - 1)) := by
    rw [hkm]
    have hH1_odd : (H - 1) % 2 = 1 := by
      have h2H : 2 ∣ H := ⟨2 ^ (k - 4), by
        show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
        rw [h, Nat.pow_succ, Nat.mul_comm]⟩
      omega
    rintro ⟨hp | hp, hq | hq⟩
    · omega
    · exact hne ⟨hp, hq⟩
    · omega
    · omega
  have hap_p : ap < 2 ^ (k - 1 - 2) := by rw [hkm]; exact hap
  have haq_p : aq < 2 ^ (k - 1 - 2) := by rw [hkm]; exact haq
  have h1_p : 1 < 2 ^ (k - 1 - 2) := by rw [hkm]; omega
  rcases ih.2.1 ap aq hap_p haq_p hnc_prev with ⟨dom, hdom_lt, hdom_prev⟩
  -- Verify BOTH (1, 1, 0, 1) and (1, 0, 1, 0) lie in isSurvG8 (k - 1) ap aq!
  have hS11 : isSurvG8 (k - 1) ap aq 1 1 0 1 := by
    unfold isSurvG8; dsimp only; rw [hkm]
    have hH1_odd : (2 ^ m - 1) % 2 = 1 := by
      have h2H : 2 ∣ 2 ^ m := ⟨2 ^ (k - 4), by
        show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
        rw [h, Nat.pow_succ, Nat.mul_comm]⟩
      have : 2 ^ m ≥ 8 := hHge8; omega
    simp only [chi_zero_left, chi_one_left m (2 ^ m - 1) (by omega), chi_one_left m aq (by omega),
        hH1_odd, hp0, hq1]; decide
  have hS10 : isSurvG8 (k - 1) ap aq 1 0 1 0 := by
    unfold isSurvG8; dsimp only; rw [hkm]
    have hH1_odd : (2 ^ m - 1) % 2 = 1 := by
      have h2H : 2 ∣ 2 ^ m := ⟨2 ^ (k - 4), by
        show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
        rw [h, Nat.pow_succ, Nat.mul_comm]⟩
      have : 2 ^ m ≥ 8 := hHge8; omega
    simp only [chi_zero_left, chi_one_left m (2 ^ m - 1) (by omega), chi_one_left m ap (by omega),
        hH1_odd, hp0, hq1]; decide
  have hW11_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 1 1 0 1 :=
    ih.1 ap aq 1 1 0 1 hap_p haq_p (by decide) (by decide) (by omega) h1_p
  have hW10_dvd : (16 : Int) ∣ Wmode (k - 1) ap aq 1 0 1 0 :=
    ih.1 ap aq 1 0 1 0 hap_p haq_p (by decide) (by decide) h1_p (by omega)
  have hW11_par : (Wmode (k - 1) ap aq 1 1 0 1 / 16) % 2 = if dom = 0 then 1 else 0 := by
    have h0 := hdom_prev 1 1 0 1 (by decide) (by decide) (by omega) h1_p
    rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
    · simp only [hS11, and_self, ↓reduceIte] at h0 ⊢; omega
    · simp only [show ¬ ((1 + 1) % 2 = 1) by decide, hS11, false_and, ↓reduceIte] at h0 ⊢
      rcases h0 with ⟨q, hq⟩; rw [hq]; omega
  have hW10_par : (Wmode (k - 1) ap aq 1 0 1 0 / 16) % 2 = if dom = 1 then 1 else 0 := by
    have h0 := hdom_prev 1 0 1 0 (by decide) (by decide) h1_p (by omega)
    rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
    · simp only [show ¬ ((1 + 0) % 2 = 0) by decide, hS10, false_and, ↓reduceIte] at h0 ⊢
      rcases h0 with ⟨q, hq⟩; rw [hq]; omega
    · simp only [hS10, and_self, ↓reduceIte] at h0 ⊢; omega
  have hdom_s : ∀ t ay, t < 2 → ay < 2 →
      (sumInt H (fun u0 => sumInt H (fun v0 => if Jmode k ap aq 0 t 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) / 8) % 2 =
      if t = dom then 1 else 0 := by
    intro t ay ht hay
    have hform := family4_s0_formula k ap aq ay (by omega) hap haq hp0 hq1 hay
    rcases h64K with ⟨qK, hqK⟩; rcases hI_prev with ⟨qI, hqI⟩
    rcases hW11_dvd with ⟨q11, hq11⟩; rcases hW10_dvd with ⟨q10, hq10⟩
    rw [hq11] at hW11_par; rw [hq10] at hW10_par
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have h0 := hform.1; dsimp only [K, H, m] at hqK h0 ⊢; rw [hqK, hqI, hq11] at h0
      rcases signBit_cases (ap / 2 % 2 + ay) with hs1 | hs1 <;>
      rcases signBit_cases (aq / 2 % 2) with hs2 | hs2 <;> rw [hs1, hs2] at h0 <;>
      rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl <;>
        simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide] at hW11_par ⊢ <;> omega
    · have h1 := hform.2; dsimp only [K, H, m] at hqK h1 ⊢; rw [hqK, hqI, hq10] at h1
      rcases signBit_cases (1 + ap / 2 % 2 + ay) with hs1 | hs1 <;>
      rcases signBit_cases (aq / 2 % 2) with hs2 | hs2 <;> rw [hs1, hs2] at h1 <;>
      rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl <;>
        simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide] at hW10_par ⊢ <;> omega
  have ⟨hdvd, hHas, hodd, hev⟩ := family4_step_core k ap aq dom (by omega) hap haq hp0 hq1 hne hdom_lt hdom_s
  exact ⟨hdvd, ⟨dom, hHas⟩, hodd, hev⟩

end MultiplicationMagic
