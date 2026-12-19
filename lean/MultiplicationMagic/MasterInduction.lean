import MultiplicationMagic.GlobalInduction

/-!
  MultiplicationMagic/MasterInduction.lean

  MASTER STRONG INDUCTION `IndHyp k` (ALL `k ≥ 6`),
  UNCONDITIONAL `4K` MOMENT DIVISIBILITIES (ALL `k ≥ 7`),
  UNCONDITIONAL SPLIT-PARSEVAL IDENTITY `T4_split_parseval_sub` (ALL `k ≥ 6`),
  UNCONDITIONAL OFF-DIAGONAL `q(ap, aq) ≡ 3 (mod 4)` (THEOREM F OFF-DIAGONAL),
  AND UNCONDITIONAL DIAGONAL SPLIT-PARSEVAL WIRING (THEOREM D) —
  100% PURE LEAN 4 (ZERO MATHLIB, ZERO `sorry`, ZERO `native_decide`)!
-/

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: TINY PURE-KERNEL `k = 5` BASE CHECKS (`8×8` GRIDS, `rfl`)
-- ============================================================================

private def allN_m : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allN_m n f && f n

private theorem allN_m_s {n : Nat} {f : Nat → Bool} (h : allN_m n f = true) {x : Nat} (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold allN_m at h
    have h1 : allN_m m f = true := by cases h1 : allN_m m f <;> simp_all
    have h2 : f m = true := by cases h2 : f m <;> simp_all
    by_cases hxm : x = m
    · rwa [hxm]
    · exact ih h1 (by omega)

/-- Pure-kernel check on the `18` upper-triangular Family-3 pairs `(ap ≤ aq < 8, ap % 2 = aq % 2)`
    at `k = 5` (`8×8` sums!): verifies `16 ∣ W1`, `16 ∣ W2`, `16 ∣ W0`, and `(W1/16 + W2/16) % 2 ≠ 0`! -/
private def check_k5_f3_all : Bool :=
  allN_m 8 fun ap => allN_m 8 fun aq =>
    if ap ≤ aq && ap % 2 == aq % 2 && !((ap == 0 || ap == 7) && (aq == 0 || aq == 7)) then
      let d0 := ap % 2
      let w0 := Wmode 5 ap aq 0 d0 0 0
      let w1 := Wmode 5 ap aq 0 0 d0 d0
      let w2 := Wmode 5 ap aq 0 1 (1 - d0) (1 - d0)
      decide (w0 % 16 = 0 ∧ w1 % 16 = 0 ∧ w2 % 16 = 0 ∧ ((w1 / 16) + (w2 / 16)) % 2 ≠ 0)
    else true

private theorem check_k5_f3_all_true : check_k5_f3_all = true := rfl

theorem Wmode_k5_f3_base (ap aq : Nat) (hap : ap < 8) (haq : aq < 8)
    (hnc : ¬ ((ap = 0 ∨ ap = 7) ∧ (aq = 0 ∨ aq = 7))) (hpar : ap % 2 = aq % 2) :
    let d0 := ap % 2
    (16 : Int) ∣ Wmode 5 ap aq 0 d0 0 0 ∧
    (16 : Int) ∣ Wmode 5 ap aq 0 0 d0 d0 ∧
    (16 : Int) ∣ Wmode 5 ap aq 0 1 (1 - d0) (1 - d0) ∧
    ((Wmode 5 ap aq 0 0 d0 d0 / 16) + (Wmode 5 ap aq 0 1 (1 - d0) (1 - d0) / 16)) % 2 ≠ 0 := by
  have hle : ∀ a b, a < 8 → b < 8 → a ≤ b →
      ¬ ((a = 0 ∨ a = 7) ∧ (b = 0 ∨ b = 7)) → a % 2 = b % 2 →
      let d0 := a % 2
      (16 : Int) ∣ Wmode 5 a b 0 d0 0 0 ∧
      (16 : Int) ∣ Wmode 5 a b 0 0 d0 d0 ∧
      (16 : Int) ∣ Wmode 5 a b 0 1 (1 - d0) (1 - d0) ∧
      ((Wmode 5 a b 0 0 d0 d0 / 16) + (Wmode 5 a b 0 1 (1 - d0) (1 - d0) / 16)) % 2 ≠ 0 := by
    intro a b ha hb hab hnc' hpar'
    have h := check_k5_f3_all_true; unfold check_k5_f3_all at h
    have h := allN_m_s h ha; have h := allN_m_s h hb
    have hcond : (a ≤ b && a % 2 == b % 2 && !((a == 0 || a == 7) && (b == 0 || b == 7))) = true := by
      have h1 : decide (a ≤ b) = true := decide_eq_true hab
      have h2 : (a % 2 == b % 2) = true := beq_iff_eq.mpr hpar'
      have h3 : (!((a == 0 || a == 7) && (b == 0 || b == 7))) = true := by
        cases hc : ((a == 0 || a == 7) && (b == 0 || b == 7))
        · rfl
        · exfalso; apply hnc'
          have hA : (a == 0 || a == 7) = true := by cases hA : (a == 0 || a == 7) <;> simp_all
          have hB : (b == 0 || b == 7) = true := by cases hB : (b == 0 || b == 7) <;> simp_all
          constructor
          · cases h0 : (a == 0)
            · have h7 : (a == 7) = true := by simp_all
              exact Or.inr (beq_iff_eq.mp h7)
            · exact Or.inl (beq_iff_eq.mp h0)
          · cases h0 : (b == 0)
            · have h7 : (b == 7) = true := by simp_all
              exact Or.inr (beq_iff_eq.mp h7)
            · exact Or.inl (beq_iff_eq.mp h0)
      simp [h1, h2, h3]
    simp only [hcond, ↓reduceIte] at h
    rcases of_decide_eq_true h with ⟨h0, h1, h2, hodd⟩
    exact ⟨Int.dvd_of_emod_eq_zero h0, Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2, hodd⟩
  by_cases hab : ap ≤ aq
  · exact hle ap aq hap haq hab hnc hpar
  · have h := hle aq ap haq hap (by omega) (fun ⟨h1, h2⟩ => hnc ⟨h2, h1⟩) hpar.symm
    dsimp only at h ⊢
    rw [← hpar] at h
    simpa only [Wmode_swap 5 ap aq] using h

/-- Pure-kernel check on the `15` Family-4 pairs `(ap < 8, aq < 8, ap % 2 = 0, aq % 2 = 1, (ap,aq) ≠ (0,7))`
    at `k = 5` (`8×8` sums!): verifies `32 ∣ I_val 5`, `16 ∣ W11`, `16 ∣ W10`, `(W11/16 + W10/16) % 2 ≠ 0`! -/
private def check_k5_f4_all : Bool :=
  allN_m 8 fun ap => allN_m 8 fun aq =>
    if ap % 2 == 0 && aq % 2 == 1 && !(ap == 0 && aq == 7) then
      let iv := I_val 5 ap aq
      let w11 := Wmode 5 ap aq 1 1 0 1
      let w10 := Wmode 5 ap aq 1 0 1 0
      decide (iv % 32 = 0 ∧ w11 % 16 = 0 ∧ w10 % 16 = 0 ∧ ((w11 / 16) + (w10 / 16)) % 2 ≠ 0)
    else true

private theorem check_k5_f4_all_true : check_k5_f4_all = true := rfl

theorem Wmode_k5_f4_base (ap aq : Nat) (hap : ap < 8) (haq : aq < 8)
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (hne : ¬ (ap = 0 ∧ aq = 7)) :
    (32 : Int) ∣ I_val 5 ap aq ∧
    (16 : Int) ∣ Wmode 5 ap aq 1 1 0 1 ∧
    (16 : Int) ∣ Wmode 5 ap aq 1 0 1 0 ∧
    ((Wmode 5 ap aq 1 1 0 1 / 16) + (Wmode 5 ap aq 1 0 1 0 / 16)) % 2 ≠ 0 := by
  have h := check_k5_f4_all_true; unfold check_k5_f4_all at h
  have h := allN_m_s h hap; have h := allN_m_s h haq
  have hcond : (ap % 2 == 0 && aq % 2 == 1 && !(ap == 0 && aq == 7)) = true := by
    have h1 : (ap % 2 == 0) = true := beq_iff_eq.mpr hp0
    have h2 : (aq % 2 == 1) = true := beq_iff_eq.mpr hq1
    have h3 : (!(ap == 0 && aq == 7)) = true := by
      cases hc : (ap == 0 && aq == 7)
      · rfl
      · exfalso; apply hne
        have ha : (ap == 0) = true := by cases ha : (ap == 0) <;> simp_all
        have hb : (aq == 7) = true := by cases hb : (aq == 7) <;> simp_all
        exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    simp [h1, h2, h3]
  simp only [hcond, ↓reduceIte] at h
  rcases of_decide_eq_true h with ⟨hI, h11, h10, hodd⟩
  exact ⟨Int.dvd_of_emod_eq_zero hI, Int.dvd_of_emod_eq_zero h11, Int.dvd_of_emod_eq_zero h10, hodd⟩

/-- Pure-kernel check on the `20` upper-triangular pairs `(ap ≤ aq < 8, ap % 2 = aq % 2)` at `k = 5`:
    proves `16 ∣ Wmode 5 ap aq 0 (ap % 2) 0 0` (used to establish `64 ∣ I_val 6` for `k = 7` Family 4)! -/
private def check_k5_quad_all : Bool :=
  allN_m 8 fun ap => allN_m 8 fun aq =>
    if ap ≤ aq && ap % 2 == aq % 2 then
      decide (Wmode 5 ap aq 0 (ap % 2) 0 0 % 16 = 0)
    else true

private theorem check_k5_quad_all_true : check_k5_quad_all = true := rfl

theorem Wmode_k5_quad_base (ap aq : Nat) (hap : ap < 8) (haq : aq < 8) (hpar : ap % 2 = aq % 2) :
    (16 : Int) ∣ Wmode 5 ap aq 0 (ap % 2) 0 0 := by
  have hle : ∀ a b, a < 8 → b < 8 → a ≤ b → a % 2 = b % 2 → (16 : Int) ∣ Wmode 5 a b 0 (a % 2) 0 0 := by
    intro a b ha hb hab hp
    have h := check_k5_quad_all_true; unfold check_k5_quad_all at h
    have h := allN_m_s h ha; have h := allN_m_s h hb
    have hcond : (a ≤ b && a % 2 == b % 2) = true := by
      simp [decide_eq_true hab, beq_iff_eq.mpr hp]
    simp only [hcond, ↓reduceIte] at h
    exact Int.dvd_of_emod_eq_zero (of_decide_eq_true h)
  by_cases hab : ap ≤ aq
  · exact hle ap aq hap haq hab hpar
  · have h := hle aq ap haq hap (by omega) hpar.symm
    rw [← hpar, Wmode_swap] at h; exact h

/-- Complete `k = 6` Family-4 step derived directly from `Wmode_k5_f4_base` + `family4_s0_formula` + `family4_step_core`! -/
theorem family4_step_k6 (ap aq : Nat) (hap : ap < 8) (haq : aq < 8)
    (hp0 : ap % 2 = 0) (hq1 : aq % 2 = 1) (hne : ¬ (ap = 0 ∧ aq = 7)) :
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < 16 → bv < 16 → (16 : Int) ∣ Wmode 6 ap aq sig t bu bv) ∧
    (∃ dom, HasDom 6 ap aq dom) ∧
    (4 * (2 : Int) ^ 6) ∣ odd_sqdiff_sub 6 ap aq ∧
    (4 * (2 : Int) ^ 6) ∣ even_w4_sub 6 ap aq := by
  have ⟨hI, hW11, hW10, hodd⟩ := Wmode_k5_f4_base ap aq hap haq hp0 hq1 hne
  rcases hI with ⟨qI, hqI⟩; rcases hW11 with ⟨q11, hq11⟩; rcases hW10 with ⟨q10, hq10⟩
  rw [hq11, hq10] at hodd
  have hd11 : (16 * q11) / 16 = q11 := by omega
  have hd10 : (16 * q10) / 16 = q10 := by omega
  rw [hd11, hd10] at hodd
  let dom : Nat := if (qI + q11) % 2 = 1 then 0 else 1
  have hdom_lt : dom < 2 := by dsimp only [dom]; split <;> decide
  have hdom_s : ∀ t ay, t < 2 → ay < 2 →
      (sumInt 8 (fun u0 => sumInt 8 (fun v0 => if Jmode 6 ap aq 0 t 0 ay u0 v0 ≠ 0 then (1 : Int) else 0)) / 8) % 2 =
      if t = dom then 1 else 0 := by
    intro t ay ht hay
    have hform := family4_s0_formula 6 ap aq ay (by decide) hap haq hp0 hq1 hay
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have h0 := hform.1
      simp only [show 2 ^ (6 - 3) = 8 by decide, show (2 : Int) ^ (2 * 6 - 6) = 64 by decide, show 6 - 1 = 5 by decide] at h0
      rw [hqI, hq11] at h0
      rcases signBit_cases (ap / 2 % 2 + ay) with hs1 | hs1 <;>
      rcases signBit_cases (aq / 2 % 2) with hs2 | hs2 <;> rw [hs1, hs2] at h0 <;>
      dsimp only [dom] <;> split <;> simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide] <;> omega
    · have h1 := hform.2
      simp only [show 2 ^ (6 - 3) = 8 by decide, show (2 : Int) ^ (2 * 6 - 6) = 64 by decide, show 6 - 1 = 5 by decide] at h1
      rw [hqI, hq10] at h1
      rcases signBit_cases (1 + ap / 2 % 2 + ay) with hs1 | hs1 <;>
      rcases signBit_cases (aq / 2 % 2) with hs2 | hs2 <;> rw [hs1, hs2] at h1 <;>
      dsimp only [dom] <;> split <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have ⟨hdvd, hHas, hodd4, hev4⟩ := family4_step_core 6 ap aq dom (by decide) hap haq hp0 hq1 hne hdom_lt hdom_s
  exact ⟨hdvd, ⟨dom, hHas⟩, hodd4, hev4⟩

-- ============================================================================
-- SECTION 2: UNIVERSAL STRONG INDUCTION `indHyp_all : ∀ k ≥ 6, IndHyp k`
--            AND `all_moments_div_4K : ∀ k ≥ 7, 4K ∣ odd_sqdiff ∧ 4K ∣ even_w4`
-- ============================================================================

/-- Helper: folding `I_val (k - 1) ap aq` into `[0, 2^(k-4))^2` proves `(64 : Int) ∣ I_val (k - 1) ap aq`
    for ALL `k ≥ 7` and ALL `ap, aq < 2^(k-3)` (from `Wmode_k5_quad_base` at `k = 7` or `IndHyp (k - 2)` at `k ≥ 8`)! -/
theorem I_val_prev_div64 (k ap aq : Nat) (hk : k ≥ 7)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (h16_prev2 : ∀ a b, a < 2 ^ (k - 4) → b < 2 ^ (k - 4) → a % 2 = b % 2 →
      (16 : Int) ∣ Wmode (k - 2) a b 0 (a % 2) 0 0) :
    (64 : Int) ∣ I_val (k - 1) ap aq := by
  let H : Nat := 2 ^ (k - 3); let Q : Nat := 2 ^ (k - 4)
  have hH2Q : H = 2 * Q := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hkm1 : k - 1 - 2 = k - 3 := by omega
  have hkm2 : k - 1 - 3 = k - 4 := by omega
  have hkm3 : k - 1 - 1 = k - 2 := by omega
  have hfold : ∀ x, x < H → (x < Q ∧ x = x) ∨ (x ^^^ (H - 1) < Q ∧ x = (x ^^^ (H - 1)) ^^^ (H - 1)) := by
    intro x hx
    by_cases h : x < Q
    · exact Or.inl ⟨h, rfl⟩
    · right; refine ⟨?_, (xor_cancel_right x (H - 1)).symm⟩
      rw [xor_pow_sub_one_eq_sub hx]; omega
  have hbase : ∀ a b, a < Q → b < Q → (64 : Int) ∣ I_val (k - 1) a b := by
    intro a b ha hb
    have hEq := I_val_eq_Wmode_prev (k - 1) a b (by omega) (by rw [hkm2]; exact ha) (by rw [hkm2]; exact hb)
    rw [hEq, hkm3]
    split
    · next hpar => rcases h16_prev2 a b ha hb hpar with ⟨q, hq⟩; exact ⟨q, by rw [hq]; omega⟩
    · exact ⟨0, by omega⟩
  rcases hfold ap hap with ⟨hp, _⟩ | ⟨hp, hpeq⟩ <;> rcases hfold aq haq with ⟨hq, _⟩ | ⟨hq, hqeq⟩
  · exact hbase ap aq hp hq
  · have hcomp := I_val_comp_aq (k - 1) ap (aq ^^^ (H - 1)) (by omega) (by rw [hkm1]; exact xor_lt_two_pow haq (by have := Nat.two_pow_pos (k - 3); omega))
    rw [hkm1, ← hqeq] at hcomp; rw [hcomp]; exact hbase ap _ hp hq
  · have hcomp := I_val_comp_ap (k - 1) (ap ^^^ (H - 1)) aq (by omega) (by rw [hkm1]; exact xor_lt_two_pow hap (by have := Nat.two_pow_pos (k - 3); omega))
    rw [hkm1, ← hpeq] at hcomp; rw [hcomp]; exact hbase _ aq hp hq
  · have hcomp1 := I_val_comp_ap (k - 1) (ap ^^^ (H - 1)) aq (by omega) (by rw [hkm1]; exact xor_lt_two_pow hap (by have := Nat.two_pow_pos (k - 3); omega))
    have hcomp2 := I_val_comp_aq (k - 1) (ap ^^^ (H - 1)) (aq ^^^ (H - 1)) (by omega) (by rw [hkm1]; exact xor_lt_two_pow haq (by have := Nat.two_pow_pos (k - 3); omega))
    rw [hkm1, ← hpeq] at hcomp1; rw [hkm1, ← hqeq] at hcomp2
    rw [hcomp1, hcomp2]; exact hbase _ _ hp hq

/-- Helper: extracts the `Family 3` `k - 1` witness directly from `IndHyp (k - 1)` when `k ≥ 7`! -/
theorem f3_prev_from_indHyp (k ap aq : Nat) (hk : k ≥ 7)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3))
    (hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 3) - 1)))
    (hpar : ap % 2 = aq % 2) (ih : IndHyp (k - 1)) :
    let d0 := ap % 2
    (64 : Int) ∣ I_val k ap aq ∧
    (16 : Int) ∣ Wmode (k - 1) ap aq 0 0 d0 d0 ∧
    (16 : Int) ∣ Wmode (k - 1) ap aq 0 1 (1 - d0) (1 - d0) ∧
    ((Wmode (k - 1) ap aq 0 0 d0 d0 / 16) + (Wmode (k - 1) ap aq 0 1 (1 - d0) (1 - d0) / 16)) % 2 ≠ 0 := by
  dsimp only
  let m : Nat := k - 3; let H : Nat := 2 ^ m; let d0 : Nat := ap % 2
  have hkm : k - 1 - 2 = m := by dsimp only [m]; omega
  have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hap_p : ap < 2 ^ (k - 1 - 2) := by rw [hkm]; exact hap
  have haq_p : aq < 2 ^ (k - 1 - 2) := by rw [hkm]; exact haq
  have hd0_p : d0 < 2 ^ (k - 1 - 2) := by rw [hkm]; dsimp only [d0]; omega
  have h1d0_p : 1 - d0 < 2 ^ (k - 1 - 2) := by rw [hkm]; dsimp only [d0]; omega
  have hI64 : (64 : Int) ∣ I_val k ap aq := by
    rw [I_val_eq_Wmode_prev k ap aq (by omega) hap haq]
    simp only [hpar, ↓reduceIte]
    rcases ih.1 ap aq 0 d0 0 0 hap_p haq_p (by decide) (by omega) (by rw [hkm]; omega) (by rw [hkm]; omega) with ⟨q, hq⟩
    exact ⟨q, by rw [← hpar, hq]; omega⟩
  have hW1_dvd := ih.1 ap aq 0 0 d0 d0 hap_p haq_p (by decide) (by decide) hd0_p hd0_p
  have hW2_dvd := ih.1 ap aq 0 1 (1 - d0) (1 - d0) hap_p haq_p (by decide) (by decide) h1d0_p h1d0_p
  have hnc_p : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 1 - 2) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 1 - 2) - 1)) := by
    rw [hkm]; exact hnc
  rcases ih.2.1 ap aq hap_p haq_p hnc_p with ⟨dom, hdom_lt, hdom_p⟩
  have hH1_odd : (2 ^ m - 1) % 2 = 1 := by
    have h2H : 2 ∣ 2 ^ m := ⟨2 ^ (k - 4), by
      show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
      rw [h, Nat.pow_succ, Nat.mul_comm]⟩
    have : 2 ^ m ≥ 8 := hHge8; omega
  have hchi_b : ∀ (c x : Nat), c < 2 → chi m c x = signBit (c * (x % 2)) := by
    intro c x hc; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [chi_zero_left]; simp [signBit]
    · rw [chi_one_left m x (by omega)]; simp [signBit]
  have hS0 : isSurvG8 (k - 1) ap aq 0 0 d0 d0 := by
    unfold isSurvG8; dsimp only; rw [hkm, hchi_b d0 (2 ^ m - 1) (by omega), hchi_b d0 ap (by omega),
      hchi_b d0 aq (by omega), hH1_odd, ← hpar]
    dsimp only [d0]; rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
  have hS1 : isSurvG8 (k - 1) ap aq 0 1 (1 - d0) (1 - d0) := by
    unfold isSurvG8; dsimp only; rw [hkm, hchi_b (1 - d0) (2 ^ m - 1) (by omega), hchi_b (1 - d0) ap (by omega),
      hchi_b (1 - d0) aq (by omega), hH1_odd, ← hpar]
    dsimp only [d0]; rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
  have h1 := hdom_p 0 0 d0 d0 (by decide) (by decide) hd0_p hd0_p
  have h2 := hdom_p 0 1 (1 - d0) (1 - d0) (by decide) (by decide) h1d0_p h1d0_p
  rcases hW1_dvd with ⟨w1, hw1⟩
  rcases hW2_dvd with ⟨w2, hw2⟩
  refine ⟨hI64, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ?_⟩
  rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
  · simp only [hS0, and_true, ↓reduceIte] at h1
    simp only [hS1, and_true, show ¬ ((0 + 1) % 2 = 0) by decide, ↓reduceIte] at h2
    rcases h2 with ⟨q2, hq2⟩; dsimp only [d0] at hw1 hq2 h1; rw [hw1] at h1 ⊢; rw [hq2]; omega
  · simp only [hS0, and_true, show ¬ ((0 + 0) % 2 = 1) by decide, ↓reduceIte] at h1
    simp only [hS1, and_true, ↓reduceIte] at h2
    rcases h1 with ⟨q1, hq1⟩; dsimp only [d0] at hq1 hw2 h2; rw [hw2] at h2 ⊢; rw [hq1]; omega

/-- **UNIVERSAL STRONG INDUCTION (`indHyp_and_moments_all`, ALL `k ≥ 6`)**:
    Simultaneously proves for EVERY `k ≥ 6`:
    1. `IndHyp k` on the ENTIRE `[0, 2^(k-2))^2` grid!
    2. For EVERY `(ap, aq) ∈ [0, 2^(k-3))^2`, `(4 * K) ∣ odd_sqdiff_sub k ap aq`!
    3. If `k ≥ 7`, for EVERY `(ap, aq) ∈ [0, 2^(k-3))^2`, `(4 * K) ∣ even_w4_sub k ap aq`! -/
theorem indHyp_and_moments_all : ∀ k, k ≥ 6 →
    IndHyp k ∧
    (∀ ap aq, ap < 2 ^ (k - 3) → aq < 2 ^ (k - 3) →
      (4 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_sub k ap aq) ∧
    (k ≥ 7 → ∀ ap aq, ap < 2 ^ (k - 3) → aq < 2 ^ (k - 3) →
      (4 * (2 : Int) ^ (2 * k - 6)) ∣ even_w4_sub k ap aq) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let H : Nat := 2 ^ (k - 3); let R : Nat := 2 ^ (k - 2); let K : Int := (2 : Int) ^ (2 * k - 6)
    have hHge8 : H ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega); exact this
    have hH1_odd : (H - 1) % 2 = 1 := by
      have h2H : 2 ∣ H := ⟨2 ^ (k - 4), by
        show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
        rw [h, Nat.pow_succ, Nat.mul_comm]⟩
      omega
    -- Collect quadrant results for EVERY (ap, aq) ∈ [0, H)^2!
    have hquad : ∀ ap aq, ap < H → aq < H →
        (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
        (¬ (ap = 0 ∧ aq = 0) → ∃ dom, HasDom k ap aq dom) ∧
        ((ap = aq ∧ 1 ≤ ap ∧ ap ≤ H - 2) → (32 : Int) ∣ Wmode k ap aq 0 (ap % 2) 0 0) ∧
        (4 * K) ∣ odd_sqdiff_sub k ap aq ∧
        (k ≥ 7 → (4 * K) ∣ even_w4_sub k ap aq) := by
      intro ap aq hap haq
      -- Case 1: Corner (0, 0)
      by_cases h00 : ap = 0 ∧ aq = 0
      · rcases h00 with ⟨rfl, rfl⟩
        have hM := Wmode_00_moments k hk; dsimp only at hM
        refine ⟨hM.1, fun h => False.elim (h ⟨rfl, rfl⟩), fun h => by omega, hM.2.2.2.1, fun _ => ?_⟩
        rcases hM.2.2.2.2 with ⟨q, hq⟩; exact ⟨2 * q, by rw [hq]; grind⟩
      -- Case 2: Corner (H - 1, H - 1)
      · by_cases hHH : ap = H - 1 ∧ aq = H - 1
        · rcases hHH with ⟨rfl, rfl⟩
          have hM := Wmode_Hm1_Hm1_structure k hk; dsimp only at hM
          refine ⟨hM.1, fun _ => ⟨1, by decide, hM.2.1⟩, fun h => by omega, ?_, fun _ => ?_⟩
          · rw [hM.2.2.1]; have h0 := Wmode_00_moments k hk; dsimp only at h0; rw [← h0.2.1]; exact h0.2.2.2.1
          · rcases hM.2.2.2.2.2 with ⟨q, hq⟩; exact ⟨2 * q, by rw [hq]; grind⟩
        -- Case 3: Corner (0, H - 1)
        · by_cases h0H : ap = 0 ∧ aq = H - 1
          · rcases h0H with ⟨rfl, rfl⟩
            have hM := Wmode_0_Hm1_structure k hk; dsimp only at hM
            refine ⟨hM.1, fun _ => ⟨0, by decide, hM.2.1⟩, fun h => by omega, hM.2.2.2.1, hM.2.2.2.2⟩
          -- Case 4: Corner (H - 1, 0) via swap of (0, H - 1)!
          · by_cases hH0 : ap = H - 1 ∧ aq = 0
            · rcases hH0 with ⟨rfl, rfl⟩
              have hM := Wmode_0_Hm1_structure k hk; dsimp only at hM
              refine ⟨dvd16_swap hM.1, fun _ => ⟨0, hasDom_swap ⟨by decide, hM.2.1⟩⟩, fun h => by omega, ?_, fun hk7 => ?_⟩
              · rw [odd_sqdiff_sub_swap]; exact hM.2.2.2.1
              · rw [even_w4_sub_swap]; exact hM.2.2.2.2 hk7
            -- Remaining: interior / non-corner of [0, H)^2!
            · have hnc : ¬ ((ap = 0 ∨ ap = H - 1) ∧ (aq = 0 ∨ aq = H - 1)) := by
                rintro ⟨h1 | h1, h2 | h2⟩
                · exact h00 ⟨h1, h2⟩
                · exact h0H ⟨h1, h2⟩
                · exact hH0 ⟨h1, h2⟩
                · exact hHH ⟨h1, h2⟩
              -- Case 5: Family 3 (ap % 2 = aq % 2)
              by_cases hpar : ap % 2 = aq % 2
              · have hf3 : (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv) ∧
                    HasDom k ap aq (1 - ap % 2) ∧ (4 * K) ∣ odd_sqdiff_sub k ap aq ∧ (4 * K) ∣ even_w4_sub k ap aq := by
                  by_cases hk6 : k = 6
                  · subst hk6
                    have ⟨hW0, hW1, hW2, hodd⟩ := Wmode_k5_f3_base ap aq hap haq hnc hpar
                    have hI64 : (64 : Int) ∣ I_val 6 ap aq := by
                      rw [I_val_eq_Wmode_prev 6 ap aq (by decide) hap haq]; simp only [hpar, ↓reduceIte]
                      rcases hW0 with ⟨q, hq⟩
                      refine ⟨q, ?_⟩
                      change 4 * Wmode 5 ap aq 0 (aq % 2) 0 0 = 64 * q
                      rw [← hpar, hq]; omega
                    exact family3_step 6 ap aq (by decide) hap haq hnc hpar hI64 hW1 hW2 hodd
                  · have hk7 : k ≥ 7 := by omega
                    have ih1 := (ih (k - 1) (by omega) (by omega)).1
                    have ⟨hI64, hW1, hW2, hodd⟩ := f3_prev_from_indHyp k ap aq hk7 hap haq hnc hpar ih1
                    exact family3_step k ap aq hk hap haq hnc hpar hI64 hW1 hW2 hodd
                refine ⟨hf3.1, fun _ => ⟨1 - ap % 2, hf3.2.1⟩, ?_, hf3.2.2.1, fun _ => hf3.2.2.2⟩
                rintro ⟨heq, _, _⟩
                have h0 := hf3.2.1.2 0 (ap % 2) 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
                have hS0 : isSurvG8 k ap aq 0 (ap % 2) 0 0 := by
                  unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
                  rw [← hpar]; rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
                have hne_d : ¬ ((0 + ap % 2) % 2 = 1 - ap % 2) := by omega
                simp only [hS0, and_true] at h0; simp only [hne_d, ↓reduceIte] at h0; exact h0
              -- Case 6: Family 4 (ap % 2 ≠ aq % 2)
              · have hf4_01 : ∀ a b, a < H → b < H → a % 2 = 0 → b % 2 = 1 → ¬ (a = 0 ∧ b = H - 1) →
                    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k a b sig t bu bv) ∧
                    (∃ dom, HasDom k a b dom) ∧
                    (4 * K) ∣ odd_sqdiff_sub k a b ∧
                    (4 * K) ∣ even_w4_sub k a b := by
                  intro a b ha hb ha0 hb1 hne_ab
                  by_cases hk6 : k = 6
                  · subst hk6; exact family4_step_k6 a b ha hb ha0 hb1 hne_ab
                  · have hk7 : k ≥ 7 := by omega
                    have ih1 := (ih (k - 1) (by omega) (by omega)).1
                    have h16_prev2 : ∀ x y, x < 2 ^ (k - 4) → y < 2 ^ (k - 4) → x % 2 = y % 2 →
                        (16 : Int) ∣ Wmode (k - 2) x y 0 (x % 2) 0 0 := by
                      intro x y hx hy hxy
                      by_cases hk7eq : k = 7
                      · subst hk7eq; exact Wmode_k5_quad_base x y (by simpa using hx) (by simpa using hy) hxy
                      · have ih2 := (ih (k - 2) (by omega) (by omega)).1
                        have hkm4 : k - 2 - 2 = k - 4 := by omega
                        have hx' : x < 2 ^ (k - 2 - 2) := by rw [hkm4]; exact hx
                        have hy' : y < 2 ^ (k - 2 - 2) := by rw [hkm4]; exact hy
                        exact ih2.1 x y 0 (x % 2) 0 0 hx' hy' (by decide) (by omega)
                          (Nat.two_pow_pos _) (Nat.two_pow_pos _)
                    have hI64 := I_val_prev_div64 k a b hk7 ha hb h16_prev2
                    exact family4_step_from_prev k a b hk7 ha hb ha0 hb1 hne_ab ih1 hI64
                by_cases hp0 : ap % 2 = 0
                · have hq1 : aq % 2 = 1 := by omega
                  have h := hf4_01 ap aq hap haq hp0 hq1 h0H
                  exact ⟨h.1, fun _ => h.2.1, fun ⟨heq, _, _⟩ => by omega, h.2.2.1, fun _ => h.2.2.2⟩
                · have hp1 : ap % 2 = 1 := by omega
                  have hq0 : aq % 2 = 0 := by omega
                  have h := hf4_01 aq ap haq hap hq0 hp1 (fun ⟨h1, h2⟩ => hH0 ⟨h2, h1⟩)
                  refine ⟨dvd16_swap h.1, fun _ => ?_, fun ⟨heq, _, _⟩ => by omega, ?_, fun _ => ?_⟩
                  · rcases h.2.1 with ⟨dom, hdom⟩; exact ⟨dom, hasDom_swap hdom⟩
                  · rw [odd_sqdiff_sub_swap]; exact h.2.2.1
                  · rw [even_w4_sub_swap]; exact h.2.2.2
    -- Lift from quadrant to IndHyp k!
    have hHm1_odd : (Wmode k (H - 1) (H - 1) 0 1 0 0 / 16) % 2 ≠ 0 := by
      have hM := (Wmode_Hm1_Hm1_structure k hk).2.1 0 1 0 0 (by decide) (by decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hS : isSurvG8 k (H - 1) (H - 1) 0 1 0 0 := by
        unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul, hH1_odd]; decide
      dsimp only [H] at hS
      simp only [hS, and_true, show (0 + 1) % 2 = 1 by decide, ↓reduceIte] at hM; exact hM
    refine ⟨indHyp_of_quadrant k hk
      (fun ap aq sig t bu bv hap haq hsig ht hbu hbv => (hquad ap aq hap haq).1 sig t bu bv hsig ht hbu hbv)
      (fun ap aq hap haq hne => (hquad ap aq hap haq).2.1 hne)
      (fun d h1 h2 => (hquad d d (by omega) (by omega)).2.2.1 ⟨rfl, h1, h2⟩)
      hHm1_odd,
      fun ap aq hap haq => (hquad ap aq hap haq).2.2.2.1,
      fun hk7 ap aq hap haq => (hquad ap aq hap haq).2.2.2.2 hk7⟩

theorem indHyp_all (k : Nat) (hk : k ≥ 6) : IndHyp k :=
  (indHyp_and_moments_all k hk).1

theorem all_moments_div_4K (k ap aq : Nat) (hk : k ≥ 7)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3)) :
    (4 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_sub k ap aq ∧
    (4 * (2 : Int) ^ (2 * k - 6)) ∣ even_w4_sub k ap aq :=
  ⟨(indHyp_and_moments_all k (by omega)).2.1 ap aq hap haq,
   (indHyp_and_moments_all k (by omega)).2.2 hk ap aq hap haq⟩

-- ============================================================================
-- SECTION 3: UNCONDITIONAL SPLIT-PARSEVAL IDENTITY (`T4_split_parseval_sub`)
--            AND OFF-DIAGONAL / DIAGONAL CONGRUENCES (THEOREMS D & F!)
-- ============================================================================

/-- Exact mode support complement identity: for any `sig0, sig1 < 2`,
    `#supp(Fmode k ap aq sig0 0) + #supp(Fmode k ap aq sig1 1) = R^2`! -/
theorem Fmode_supp_add_complement (k ap aq sig0 sig1 : Nat) :
    let R := 2 ^ (k - 2)
    sumInt R (fun u => sumInt R (fun v => Fmode k ap aq sig0 0 u v * Fmode k ap aq sig0 0 u v)) +
    sumInt R (fun u => sumInt R (fun v => Fmode k ap aq sig1 1 u v * Fmode k ap aq sig1 1 u v)) =
    (R : Int) * (R : Int) := by
  dsimp only
  have h0 := Fmode_supp_eq k ap aq sig0 0 (by decide)
  have h1 := Fmode_supp_eq k ap aq sig1 1 (by decide)
  dsimp only at h0 h1
  simp only [show signBit 0 = 1 by decide, show signBit 1 = -1 by decide] at h0 h1
  omega

/-- **UNCONDITIONAL SPLIT-PARSEVAL IDENTITY (`T4_split_parseval_sub`, ALL `k ≥ 6`, ALL `(ap, aq) < H`)**:
    `T4_16_sub k ap aq + 2^(2k - 6) = 2^(4k - 15) + odd_sqdiff_sub k ap aq + even_w4_sub k ap aq`! -/
theorem T4_split_parseval_sub (k ap aq : Nat) (hk : k ≥ 6)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3)) :
    T4_16_sub k ap aq + (2 : Int) ^ (2 * k - 6) =
    (2 : Int) ^ (4 * k - 15) + odd_sqdiff_sub k ap aq + even_w4_sub k ap aq := by
  let r : Nat := k - 2; let R : Nat := 2 ^ r; let H : Nat := 2 ^ (k - 3)
  let K : Int := (2 : Int) ^ (2 * k - 6)
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hapR : ap < R := by change ap < H at hap; omega
  have haqR : aq < R := by change aq < H at haq; omega
  have ih := indHyp_all k hk
  have hdvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k ap aq sig t bu bv :=
    fun sig t bu bv hsig ht hbu hbv => ih.1 ap aq sig t bu bv hapR haqR hsig ht hbu hbv
  -- Pointwise decomposition: T4_16_sub = odd_sqdiff_sub + even_w4_sub + 2 * sum_odd_w2 - cnt_odd!
  let sum_odd_w2 : Int := sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt R (fun bu => sumInt R (fun bv =>
      let w := Wmode k ap aq sig t bu bv / 16
      if w % 2 ≠ 0 then w ^ 2 else 0))))
  let cnt_odd : Int := sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt R (fun bu => sumInt R (fun bv =>
      let w := Wmode k ap aq sig t bu bv / 16
      if w % 2 ≠ 0 then (1 : Int) else 0))))
  have hdecomp : T4_16_sub k ap aq + cnt_odd = 2 * sum_odd_w2 + odd_sqdiff_sub k ap aq + even_w4_sub k ap aq := by
    unfold T4_16_sub odd_sqdiff_sub even_w4_sub
    dsimp only [sum_odd_w2, cnt_odd, R, r]
    simp only [← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro sig _; apply sumInt_congr; intro t _
    apply sumInt_congr; intro bu _; apply sumInt_congr; intro bv _
    let w := Wmode k ap aq sig t bu bv / 16
    by_cases ho : w % 2 ≠ 0
    · simp only [w, ho, ↓reduceIte]; grind
    · have he : w % 2 = 0 := by omega
      simp only [w, he, ↓reduceIte]; omega
  -- Prove: cnt_odd = K AND 2 * sum_odd_w2 = 2^(4k - 15)!
  have hR2_eq : (R : Int) * (R : Int) = 4 * K := by
    dsimp only [R, r, K]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  have h256_pow : (256 : Int) * (2 : Int) ^ (4 * k - 16) = (R : Int) * (R : Int) * ((R : Int) * (R : Int)) := by
    rw [hR2_eq]; dsimp only [K]
    have h256 : (256 : Int) = 2 ^ 8 := rfl; have h16 : (16 : Int) = 2 ^ 4 := rfl
    have hmul : 4 * (2 : Int) ^ (2 * k - 6) * (4 * (2 : Int) ^ (2 * k - 6)) =
        16 * ((2 : Int) ^ (2 * k - 6) * (2 : Int) ^ (2 * k - 6)) := by grind
    rw [hmul, h256, h16, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have h2_pow15 : 2 * (2 : Int) ^ (4 * k - 16) = (2 : Int) ^ (4 * k - 15) := by
    have h : 4 * k - 15 = (4 * k - 16) + 1 := by omega
    rw [h, Int.pow_succ, Int.mul_comm]
  -- Case split: (0, 0) vs non-corner!
  have hvals : cnt_odd = K ∧ 2 * sum_odd_w2 = (2 : Int) ^ (4 * k - 15) := by
    by_cases h00 : ap = 0 ∧ aq = 0
    · rcases h00 with ⟨rfl, rfl⟩
      have h00_s := Wmode_00_structure k hk; dsimp only at h00_s
      have h64K : (64 : Int) ∣ K := by
        dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
        rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
      have h00_ev : ∀ sig t bu bv, sig < 2 → t < 2 → ¬ (sig = 1 ∧ t = 0) → bu < R → bv < R →
          (Wmode k 0 0 sig t bu bv / 16) % 2 = 0 := by
        intro sig t bu bv hsig ht hne hbu hbv
        rw [Wmode_00_other_modes k sig t bu bv (by omega) hsig ht hne hbu hbv]
        split
        · have h22 : (2 : Int) ^ (k - 2) * (2 : Int) ^ (k - 2) = 4 * K := by
            simpa [R, r] using hR2_eq
          rw [h22]; rcases h64K with ⟨qK, hqK⟩; rw [hqK]; omega
        · decide
      have hcnt_zero : ∀ sig t, sig < 2 → t < 2 → ¬ (sig = 1 ∧ t = 0) →
          sumInt R (fun bu => sumInt R (fun bv =>
            if (Wmode k 0 0 sig t bu bv / 16) % 2 ≠ 0 then (1 : Int) else 0)) = 0 := by
        intro sig t hsig ht hne
        have hpt : ∀ bu bv, bu < R → bv < R →
            (if (Wmode k 0 0 sig t bu bv / 16) % 2 ≠ 0 then (1 : Int) else 0) = 0 := by
          intro bu bv hbu hbv; simp [h00_ev sig t bu bv hsig ht hne hbu hbv]
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      have hsq_zero : ∀ sig t, sig < 2 → t < 2 → ¬ (sig = 1 ∧ t = 0) →
          sumInt R (fun bu => sumInt R (fun bv =>
            if (Wmode k 0 0 sig t bu bv / 16) % 2 ≠ 0 then (Wmode k 0 0 sig t bu bv / 16) ^ 2 else 0)) = 0 := by
        intro sig t hsig ht hne
        have hpt : ∀ bu bv, bu < R → bv < R →
            (if (Wmode k 0 0 sig t bu bv / 16) % 2 ≠ 0 then (Wmode k 0 0 sig t bu bv / 16) ^ 2 else 0) = 0 := by
          intro bu bv hbu hbv; simp [h00_ev sig t bu bv hsig ht hne hbu hbv]
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      have hcnt10 : cnt_odd = sumInt R (fun bu => sumInt R (fun bv =>
          if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) := by
        dsimp only [cnt_odd]; simp only [sumInt]
        rw [hcnt_zero 0 0 (by decide) (by decide) (by omega),
            hcnt_zero 0 1 (by decide) (by decide) (by omega),
            hcnt_zero 1 1 (by decide) (by decide) (by omega)]
        simp only [Int.zero_add, Int.add_zero]
        apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv hbv
        have h10 := h00_s.1 bu bv hbu hbv
        by_cases hS : isSurvG8 k 0 0 1 0 bu bv
        · simp only [hS, ↓reduceIte] at h10 ⊢
          have hne0 : (Wmode k 0 0 1 0 bu bv / 16) % 2 ≠ 0 := by omega
          simp [hne0]
        · simp only [hS, ↓reduceIte] at h10 ⊢; rw [h10]; decide
      have hcntK : cnt_odd = K := by
        rw [hcnt10]
        have hS_iff : ∀ bu bv, isSurvG8 k 0 0 1 0 bu bv ↔ chi r bu (R - 1) = 1 ∧ chi r bv (R - 1) = 1 := by
          intro bu bv; unfold isSurvG8; simp only [chi_zero_right, Int.mul_one, show (0 : Nat) % 2 = 0 by decide]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by decide⟩
        have h4 : 4 * sumInt R (fun bu => sumInt R (fun bv =>
            if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) = (R : Int) * (R : Int) := by
          rw [← sumInt_mul_left]
          have hpt : ∀ bu bv, 4 * (if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0) =
              (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)) := by
            intro bu bv; simp only [hS_iff bu bv]
            have h1 : chi r bu (R - 1) = 1 ∨ chi r bu (R - 1) = -1 := by unfold chi signBit; split <;> simp
            have h2 : chi r bv (R - 1) = 1 ∨ chi r bv (R - 1) = -1 := by unfold chi signBit; split <;> simp
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
          have hrew : sumInt R (fun bu => 4 * sumInt R (fun bv => if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) =
              sumInt R (fun bu => sumInt R (fun bv => (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)))) := by
            apply sumInt_congr; intro bu _; rw [← sumInt_mul_left]; exact sumInt_congr (fun bv _ => hpt bu bv)
          rw [hrew]
          have hfact : sumInt R (fun bu => sumInt R (fun bv => (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)))) =
              sumInt R (fun bu => 1 + chi r bu (R - 1)) * sumInt R (fun bv => 1 + chi r bv (R - 1)) := by
            rw [← sumInt_mul_right]; apply sumInt_congr; intro bu _; rw [← sumInt_mul_left]
          rw [hfact, sumInt_add, sumInt_const, Int.mul_one,
              sumInt_chi_orthog r (R - 1) (by have := Nat.two_pow_pos r; omega)]
          have hne : R - 1 ≠ 0 := by have : 2 ^ 4 ≤ R := Nat.pow_le_pow_right (by decide) (by omega); omega
          simp [hne, R]
        rw [hR2_eq] at h4; omega
      have hsum10 : 256 * sum_odd_w2 = sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv * Wmode k 0 0 1 0 bu bv)) := by
        dsimp only [sum_odd_w2]; simp only [sumInt]
        rw [hsq_zero 0 0 (by decide) (by decide) (by omega),
            hsq_zero 0 1 (by decide) (by decide) (by omega),
            hsq_zero 1 1 (by decide) (by decide) (by omega)]
        simp only [Int.zero_add, Int.add_zero]
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro bu hbu; rw [← sumInt_mul_left]; apply sumInt_congr; intro bv hbv
        have h10 := h00_s.1 bu bv hbu hbv
        rcases hdvd16 1 0 bu bv (by decide) (by decide) hbu hbv with ⟨q, hq⟩
        by_cases hS : isSurvG8 k 0 0 1 0 bu bv
        · simp only [hS, ↓reduceIte] at h10
          have hne0 : (Wmode k 0 0 1 0 bu bv / 16) % 2 ≠ 0 := by omega
          split
          · rw [hq]; have : (16 * q) / 16 = q := by omega
            rw [this]; grind
          · contradiction
        · simp only [hS, ↓reduceIte] at h10; rw [h10]; decide
      have hpars : sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv * Wmode k 0 0 1 0 bu bv)) =
          (R : Int) * (R : Int) * ((R : Int) * (R : Int)) := by
        unfold Wmode; rw [sum_wht2D_sq r (Fmode k 0 0 1 0)]
        have h2r : ((2 : Int) ^ (2 * r)) = (R : Int) * (R : Int) := by
          dsimp only [R]; push_cast; rw [Nat.two_mul, Int.pow_add]
        have hsupp : sumInt R (fun u => sumInt R (fun v => Fmode k 0 0 1 0 u v * Fmode k 0 0 1 0 u v)) = (R : Int) * (R : Int) := by
          have h1 : ∀ u v, Fmode k 0 0 1 0 u v * Fmode k 0 0 1 0 u v = 1 := by
            intro u v; unfold Fmode; simp only [Nat.xor_zero]
            have : (multBit (k - 1) u v + multBit (k - 1) u v) % 2 = 0 := by omega
            simp only [this, ↓reduceIte]; exact signBit_sq _
          rw [sumInt_congr (fun u _ => sumInt_congr (fun v _ => h1 u v)),
              sumInt_congr (fun _ _ => sumInt_const R 1), sumInt_const]; grind
        rw [h2r, hsupp]
      rw [hpars, ← h256_pow] at hsum10
      exact ⟨hcntK, by omega⟩
    · -- Non-corner case: use IndHyp k + card_isSurvG8_noncorner + sum_wht2D_sq!
      have hncR : ¬ ((ap = 0 ∨ ap = R - 1) ∧ (aq = 0 ∨ aq = R - 1)) := by
        rintro ⟨h1 | h1, h2 | h2⟩
        · exact h00 ⟨h1, h2⟩
        · change aq < H at haq; omega
        · change ap < H at hap; omega
        · change ap < H at hap; omega
      rcases ih.2.1 ap aq hapR haqR hncR with ⟨dom, hdom_lt, hdom⟩
      have hmode_cnt : ∀ sig t, sig < 2 → t < 2 →
          sumInt R (fun bu => sumInt R (fun bv =>
            if (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0 then (1 : Int) else 0)) =
          if (sig + t) % 2 = dom then
            sumInt R (fun bu => sumInt R (fun bv => if isSurvG8 k ap aq sig t bu bv then (1 : Int) else 0))
          else 0 := by
        intro sig t hsig ht
        by_cases hp : (sig + t) % 2 = dom
        · simp only [hp, ↓reduceIte]
          apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv hbv
          have h0 := hdom sig t bu bv hsig ht hbu hbv
          by_cases hS : isSurvG8 k ap aq sig t bu bv
          · simp only [hp, hS, and_self, ↓reduceIte] at h0 ⊢; simp [h0]
          · simp only [hS, and_false, ↓reduceIte] at h0 ⊢; rw [h0]; decide
        · simp only [hp, ↓reduceIte]
          have hpt : ∀ bu bv, bu < R → bv < R →
              (if (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0 then (1 : Int) else 0) = 0 := by
            intro bu bv hbu hbv
            have h0 := hdom sig t bu bv hsig ht hbu hbv
            by_cases hS : isSurvG8 k ap aq sig t bu bv
            · simp only [hp, hS, false_and, ↓reduceIte] at h0
              rcases h0 with ⟨q, hq⟩; rw [hq]
              have hq0 : (32 * q / 16) % 2 = 0 := by omega
              simp [hq0]
            · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
          rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
              sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      have hcntK : cnt_odd = K := by
        dsimp only [cnt_odd]; simp only [sumInt, Int.zero_add]
        rw [hmode_cnt 0 0 (by decide) (by decide), hmode_cnt 0 1 (by decide) (by decide),
            hmode_cnt 1 0 (by decide) (by decide), hmode_cnt 1 1 (by decide) (by decide)]
        have hc00 := card_isSurvG8_noncorner k ap aq 0 0 (by omega) hapR haqR hncR
        have hc01 := card_isSurvG8_noncorner k ap aq 0 1 (by omega) hapR haqR hncR
        have hc10 := card_isSurvG8_noncorner k ap aq 1 0 (by omega) hapR haqR hncR
        have hc11 := card_isSurvG8_noncorner k ap aq 1 1 (by omega) hapR haqR hncR
        dsimp only at hc00 hc01 hc10 hc11
        dsimp only [R, r, K]
        rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
        · simp only [show (0 + 0) % 2 = 0 by decide, show (0 + 1) % 2 = 1 by decide,
            show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          omega
        · simp only [show (0 + 0) % 2 = 0 by decide, show (0 + 1) % 2 = 1 by decide,
            show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
          omega
      have hmode_sq : ∀ sig t, sig < 2 → t < 2 →
          256 * sumInt R (fun bu => sumInt R (fun bv =>
            if (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0 then (Wmode k ap aq sig t bu bv / 16) ^ 2 else 0)) =
          if (sig + t) % 2 = dom then
            sumInt R (fun bu => sumInt R (fun bv => Wmode k ap aq sig t bu bv * Wmode k ap aq sig t bu bv))
          else 0 := by
        intro sig t hsig ht
        by_cases hp : (sig + t) % 2 = dom
        · simp only [hp, ↓reduceIte]; rw [← sumInt_mul_left]
          apply sumInt_congr; intro bu hbu; rw [← sumInt_mul_left]; apply sumInt_congr; intro bv hbv
          have h0 := hdom sig t bu bv hsig ht hbu hbv
          rcases hdvd16 sig t bu bv hsig ht hbu hbv with ⟨q, hq⟩
          by_cases hS : isSurvG8 k ap aq sig t bu bv
          · simp only [hp, hS, and_self, ↓reduceIte] at h0
            split
            · rw [hq]; have : (16 * q) / 16 = q := by omega
              rw [this]; grind
            · contradiction
          · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
        · simp only [hp, ↓reduceIte]
          have hpt : ∀ bu bv, bu < R → bv < R →
              (if (Wmode k ap aq sig t bu bv / 16) % 2 ≠ 0 then (Wmode k ap aq sig t bu bv / 16) ^ 2 else 0) = 0 := by
            intro bu bv hbu hbv
            have h0 := hdom sig t bu bv hsig ht hbu hbv
            by_cases hS : isSurvG8 k ap aq sig t bu bv
            · simp only [hp, hS, false_and, ↓reduceIte] at h0
              rcases h0 with ⟨q, hq⟩; rw [hq]
              have hq0 : (32 * q / 16) % 2 = 0 := by omega
              simp [hq0]
            · simp only [hS, and_false, ↓reduceIte] at h0; rw [h0]; decide
          rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv)),
              sumInt_congr (fun _ _ => by simpa using sumInt_const R 0),
              show sumInt R (fun _ => (0 : Int)) = 0 by simpa using sumInt_const R 0]; decide
      have hsum_w2 : 256 * sum_odd_w2 = (R : Int) * (R : Int) * ((R : Int) * (R : Int)) := by
        dsimp only [sum_odd_w2]; simp only [sumInt, Int.zero_add, Int.mul_add]
        rw [hmode_sq 0 0 (by decide) (by decide), hmode_sq 0 1 (by decide) (by decide),
            hmode_sq 1 0 (by decide) (by decide), hmode_sq 1 1 (by decide) (by decide)]
        have h2r : ((2 : Int) ^ (2 * r)) = (R : Int) * (R : Int) := by
          dsimp only [R]; push_cast; rw [Nat.two_mul, Int.pow_add]
        rcases (by omega : dom = 0 ∨ dom = 1) with rfl | rfl
        · simp only [show (0 + 0) % 2 = 0 by decide, show (0 + 1) % 2 = 1 by decide,
            show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.add_zero, Int.zero_add]
          unfold Wmode; rw [sum_wht2D_sq r _, sum_wht2D_sq r _, h2r, ← Int.mul_add, Fmode_supp_add_complement]
        · simp only [show (0 + 0) % 2 = 0 by decide, show (0 + 1) % 2 = 1 by decide,
            show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Int.add_zero, Int.zero_add]
          unfold Wmode; rw [sum_wht2D_sq r _, sum_wht2D_sq r _, h2r, ← Int.mul_add, Int.add_comm, Fmode_supp_add_complement]
      rw [← h256_pow] at hsum_w2
      exact ⟨hcntK, by omega⟩
  rw [hvals.1, hvals.2] at hdecomp; exact hdecomp

/-- **UNCONDITIONAL OFF-DIAGONAL & DIAGONAL SPLIT-PARSEVAL (`sub_q_split_parseval`, ALL `k ≥ 7`, ALL `ap, aq < H`)**:
    1. `2^(2*k + 10) ∣ T4_sub k ap aq`,
    2. `(T4_sub k ap aq / 2^(2*k + 10)) % 4 = 3`,
    3. `(T4_sub k ap aq / 2^(2*k + 10)) % 8 = (7 + (even_w4_sub k ap aq / 2^(2*k-6)) % 8 + 4 * ((odd_sqdiff_sub k ap aq / (4 * 2^(2*k-6))) % 2)) % 8`! -/
theorem sub_q_split_parseval (k ap aq : Nat) (hk : k ≥ 7)
    (hap : ap < 2 ^ (k - 3)) (haq : aq < 2 ^ (k - 3)) :
    let P : Int := (2 : Int) ^ (2 * k + 10)
    let K : Int := (2 : Int) ^ (2 * k - 6)
    P ∣ T4_sub k ap aq ∧
    (T4_sub k ap aq / P) % 4 = 3 ∧
    (T4_sub k ap aq / P) % 8 =
      (7 + (even_w4_sub k ap aq / K) % 8 + 4 * ((odd_sqdiff_sub k ap aq / (4 * K)) % 2)) % 8 := by
  dsimp only
  let K : Int := (2 : Int) ^ (2 * k - 6)
  let P : Int := (2 : Int) ^ (2 * k + 10)
  have hP_eq : P = 65536 * K := by
    dsimp only [P, K]; have h65 : (65536 : Int) = 2 ^ 16 := rfl
    rw [h65, ← Int.pow_add]; congr 1; omega
  have hKpos : (0 : Int) < K := by
    have hcast : K = ((2 ^ (2 * k - 6) : Nat) : Int) := by dsimp only [K]; push_cast; rfl
    rw [hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hT_eq : T4_sub k ap aq = 65536 * T4_16_sub k ap aq := by
    apply T4_sub_eq_65536_T4_16_sub
    intro sig t bu bv hsig ht hbu hbv
    have hR2H : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      have hsub : k - 2 = (k - 3) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    exact (indHyp_all k (by omega)).1 ap aq sig t bu bv (by omega) (by omega) hsig ht hbu hbv
  have hsplit := T4_split_parseval_sub k ap aq (by omega) hap haq
  have ⟨hsq_dvd, hev_dvd⟩ := all_moments_div_4K k ap aq hk hap haq
  rcases hsq_dvd with ⟨sq_q, hsq_eq⟩
  rcases hev_dvd with ⟨ev_q, hev_eq⟩
  have hpow : (2 : Int) ^ (4 * k - 15) = K * (8 * (2 : Int) ^ (2 * k - 12)) := by
    dsimp only [K]; have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h8, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have hT16_eq : T4_16_sub k ap aq = K * (8 * (2 : Int) ^ (2 * k - 12) - 1 + 4 * sq_q + 4 * ev_q) := by
    rw [hpow, hsq_eq, hev_eq] at hsplit; grind
  have hTsub_eq : T4_sub k ap aq = P * (8 * (2 : Int) ^ (2 * k - 12) - 1 + 4 * sq_q + 4 * ev_q) := by
    rw [hT_eq, hT16_eq, hP_eq]; grind
  have hPpos : P ≠ 0 := by
    have hPgt : (0 : Int) < P := by
      have hcast : P = ((2 ^ (2 * k + 10) : Nat) : Int) := by dsimp only [P]; push_cast; rfl
      rw [hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
    omega
  have hq : T4_sub k ap aq / P = 8 * (2 : Int) ^ (2 * k - 12) - 1 + 4 * sq_q + 4 * ev_q := by
    rw [hTsub_eq, Int.mul_ediv_cancel_left _ hPpos]
  have hev_div : even_w4_sub k ap aq / K = 4 * ev_q := by
    have : even_w4_sub k ap aq = K * (4 * ev_q) := by rw [hev_eq]; grind
    rw [this, Int.mul_ediv_cancel_left _ (by omega)]
  have hsq_div : odd_sqdiff_sub k ap aq / (4 * K) = sq_q := by
    rw [hsq_eq, Int.mul_ediv_cancel_left _ (by omega)]
  refine ⟨⟨_, hTsub_eq⟩, ?_, ?_⟩
  · rw [hq]; omega
  · rw [hq, hev_div, hsq_div]; omega

end MultiplicationMagic
