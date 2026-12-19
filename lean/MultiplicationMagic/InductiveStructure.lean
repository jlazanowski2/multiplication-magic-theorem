import MultiplicationMagic.InductiveCore

/-!
  MultiplicationMagic/InductiveStructure.lean

  FAMILY 2 BOUNDARY EXACT FORMS (`(H,H)`, `(0,H)`, `(H-1,H-1)`, `(0,H-1)`),
  UNIVERSAL STRONG INDUCTION `IndHyp k` (ALL `k >= 6`),
  OFF-DIAGONAL `q(ap, aq) ≡ 3 (mod 4)`, AND DIAGONAL SPLIT-PARSEVAL WIRING.
-/

namespace MultiplicationMagic

/-- **EXACT CLOSED FORMS OF ALL 4 MODES OF `(H, H)` (`ALL k ≥ 5`)**:
    - `(0, 0)` & `(1, 1)`: exact 2-spike functions (`±2*K` at 2 points, `0` elsewhere!)
    - `(0, 1)` & `(1, 0)`: exact disjoint half-splits of `Wmode k 0 0 1 0`! -/
theorem Wmode_HH_exact (k bu bv : Nat) (hk : k ≥ 5)
    (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    let r : Nat := k - 2; let H : Nat := 2 ^ (k - 3)
    let K : Int := (H : Int) * (H : Int)
    Wmode k H H 0 0 bu bv =
      (if bu = 3 ∧ bv = 3 then 2 * K else 0) -
      (if bu = (H + 2) ∧ bv = (H + 2) then 2 * K else 0) ∧
    Wmode k H H 1 1 bu bv =
      -(if bu = (H + 3) ∧ bv = 2 then 2 * K else 0) -
      (if bu = 2 ∧ bv = (H + 3) then 2 * K else 0) ∧
    Wmode k H H 0 1 bu bv =
      (if chi r bu H * chi r bv H = 1 then Wmode k 0 0 1 0 (bu ^^^ (H + 3)) (bv ^^^ 2) else 0) ∧
    Wmode k H H 1 0 bu bv =
      (if chi r bu H * chi r bv H = 1 then Wmode k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 3) else 0) := by
  dsimp only
  let r : Nat := k - 2; let R : Nat := 2 ^ r; let H : Nat := 2 ^ (k - 3); let K : Int := (H : Int) * (H : Int)
  have hr : r ≥ 3 := by omega
  have hHge4 : H ≥ 4 := by
    show 2 ^ (k - 3) ≥ 4
    have : 2 ^ 2 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hRK : (2 ^ r : Int) * (2 ^ r : Int) = 4 * K := by
    have h1 : (2 ^ r : Int) = 2 * (H : Int) := by
      show (2 ^ r : Int) = 2 * ((2 ^ (k - 3) : Nat) : Int)
      have : r = (k - 3) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm]; push_cast; rfl
    rw [h1]; dsimp only [K]; grind
  have hH_eq : 2 ^ (r - 1) = H := by rw [show r - 1 = k - 3 by omega]
  have hH_lt_R : H < 2 ^ r := by change H < R; omega
  have h3_lt_R : 3 < 2 ^ r := by change 3 < R; omega
  have h2_lt_R : 2 < 2 ^ r := by change 2 < R; omega
  have hH2_lt_R : H + 2 < 2 ^ r := by change H + 2 < R; omega
  have hH3_lt_R : H + 3 < 2 ^ r := by change H + 3 < R; omega
  have hpt : ∀ u v, u < R → v < R →
      2 * Fmode k H H 0 0 u v = chi r 3 u * chi r 3 v - chi r (H + 2) u * chi r (H + 2) v ∧
      2 * Fmode k H H 1 1 u v = -(chi r (H + 3) u * chi r 2 v) - chi r 2 u * chi r (H + 3) v ∧
      2 * Fmode k H H 0 1 u v = chi r (H + 3) u * chi r 2 v *
        (Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H)) ∧
      2 * Fmode k H H 1 0 u v = chi r 3 u * chi r 3 v *
        (Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H)) := by
    intro u v hu hv
    have hL := thm_G_L3a_boundary_HH (u % 4) (v % 4) (bit (k - 3) u) (bit (k - 3) v) (P_val k u v % 8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    unfold check_L3a_state at hL; dsimp only at hL
    have hV1 : P_val k (u ^^^ H) (v ^^^ H) % 8 =
        (P_val k u v % 8 +
          (if (bit (k - 3) u == 0) = true then 1 + 2 * (v % 4) else 8 - (1 + 2 * (v % 4))) +
          (if (bit (k - 3) v == 0) = true then 1 + 2 * (u % 4) else 8 - (1 + 2 * (u % 4)))) % 8 := by
      have hP := P_val_xor_HH k u v hk hu hv; dsimp only at hP
      rw [hP]
      by_cases hx : bit (k - 3) u = 0 <;> by_cases hy : bit (k - 3) v = 0 <;>
        simp [hx, hy]
    have hC0 : P_val k u v % 8 / 2 % 2 = multBit (k - 1) u v := by
      have := P_val_div2_mod2 k u v (by omega); omega
    have hA0 : P_val k u v % 8 / 4 % 2 = multBit k u v := by
      have := P_val_div4_mod2 k u v (by omega); omega
    have hC1 : P_val k (u ^^^ H) (v ^^^ H) % 8 / 2 % 2 = multBit (k - 1) (u ^^^ H) (v ^^^ H) := by
      have := P_val_div2_mod2 k (u ^^^ H) (v ^^^ H) (by omega); omega
    have hA1 : P_val k (u ^^^ H) (v ^^^ H) % 8 / 4 % 2 = multBit k (u ^^^ H) (v ^^^ H) := by
      have := P_val_div4_mod2 k (u ^^^ H) (v ^^^ H) (by omega); omega
    rw [← hV1, hC0, hA0, hC1, hA1] at hL
    simp only [Bool.and_eq_true, beq_iff_eq] at hL
    have hm_u : u % 4 % 2 = u % 2 := by omega
    have hm_v : v % 4 % 2 = v % 2 := by omega
    have hd_u : u % 4 / 2 % 2 = u / 2 % 2 := by omega
    have hd_v : v % 4 / 2 % 2 = v / 2 % 2 := by omega
    rw [hm_u, hm_v, hd_u, hd_v] at hL
    rcases hL with ⟨hdC, hrest⟩
    clear hV1 hC0 hA0 hC1 hA1 hm_u hm_v hd_u hd_v
    have hchi3u := chi_3 r u (by omega)
    have hchi3v := chi_3 r v (by omega)
    have hchi2u : chi r 2 u = signBit (u / 2 % 2) := by
      have := chi_pow2 r 1 u (by omega); unfold bit at this; simpa using this
    have hchi2v : chi r 2 v = signBit (v / 2 % 2) := by
      have := chi_pow2 r 1 v (by omega); unfold bit at this; simpa using this
    have hchiH1u : chi r (H + 1) u = signBit (u % 2 + bit (k - 3) u) := by
      have h1 := chi_H_plus_1 r u hr; rw [hH_eq, show r - 1 = k - 3 by omega] at h1; exact h1
    have hchiH1v : chi r (H + 1) v = signBit (v % 2 + bit (k - 3) v) := by
      have h1 := chi_H_plus_1 r v hr; rw [hH_eq, show r - 1 = k - 3 by omega] at h1; exact h1
    have hchiH3u : chi r (H + 3) u = signBit (u % 2 + u / 2 % 2 + bit (k - 3) u) := by
      have h1 := chi_H_plus_3 r u hr; rw [hH_eq, show r - 1 = k - 3 by omega] at h1; exact h1
    have hchiH3v : chi r (H + 3) v = signBit (v % 2 + v / 2 % 2 + bit (k - 3) v) := by
      have h1 := chi_H_plus_3 r v hr; rw [hH_eq, show r - 1 = k - 3 by omega] at h1; exact h1
    have hchiH2u : chi r (H + 2) u = chi r 3 u * chi r (H + 1) u := by
      have hxor : H + 2 = 3 ^^^ (H + 1) := by
        have h1 : 3 < H := by omega
        have h2 : 1 < H := by omega
        have h := xor_add_mul_pow (r := k - 3) (a1 := 3) (b1 := 0) (a2 := 1) (b2 := 1) h1 h2
        have h31 : (3 : Nat) ^^^ 1 = 2 := rfl
        have h01 : (0 : Nat) ^^^ 1 = 1 := rfl
        rw [h31, h01] at h; simpa [H, Nat.add_comm] using h.symm
      rw [hxor, chi_xor_left]
    have hchiH2v : chi r (H + 2) v = chi r 3 v * chi r (H + 1) v := by
      have hxor : H + 2 = 3 ^^^ (H + 1) := by
        have h1 : 3 < H := by omega
        have h2 : 1 < H := by omega
        have h := xor_add_mul_pow (r := k - 3) (a1 := 3) (b1 := 0) (a2 := 1) (b2 := 1) h1 h2
        have h31 : (3 : Nat) ^^^ 1 = 2 := rfl
        have h01 : (0 : Nat) ^^^ 1 = 1 := rfl
        rw [h31, h01] at h; simpa [H, Nat.add_comm] using h.symm
      rw [hxor, chi_xor_left]
    have hchi2_H3u : chi r 2 u = chi r (H + 3) u * chi r (H + 1) u := by
      rw [hchi2u, hchiH3u, hchiH1u, ← signBit_add]; apply signBit_eq_of_mod2; omega
    have hchiH3_2v : chi r (H + 3) v = chi r 2 v * chi r (H + 1) v := by
      rw [hchiH3v, hchi2v, hchiH1v, ← signBit_add]; apply signBit_eq_of_mod2; omega
    have hdC_sign : signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ H) (v ^^^ H)) =
        -(chi r (H + 1) u * chi r (H + 1) v) := by
      rw [← signBit_mod2, hdC, hchiH1u, hchiH1v, ← signBit_add]
      unfold signBit; split <;> split <;> omega
    by_cases hdc1 : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 = 1
    · simp only [hdc1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨hdA, hdAC1⟩
      have hprod_H1 : chi r (H + 1) u * chi r (H + 1) v = 1 := by
        have : signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ H) (v ^^^ H)) = -1 := by
          unfold signBit; rw [hdc1]; decide
        omega
      have hC_opp : Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H) = -Fmode k 0 0 1 0 u v := by
        rw [Fmode_00_10_eq_signBit, Fmode_00_10_eq_signBit]
        unfold signBit; split <;> split <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Fmode; simp only [hdc1, show (1 = 0) ↔ False by decide, ↓reduceIte]
        rw [hchiH2u, hchiH2v]
        have hre : (chi r 3 u * chi r (H + 1) u) * (chi r 3 v * chi r (H + 1) v) =
            (chi r 3 u * chi r 3 v) * (chi r (H + 1) u * chi r (H + 1) v) := by
          rw [Int.mul_assoc, Int.mul_left_comm (chi r (H + 1) u), ← Int.mul_assoc]
        rw [hre, hprod_H1, Int.mul_one, Int.sub_self, Int.mul_zero]
      · unfold Fmode; simp only [hdc1, ↓reduceIte, Nat.one_mul]
        rw [hchi2_H3u, hchiH3_2v]
        have h1 : signBit (multBit k u v + multBit k (u ^^^ H) (v ^^^ H) + multBit (k - 1) (u ^^^ H) (v ^^^ H)) =
            -(chi r (H + 3) u * chi r 2 v) := by
          rw [hchiH3u, hchi2v, ← signBit_add]
          have hm : (multBit k u v + multBit k (u ^^^ H) (v ^^^ H) + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 =
              ((multBit k u v + multBit k (u ^^^ H) (v ^^^ H)) % 2 + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 := by omega
          rw [signBit_eq_of_mod2 hm, ← signBit_mod2, hdAC1]; unfold signBit; split <;> split <;> omega
        rw [h1]
        have hre : (chi r (H + 3) u * chi r (H + 1) u) * (chi r 2 v * chi r (H + 1) v) =
            (chi r (H + 3) u * chi r 2 v) * (chi r (H + 1) u * chi r (H + 1) v) := by
          rw [Int.mul_assoc, Int.mul_left_comm (chi r (H + 1) u), ← Int.mul_assoc]
        rw [hre, hprod_H1, Int.mul_one]; omega
      · rw [hC_opp, Fmode_00_10_eq_signBit]
        unfold Fmode; simp only [hdc1, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        have h1 : signBit (multBit k u v + multBit k (u ^^^ H) (v ^^^ H)) =
            chi r (H + 3) u * chi r 2 v * signBit (multBit (k - 1) u v) := by
          rw [hchiH3u, hchi2v, ← signBit_add, ← signBit_add, ← signBit_mod2, hdA]
          apply signBit_eq_of_mod2; omega
        rw [h1, show signBit (multBit (k - 1) u v) - -signBit (multBit (k - 1) u v) =
            2 * signBit (multBit (k - 1) u v) by omega, Int.mul_left_comm]
      · rw [hC_opp]
        unfold Fmode; simp only [hdc1, show (1 = 0) ↔ False by decide, ↓reduceIte]
        rw [← Int.sub_eq_add_neg, Int.sub_self, Int.mul_zero, Int.mul_zero]
    · have hdc0 : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 = 0 := by omega
      simp only [hdc1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨hdA, hdAC1⟩
      have hprod_H1 : chi r (H + 1) u * chi r (H + 1) v = -1 := by
        have : signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ H) (v ^^^ H)) = 1 := by
          unfold signBit; rw [hdc0]; decide
        omega
      have hC_eq : Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H) = Fmode k 0 0 1 0 u v := by
        rw [Fmode_00_10_eq_signBit, Fmode_00_10_eq_signBit]
        apply signBit_eq_of_mod2; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Fmode; simp only [hdc0, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        rw [hchiH2u, hchiH2v]
        have h1 : signBit (multBit k u v + multBit k (u ^^^ H) (v ^^^ H)) = chi r 3 u * chi r 3 v := by
          rw [hchi3u, hchi3v, ← signBit_add, ← signBit_mod2, hdA]; apply signBit_eq_of_mod2; omega
        rw [h1]
        have hre : (chi r 3 u * chi r (H + 1) u) * (chi r 3 v * chi r (H + 1) v) =
            (chi r 3 u * chi r 3 v) * (chi r (H + 1) u * chi r (H + 1) v) := by
          rw [Int.mul_assoc, Int.mul_left_comm (chi r (H + 1) u), ← Int.mul_assoc]
        rw [hre, hprod_H1, Int.mul_neg_one]; omega
      · unfold Fmode; simp only [hdc0, show (0 = 1) ↔ False by decide, ↓reduceIte]
        rw [hchi2_H3u, hchiH3_2v]
        have hre : (chi r (H + 3) u * chi r (H + 1) u) * (chi r 2 v * chi r (H + 1) v) =
            (chi r (H + 3) u * chi r 2 v) * (chi r (H + 1) u * chi r (H + 1) v) := by
          rw [Int.mul_assoc, Int.mul_left_comm (chi r (H + 1) u), ← Int.mul_assoc]
        rw [hre, hprod_H1, Int.mul_neg_one]; omega
      · rw [hC_eq]
        unfold Fmode; simp only [hdc0, show (0 = 1) ↔ False by decide, ↓reduceIte]
        rw [Int.sub_self, Int.mul_zero, Int.mul_zero]
      · rw [hC_eq, Fmode_00_10_eq_signBit]
        unfold Fmode; simp only [hdc0, ↓reduceIte, Nat.one_mul]
        have h1 : signBit (multBit k u v + multBit k (u ^^^ H) (v ^^^ H) + multBit (k - 1) (u ^^^ H) (v ^^^ H)) =
            chi r 3 u * chi r 3 v * signBit (multBit (k - 1) u v) := by
          rw [hchi3u, hchi3v, ← signBit_add, ← signBit_add]
          have hm : (multBit k u v + multBit k (u ^^^ H) (v ^^^ H) + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 =
              ((multBit k u v + multBit k (u ^^^ H) (v ^^^ H)) % 2 + multBit (k - 1) (u ^^^ H) (v ^^^ H)) % 2 := by omega
          rw [signBit_eq_of_mod2 hm, ← signBit_mod2, hdAC1]; apply signBit_eq_of_mod2; omega
        rw [h1, show signBit (multBit (k - 1) u v) + signBit (multBit (k - 1) u v) =
            2 * signBit (multBit (k - 1) u v) by omega, Int.mul_left_comm]
  have h2W : ∀ (f : Nat → Nat → Int), 2 * wht2D r f bu bv = wht2D r (fun u v => 2 * f u v) bu bv :=
    fun f => (wht2D_mul_const r 2 f bu bv).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := h2W (Fmode k H H 0 0)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).1)] at h
    have hsub : wht2D r (fun u v => chi r 3 u * chi r 3 v - chi r (H + 2) u * chi r (H + 2) v) bu bv =
        wht2D r (fun u v => chi r 3 u * chi r 3 v) bu bv -
        wht2D r (fun u v => chi r (H + 2) u * chi r (H + 2) v) bu bv := by
      unfold wht2D; rw [← sumInt_sub]; apply sumInt_congr; intro u _
      rw [← sumInt_sub]; apply sumInt_congr; intro v _
      dsimp only; rw [Int.sub_mul, Int.sub_mul]
    rw [hsub, wht2D_chi_spike r 3 3 bu bv h3_lt_R h3_lt_R hbu hbv,
        wht2D_chi_spike r (H + 2) (H + 2) bu bv hH2_lt_R hH2_lt_R hbu hbv, hRK] at h
    unfold Wmode; dsimp only [r, H, K] at h ⊢
    by_cases h1 : bu = 3 ∧ bv = 3 <;> by_cases h2 : bu = 2 ^ (k - 3) + 2 ∧ bv = 2 ^ (k - 3) + 2 <;>
      simp only [h1, h2, and_self, ↓reduceIte] at h ⊢ <;> omega
  · have h := h2W (Fmode k H H 1 1)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.1)] at h
    have hneg : ∀ n (g : Nat → Int), -sumInt n g = sumInt n (fun i => -g i) := by
      intro n g; induction n with
      | zero => simp [sumInt]
      | succ m ih => simp only [sumInt]; omega
    have hsub : wht2D r (fun u v => -(chi r (H + 3) u * chi r 2 v) - chi r 2 u * chi r (H + 3) v) bu bv =
        -wht2D r (fun u v => chi r (H + 3) u * chi r 2 v) bu bv -
        wht2D r (fun u v => chi r 2 u * chi r (H + 3) v) bu bv := by
      unfold wht2D; rw [hneg, ← sumInt_sub]; apply sumInt_congr; intro u _
      rw [hneg, ← sumInt_sub]; apply sumInt_congr; intro v _
      dsimp only; rw [Int.sub_mul, Int.sub_mul, Int.neg_mul, Int.neg_mul]
    rw [hsub, wht2D_chi_spike r (H + 3) 2 bu bv hH3_lt_R h2_lt_R hbu hbv,
        wht2D_chi_spike r 2 (H + 3) bu bv h2_lt_R hH3_lt_R hbu hbv, hRK] at h
    unfold Wmode; dsimp only [r, H, K] at h ⊢
    by_cases h1 : bu = 2 ^ (k - 3) + 3 ∧ bv = 2 <;> by_cases h2 : bu = 2 ∧ bv = 2 ^ (k - 3) + 3 <;>
      simp only [h1, h2, and_self, ↓reduceIte] at h ⊢ <;> omega
  · have h := h2W (Fmode k H H 0 1)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.2.1), wht2D_modulate] at h
    have hsub : wht2D r (fun u v => Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H))
        (bu ^^^ (H + 3)) (bv ^^^ 2) =
        Wmode k 0 0 1 0 (bu ^^^ (H + 3)) (bv ^^^ 2) -
        chi r (bu ^^^ (H + 3)) H * chi r (bv ^^^ 2) H * Wmode k 0 0 1 0 (bu ^^^ (H + 3)) (bv ^^^ 2) := by
      unfold Wmode
      have hlin : wht2D r (fun u v => Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H))
          (bu ^^^ (H + 3)) (bv ^^^ 2) =
          wht2D r (Fmode k 0 0 1 0) (bu ^^^ (H + 3)) (bv ^^^ 2) -
          wht2D r (fun u v => Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H)) (bu ^^^ (H + 3)) (bv ^^^ 2) := by
        unfold wht2D; rw [← sumInt_sub]; apply sumInt_congr; intro u _
        rw [← sumInt_sub]; apply sumInt_congr; intro v _
        dsimp only; rw [Int.sub_mul, Int.sub_mul]
      rw [hlin, wht2D_shift r H H hH_lt_R hH_lt_R (Fmode k 0 0 1 0)]
    rw [hsub] at h
    have hc1 : chi r (bu ^^^ (H + 3)) H = -chi r bu H := by
      rw [chi_xor_left, chi_comm r (H + 3) H, ← hH_eq, chi_pow2 r (r - 1) (2 ^ (r - 1) + 3) (by omega)]
      have hbit : bit (r - 1) (2 ^ (r - 1) + 3) = 1 := by
        unfold bit
        have h3 : 3 < 2 ^ (r - 1) := by omega
        have h1 : (2 ^ (r - 1) + 3) / 2 ^ (r - 1) = 1 := by
          rw [Nat.add_comm, show 3 + 2 ^ (r - 1) = 3 + 2 ^ (r - 1) * 1 by omega, add_mul_pow_div h3]
        rw [h1]
      rw [hbit]; simp [signBit]
    have hc2 : chi r (bv ^^^ 2) H = chi r bv H := by
      rw [chi_xor_left, chi_comm r 2 H, ← hH_eq, chi_pow2 r (r - 1) 2 (by omega)]
      have hbit : bit (r - 1) 2 = 0 := by
        unfold bit; rw [Nat.div_eq_of_lt (by omega : 2 < 2 ^ (r - 1))]
      rw [hbit]; simp [signBit]
    rw [hc1, hc2, Int.neg_mul] at h
    unfold Wmode at h ⊢; dsimp only [r, H] at h ⊢
    have hcp : chi (k - 2) bu (2 ^ (k - 3)) * chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨
        chi (k - 2) bu (2 ^ (k - 3)) * chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
      have h1 : chi (k - 2) bu (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bu (2 ^ (k - 3)) = -1 := by
        unfold chi signBit; split <;> simp
      have h2 : chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
        unfold chi signBit; split <;> simp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    rcases hcp with hcp | hcp
    · rw [hcp] at h ⊢; simp only [↓reduceIte]; omega
    · rw [hcp] at h ⊢; simp only [show (-1 : Int) = 1 ↔ False by decide, ↓reduceIte]; omega
  · have h := h2W (Fmode k H H 1 0)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.2.2), wht2D_modulate] at h
    have hadd : wht2D r (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H))
        (bu ^^^ 3) (bv ^^^ 3) =
        Wmode k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 3) +
        chi r (bu ^^^ 3) H * chi r (bv ^^^ 3) H * Wmode k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 3) := by
      unfold Wmode
      have hlin : wht2D r (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H))
          (bu ^^^ 3) (bv ^^^ 3) =
          wht2D r (Fmode k 0 0 1 0) (bu ^^^ 3) (bv ^^^ 3) +
          wht2D r (fun u v => Fmode k 0 0 1 0 (u ^^^ H) (v ^^^ H)) (bu ^^^ 3) (bv ^^^ 3) := by
        unfold wht2D; rw [← sumInt_add]; apply sumInt_congr; intro u _
        rw [← sumInt_add]; apply sumInt_congr; intro v _
        dsimp only; rw [Int.add_mul, Int.add_mul]
      rw [hlin, wht2D_shift r H H hH_lt_R hH_lt_R (Fmode k 0 0 1 0)]
    rw [hadd] at h
    have hc3 : ∀ b, chi r (b ^^^ 3) H = chi r b H := by
      intro b; rw [chi_xor_left, chi_comm r 3 H, ← hH_eq, chi_pow2 r (r - 1) 3 (by omega)]
      have hbit : bit (r - 1) 3 = 0 := by
        unfold bit; rw [Nat.div_eq_of_lt (by omega : 3 < 2 ^ (r - 1))]
      rw [hbit]; simp [signBit]
    rw [hc3 bu, hc3 bv] at h
    unfold Wmode at h ⊢; dsimp only [r, H] at h ⊢
    have hcp : chi (k - 2) bu (2 ^ (k - 3)) * chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨
        chi (k - 2) bu (2 ^ (k - 3)) * chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
      have h1 : chi (k - 2) bu (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bu (2 ^ (k - 3)) = -1 := by
        unfold chi signBit; split <;> simp
      have h2 : chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
        unfold chi signBit; split <;> simp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    rcases hcp with hcp | hcp
    · rw [hcp] at h ⊢; simp only [↓reduceIte]; omega
    · rw [hcp] at h ⊢; simp only [show (-1 : Int) = 1 ↔ False by decide, ↓reduceIte]; omega

-- ============================================================================
-- FAMILY 2B: `(0, H)` AND `(0, H - 1)` (ALL `k ≥ 6`, VIA `thm_F_L2e_boundary_0H`)
-- ============================================================================

/-- **EXACT CLOSED FORMS OF ALL 4 MODES OF `(0, H)` (`ALL k ≥ 5`)**:
    - `(0, 1)` & `(1, 0)`: exact disjoint half-splits of `Wmode k 0 0 1 0`!
    - `(0, 0)` & `(1, 1)`: exact spike `±2*K` PLUS `±2 * Wmode (k - 1) 0 0 1 0` on disjoint quadrants! -/
theorem Wmode_0H_exact (k bu bv : Nat) (hk : k ≥ 5)
    (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    let r : Nat := k - 2; let H : Nat := 2 ^ (k - 3); let K : Int := (H : Int) * (H : Int)
    let bu0 : Nat := bu % H; let bx : Nat := bu / H; let bv0 : Nat := bv % H; let by_ : Nat := bv / H
    Wmode k 0 H 0 1 bu bv =
      (if chi r bv H = 1 then Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ H) else 0) ∧
    Wmode k 0 H 1 0 bu bv =
      (if chi r bv H = 1 then Wmode k 0 0 1 0 (bu ^^^ 3) bv else 0) ∧
    Wmode k 0 H 0 0 bu bv =
      (if bu = 3 ∧ bv = 0 then 2 * K else 0) +
      (if bx = 1 ∧ by_ = 0 then 2 * Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 2) bv0 else 0) ∧
    Wmode k 0 H 1 1 bu bv =
      -(if bu = 2 ∧ bv = H then 2 * K else 0) +
      (if bx = 1 ∧ by_ = 1 then 2 * Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 3) bv0 else 0) := by
  dsimp only
  let r : Nat := k - 2; let R : Nat := 2 ^ r; let H : Nat := 2 ^ (k - 3); let K : Int := (H : Int) * (H : Int)
  have hr : r ≥ 3 := by omega
  have hHge4 : H ≥ 4 := by
    show 2 ^ (k - 3) ≥ 4
    have : 2 ^ 2 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hRK : (2 ^ r : Int) * (2 ^ r : Int) = 4 * K := by
    have h1 : (2 ^ r : Int) = 2 * (H : Int) := by
      show (2 ^ r : Int) = 2 * ((2 ^ (k - 3) : Nat) : Int)
      have : r = (k - 3) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm]; push_cast; rfl
    rw [h1]; dsimp only [K]; grind
  have hH_eq : 2 ^ (r - 1) = H := by rw [show r - 1 = k - 3 by omega]
  have hH_lt_R : H < 2 ^ r := by change H < R; omega
  have h3_lt_R : 3 < 2 ^ r := by change 3 < R; omega
  have h2_lt_R : 2 < 2 ^ r := by change 2 < R; omega
  let S_M2 : Nat → Nat → Int := fun u v => signBit (multBit (k - 2) u v)
  have hpt : ∀ u v, u < R → v < R →
      2 * Fmode k 0 H 0 1 u v = chi r 2 u * chi r H v *
        (Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 u (v ^^^ H)) ∧
      2 * Fmode k 0 H 1 0 u v = chi r 3 u *
        (Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H)) ∧
      2 * Fmode k 0 H 0 0 u v = chi r 3 u * (1 + chi r 1 u * chi r H v * S_M2 u v) ∧
      2 * Fmode k 0 H 1 1 u v = -(chi r 2 u * chi r H v) * (1 - chi r 1 u * chi r H v * S_M2 u v) := by
    intro u v hu hv
    have hL := thm_F_L2e_boundary_0H (u % 4) (bit (k - 3) v) (P_val k u v % 8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    unfold check_L2e_state at hL; dsimp only at hL
    have hV1 : P_val k u (v ^^^ H) % 8 =
        if (bit (k - 3) v == 0) = true then (P_val k u v % 8 + 1 + 2 * (u % 4)) % 8
        else (P_val k u v % 8 + 8 - (1 + 2 * (u % 4))) % 8 := by
      have hP := P_val_xor_H_right k u v hk hv; dsimp only [H] at hP ⊢
      rw [hP]
      by_cases hy : bit (k - 3) v = 0 <;> simp [hy]
    have hM2 : P_val k u v % 8 % 2 = multBit (k - 2) u v := by
      have := P_val_mod2 k u v; omega
    have hC0 : P_val k u v % 8 / 2 % 2 = multBit (k - 1) u v := by
      have := P_val_div2_mod2 k u v (by omega); omega
    have hA0 : P_val k u v % 8 / 4 % 2 = multBit k u v := by
      have := P_val_div4_mod2 k u v (by omega); omega
    have hC1 : P_val k u (v ^^^ H) % 8 / 2 % 2 = multBit (k - 1) u (v ^^^ H) := by
      have := P_val_div2_mod2 k u (v ^^^ H) (by omega); omega
    have hA1 : P_val k u (v ^^^ H) % 8 / 4 % 2 = multBit k u (v ^^^ H) := by
      have := P_val_div4_mod2 k u (v ^^^ H) (by omega); omega
    rw [← hV1, hM2, hC0, hA0, hC1, hA1] at hL
    simp only [Bool.and_eq_true, beq_iff_eq] at hL
    have hm_u : u % 4 % 2 = u % 2 := by omega
    have hd_u : u % 4 / 2 % 2 = u / 2 % 2 := by omega
    rw [hm_u, hd_u] at hL
    rcases hL with ⟨hdC, hrest⟩
    clear hV1 hM2 hC0 hA0 hC1 hA1 hm_u hd_u
    have hchi1u : chi r 1 u = signBit (u % 2) := by rw [chi_bit0 r 1 u (by omega) (by decide), Nat.one_mul]
    have hchi2u : chi r 2 u = signBit (u / 2 % 2) := by
      have := chi_pow2 r 1 u (by omega); unfold bit at this; simpa using this
    have hchi3u := chi_3 r u (by omega)
    have hchiHv : chi r H v = signBit (bit (k - 3) v) := by
      rw [← hH_eq, chi_pow2 r (r - 1) v (by omega), show r - 1 = k - 3 by omega]
    have hdC_sign : signBit (multBit (k - 1) u v + multBit (k - 1) u (v ^^^ H)) =
        chi r 1 u * chi r H v * S_M2 u v := by
      rw [← signBit_mod2, hdC, hchi1u, hchiHv]; dsimp only [S_M2]
      rw [← signBit_add, ← signBit_add, signBit_mod2]
    by_cases hdc0 : (multBit (k - 1) u v + multBit (k - 1) u (v ^^^ H)) % 2 = 0
    · simp only [hdc0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨hdA, hdAC1⟩
      have hprod1 : chi r 1 u * chi r H v * S_M2 u v = 1 := by
        rw [← hdC_sign]; unfold signBit; rw [hdc0]; decide
      have hC_eq : Fmode k 0 0 1 0 u (v ^^^ H) = Fmode k 0 0 1 0 u v := by
        rw [Fmode_00_10_eq_signBit, Fmode_00_10_eq_signBit]; apply signBit_eq_of_mod2; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hC_eq]
        unfold Fmode; simp only [Nat.xor_zero, hdc0, show (0 = 1) ↔ False by decide, ↓reduceIte]
        rw [Int.sub_self, Int.mul_zero, Int.mul_zero]
      · rw [hC_eq, Fmode_00_10_eq_signBit]
        unfold Fmode; simp only [Nat.xor_zero, hdc0, ↓reduceIte, Nat.one_mul]
        have h1 : signBit (multBit k u v + multBit k u (v ^^^ H) + multBit (k - 1) u (v ^^^ H)) =
            chi r 3 u * signBit (multBit (k - 1) u v) := by
          rw [hchi3u, ← signBit_add]
          have hm : (multBit k u v + multBit k u (v ^^^ H) + multBit (k - 1) u (v ^^^ H)) % 2 =
              ((multBit k u v + multBit k u (v ^^^ H)) % 2 + multBit (k - 1) u (v ^^^ H)) % 2 := by omega
          rw [signBit_eq_of_mod2 hm, ← signBit_mod2, hdAC1]; apply signBit_eq_of_mod2; omega
        rw [h1, show signBit (multBit (k - 1) u v) + signBit (multBit (k - 1) u v) =
            2 * signBit (multBit (k - 1) u v) by omega, Int.mul_left_comm]
      · unfold Fmode; simp only [Nat.xor_zero, hdc0, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        rw [hprod1]
        have h1 : signBit (multBit k u v + multBit k u (v ^^^ H)) = chi r 3 u := by
          rw [hchi3u, ← signBit_mod2, hdA, signBit_mod2]
        rw [h1, show (1 : Int) + 1 = 2 by rfl, Int.mul_comm]
      · unfold Fmode; simp only [Nat.xor_zero, hdc0, show (0 = 1) ↔ False by decide, ↓reduceIte]
        rw [hprod1, Int.sub_self, Int.mul_zero, Int.mul_zero]
    · have hdc1 : (multBit (k - 1) u v + multBit (k - 1) u (v ^^^ H)) % 2 = 1 := by omega
      simp only [hdc0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      rcases hrest with ⟨hdA, hdAC1⟩
      have hprod1 : chi r 1 u * chi r H v * S_M2 u v = -1 := by
        rw [← hdC_sign]; unfold signBit; rw [hdc1]; decide
      have hC_opp : Fmode k 0 0 1 0 u (v ^^^ H) = -Fmode k 0 0 1 0 u v := by
        rw [Fmode_00_10_eq_signBit, Fmode_00_10_eq_signBit]; unfold signBit; split <;> split <;> omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hC_opp, Fmode_00_10_eq_signBit]
        unfold Fmode; simp only [Nat.xor_zero, hdc1, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        have h1 : signBit (multBit k u v + multBit k u (v ^^^ H)) =
            chi r 2 u * chi r H v * signBit (multBit (k - 1) u v) := by
          rw [hchi2u, hchiHv, ← signBit_add, ← signBit_add, ← signBit_mod2, hdA]
          apply signBit_eq_of_mod2; omega
        rw [h1, show signBit (multBit (k - 1) u v) - -signBit (multBit (k - 1) u v) =
            2 * signBit (multBit (k - 1) u v) by omega, Int.mul_left_comm]
      · rw [hC_opp]
        unfold Fmode; simp only [Nat.xor_zero, hdc1, show (1 = 0) ↔ False by decide, ↓reduceIte]
        rw [← Int.sub_eq_add_neg, Int.sub_self, Int.mul_zero, Int.mul_zero]
      · unfold Fmode; simp only [Nat.xor_zero, hdc1, show (1 = 0) ↔ False by decide, ↓reduceIte]
        rw [hprod1, show (1 : Int) + -1 = 0 by rfl, Int.mul_zero, Int.mul_zero]
      · unfold Fmode; simp only [Nat.xor_zero, hdc1, ↓reduceIte, Nat.one_mul]
        rw [hprod1]
        have h1 : signBit (multBit k u v + multBit k u (v ^^^ H) + multBit (k - 1) u (v ^^^ H)) =
            -(chi r 2 u * chi r H v) := by
          rw [hchi2u, hchiHv, ← signBit_add]
          have hm : (multBit k u v + multBit k u (v ^^^ H) + multBit (k - 1) u (v ^^^ H)) % 2 =
              ((multBit k u v + multBit k u (v ^^^ H)) % 2 + multBit (k - 1) u (v ^^^ H)) % 2 := by omega
          rw [signBit_eq_of_mod2 hm, ← signBit_mod2, hdAC1]; unfold signBit; split <;> split <;> omega
        rw [h1, show (1 : Int) - -1 = 2 by rfl, Int.mul_comm]
  have hW_M2 : ∀ a b, a < R → b < R →
      wht2D r (fun u v => chi r 1 u * chi r H v * S_M2 u v) a b =
      if a / H = 1 ∧ b / H = 0 then 4 * Wmode (k - 1) 0 0 1 0 ((a % H) ^^^ 1) (b % H) else 0 := by
    intro a b ha hb
    let a0 : Nat := a % H; let ax : Nat := a / H; let b0 : Nat := b % H; let by_ : Nat := b / H
    have ha0 : a0 < H := Nat.mod_lt a (Nat.two_pow_pos _)
    have hb0 : b0 < H := Nat.mod_lt b (Nat.two_pow_pos _)
    have hax : ax < 2 := by show a / H < 2; rw [hR2H, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
    have hby : by_ < 2 := by show b / H < 2; rw [hR2H, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb
    have ha_eq : a = a0 + H * ax := by dsimp only [a0, ax]; have := Nat.div_add_mod a H; omega
    have hb_eq : b = b0 + H * by_ := by dsimp only [b0, by_]; have := Nat.div_add_mod b H; omega
    have hSM2_shift : ∀ u0 v0 x2 y2, u0 < H → v0 < H → x2 < 2 → y2 < 2 →
        chi r 1 (u0 + H * x2) * chi r H (v0 + H * y2) * S_M2 (u0 + H * x2) (v0 + H * y2) =
        signBit x2 * (chi (k - 3) 1 u0 * Fmode (k - 1) 0 0 1 0 u0 v0) := by
      intro u0 v0 x2 y2 hu0 hv0 hx2 hy2
      have h1 : S_M2 (u0 + H * x2) (v0 + H * y2) = signBit x2 * signBit y2 * S_M2 u0 v0 := by
        dsimp only [S_M2]; rw [← signBit_add, ← signBit_add]
        have hp := P_val_shift_H k u0 v0 x2 y2 hk; dsimp only [H] at hp ⊢
        have hm1 : P_val k (u0 + 2 ^ (k - 3) * x2) (v0 + 2 ^ (k - 3) * y2) % 8 % 2 =
            multBit (k - 2) (u0 + 2 ^ (k - 3) * x2) (v0 + 2 ^ (k - 3) * y2) := by
          have := P_val_mod2 k (u0 + 2 ^ (k - 3) * x2) (v0 + 2 ^ (k - 3) * y2); omega
        have hm0 : P_val k u0 v0 % 8 % 2 = multBit (k - 2) u0 v0 := by
          have := P_val_mod2 k u0 v0; omega
        rw [← hm1, hp]; apply signBit_eq_of_mod2
        rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hx2)) with rfl | rfl <;>
        rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hy2)) with rfl | rfl <;> omega
      have h2 : chi r 1 (u0 + H * x2) = chi (k - 3) 1 u0 := by
        rw [chi_bit0 r 1 _ (by omega) (by decide), chi_bit0 (k - 3) 1 _ (by omega) (by decide)]
        apply signBit_eq_of_mod2; have h2H : 2 ∣ H := ⟨2 ^ (k - 4), by
          show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have : k - 3 = (k - 4) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]⟩
        rcases h2H with ⟨q, hq⟩; rw [hq]
        rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hx2)) with rfl | rfl <;> omega
      have h3 : chi r H (v0 + H * y2) = signBit y2 := by
        rw [← hH_eq, chi_pow2 r (r - 1) _ (by omega)]
        have hv0' : v0 < 2 ^ (r - 1) := by rw [hH_eq]; exact hv0
        unfold bit; rw [add_mul_pow_div hv0']; exact signBit_mod2 y2
      have h4 : S_M2 u0 v0 = Fmode (k - 1) 0 0 1 0 u0 v0 := by
        dsimp only [S_M2]; rw [Fmode_00_10_eq_signBit, show k - 1 - 1 = k - 2 by omega]
      rw [h1, h2, h3, h4]
      have hsq := signBit_sq y2
      rw [Int.mul_assoc, Int.mul_assoc (signBit x2), Int.mul_left_comm (signBit y2) (signBit x2),
          ← Int.mul_assoc (signBit y2) (signBit y2), hsq, Int.one_mul, Int.mul_left_comm]
    have hr1 : r = (k - 3) + 1 := by omega
    have htop := wht2D_topbit_split (k - 3) (fun u v => chi r 1 u * chi r H v * S_M2 u v) a0 b0 ax by_ ha0 hb0
    rw [← hr1] at htop
    rw [ha_eq, hb_eq, htop]
    have h4 : ∀ u0 v0, u0 < H → v0 < H →
        chi r 1 u0 * chi r H v0 * S_M2 u0 v0 +
        signBit ax * (chi r 1 (u0 + H) * chi r H v0 * S_M2 (u0 + H) v0) +
        signBit by_ * (chi r 1 u0 * chi r H (v0 + H) * S_M2 u0 (v0 + H)) +
        signBit (ax + by_) * (chi r 1 (u0 + H) * chi r H (v0 + H) * S_M2 (u0 + H) (v0 + H)) =
        (if ax = 1 ∧ by_ = 0 then 4 * (chi (k - 3) 1 u0 * Fmode (k - 1) 0 0 1 0 u0 v0) else 0) := by
      intro u0 v0 hu0 hv0
      have s00 := hSM2_shift u0 v0 0 0 hu0 hv0 (by decide) (by decide)
      have s10 := hSM2_shift u0 v0 1 0 hu0 hv0 (by decide) (by decide)
      have s01 := hSM2_shift u0 v0 0 1 hu0 hv0 (by decide) (by decide)
      have s11 := hSM2_shift u0 v0 1 1 hu0 hv0 (by decide) (by decide)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at s00 s10 s01 s11
      rw [s00, s10, s01, s11]
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hax)) with hax' | hax' <;>
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hby)) with hby' | hby' <;>
        (rw [hax', hby']; simp [signBit]; omega)
    rw [wht2D_congr h4]
    have hdiv_a : (a0 + H * ax) / H = ax := add_mul_pow_div ha0
    have hdiv_b : (b0 + H * by_) / H = by_ := add_mul_pow_div hb0
    have hmod_a : (a0 + H * ax) % H = a0 := add_mul_pow_mod ha0
    have hmod_b : (b0 + H * by_) % H = b0 := add_mul_pow_mod hb0
    rw [hdiv_a, hdiv_b, hmod_a, hmod_b]
    by_cases hcond : ax = 1 ∧ by_ = 0
    · simp only [hcond, and_self, ↓reduceIte]
      rw [wht2D_mul_const]
      congr 1
      have hmod := wht2D_modulate (k - 3) 1 0 (Fmode (k - 1) 0 0 1 0) a0 b0
      rw [Nat.xor_zero] at hmod
      have hkm2 : k - 1 - 2 = k - 3 := by omega
      unfold Wmode; rw [hkm2, ← hmod]
      apply wht2D_congr; intro u0 v0 _ _; rw [chi_zero_left, Int.mul_one]
    · simp only [hcond, ↓reduceIte]
      unfold wht2D; simp only [Int.zero_mul]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const H 0)]
      simpa using sumInt_const H 0
  have h2W : ∀ (f : Nat → Nat → Int), 2 * wht2D r f bu bv = wht2D r (fun u v => 2 * f u v) bu bv :=
    fun f => (wht2D_mul_const r 2 f bu bv).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := h2W (Fmode k 0 H 0 1)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).1), wht2D_modulate r 2 H] at h
    have hsub : wht2D r (fun u v => Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 u (v ^^^ H))
        (bu ^^^ 2) (bv ^^^ H) =
        Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ H) -
        chi r (bv ^^^ H) H * Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ H) := by
      unfold Wmode
      have hlin : wht2D r (fun u v => Fmode k 0 0 1 0 u v - Fmode k 0 0 1 0 u (v ^^^ H))
          (bu ^^^ 2) (bv ^^^ H) =
          wht2D r (Fmode k 0 0 1 0) (bu ^^^ 2) (bv ^^^ H) -
          wht2D r (fun u v => Fmode k 0 0 1 0 (u ^^^ 0) (v ^^^ H)) (bu ^^^ 2) (bv ^^^ H) := by
        unfold wht2D; rw [← sumInt_sub]; apply sumInt_congr; intro u _
        rw [← sumInt_sub]; apply sumInt_congr; intro v _
        dsimp only; rw [Nat.xor_zero, Int.sub_mul, Int.sub_mul]
      rw [hlin, wht2D_shift r 0 H (Nat.two_pow_pos _) hH_lt_R (Fmode k 0 0 1 0),
          chi_zero_right, Int.one_mul]
    rw [hsub] at h
    have hcH : chi r (bv ^^^ H) H = -chi r bv H := by
      rw [chi_xor_left, ← hH_eq, chi_pow2 r (r - 1) (2 ^ (r - 1)) (by omega)]
      have hbit : bit (r - 1) (2 ^ (r - 1)) = 1 := by
        unfold bit; rw [Nat.div_self (Nat.two_pow_pos _)]
      rw [hbit]; simp [signBit]
    rw [hcH] at h
    unfold Wmode at h ⊢; dsimp only [r, H] at h ⊢
    have hcv : chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
      unfold chi signBit; split <;> simp
    rcases hcv with hcv | hcv
    · rw [hcv] at h ⊢; simp only [↓reduceIte]; omega
    · rw [hcv] at h ⊢; simp only [show (-1 : Int) = 1 ↔ False by decide, ↓reduceIte]; omega
  · have h := h2W (Fmode k 0 H 1 0)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.1)] at h
    have hmod : wht2D r (fun u v => chi r 3 u * (Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H))) bu bv =
        wht2D r (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H)) (bu ^^^ 3) bv := by
      have hm := wht2D_modulate r 3 0 (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H)) bu bv
      rw [Nat.xor_zero] at hm; rw [← hm]
      apply wht2D_congr; intro u v _ _; rw [chi_zero_left, Int.mul_one]
    rw [hmod] at h
    have hadd : wht2D r (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H)) (bu ^^^ 3) bv =
        Wmode k 0 0 1 0 (bu ^^^ 3) bv + chi r bv H * Wmode k 0 0 1 0 (bu ^^^ 3) bv := by
      unfold Wmode
      have hlin : wht2D r (fun u v => Fmode k 0 0 1 0 u v + Fmode k 0 0 1 0 u (v ^^^ H)) (bu ^^^ 3) bv =
          wht2D r (Fmode k 0 0 1 0) (bu ^^^ 3) bv +
          wht2D r (fun u v => Fmode k 0 0 1 0 (u ^^^ 0) (v ^^^ H)) (bu ^^^ 3) bv := by
        unfold wht2D; rw [← sumInt_add]; apply sumInt_congr; intro u _
        rw [← sumInt_add]; apply sumInt_congr; intro v _
        dsimp only; rw [Nat.xor_zero, Int.add_mul, Int.add_mul]
      rw [hlin, wht2D_shift r 0 H (Nat.two_pow_pos _) hH_lt_R (Fmode k 0 0 1 0),
          chi_zero_right, Int.one_mul]
    rw [hadd] at h
    unfold Wmode at h ⊢; dsimp only [r, H] at h ⊢
    have hcv : chi (k - 2) bv (2 ^ (k - 3)) = 1 ∨ chi (k - 2) bv (2 ^ (k - 3)) = -1 := by
      unfold chi signBit; split <;> simp
    rcases hcv with hcv | hcv
    · rw [hcv] at h ⊢; simp only [↓reduceIte]; omega
    · rw [hcv] at h ⊢; simp only [show (-1 : Int) = 1 ↔ False by decide, ↓reduceIte]; omega
  · have h := h2W (Fmode k 0 H 0 0)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.2.1)] at h
    have hsplit : wht2D r (fun u v => chi r 3 u * (1 + chi r 1 u * chi r H v * S_M2 u v)) bu bv =
        wht2D r (fun u v => chi r 3 u * chi r 0 v) bu bv +
        wht2D r (fun u v => chi r 1 u * chi r H v * S_M2 u v) (bu ^^^ 3) bv := by
      have hm := wht2D_modulate r 3 0 (fun u v => chi r 1 u * chi r H v * S_M2 u v) bu bv
      rw [Nat.xor_zero] at hm; rw [← hm]
      unfold wht2D; rw [← sumInt_add]; apply sumInt_congr; intro u _
      rw [← sumInt_add]; apply sumInt_congr; intro v _
      dsimp only; rw [chi_zero_left, Int.mul_one, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
    rw [hsplit, wht2D_chi_spike r 3 0 bu bv h3_lt_R (Nat.two_pow_pos _) hbu hbv, hRK,
        hW_M2 (bu ^^^ 3) bv (xor_lt_two_pow hbu h3_lt_R) hbv] at h
    have hbu3_xor : bu ^^^ 3 = (bu % H ^^^ 3) + H * (bu / H) := by
      have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
      have h3_eq : (3 : Nat) = 3 + H * 0 := by omega
      conv => lhs; arg 1; rw [hbu_eq]
      conv => lhs; arg 2; rw [h3_eq]
      rw [xor_add_mul_pow (r := k - 3) (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega), Nat.xor_zero]
    have hbu3_div : (bu ^^^ 3) / H = bu / H := by
      rw [hbu3_xor, add_mul_pow_div (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))]
    have hbu3_mod : (bu ^^^ 3) % H ^^^ 1 = (bu % H) ^^^ 2 := by
      rw [hbu3_xor, add_mul_pow_mod (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega)),
          Nat.xor_assoc]; rfl
    rw [hbu3_div, hbu3_mod] at h
    unfold Wmode at h ⊢; dsimp only [r, H, K] at h ⊢
    by_cases h1 : bu = 3 ∧ bv = 0 <;> by_cases h2 : bu / 2 ^ (k - 3) = 1 ∧ bv / 2 ^ (k - 3) = 0 <;>
      simp only [h1, h2, and_self, ↓reduceIte] at h ⊢ <;> omega
  · have h := h2W (Fmode k 0 H 1 1)
    rw [wht2D_congr (fun u v hu hv => (hpt u v hu hv).2.2.2)] at h
    have hneg : ∀ n (g : Nat → Int), -sumInt n g = sumInt n (fun i => -g i) := by
      intro n g; induction n with
      | zero => simp [sumInt]
      | succ m ih => simp only [sumInt]; omega
    have hsplit : wht2D r (fun u v => -(chi r 2 u * chi r H v) * (1 - chi r 1 u * chi r H v * S_M2 u v)) bu bv =
        -wht2D r (fun u v => chi r 2 u * chi r H v) bu bv +
        wht2D r (fun u v => chi r 1 u * chi r H v * S_M2 u v) (bu ^^^ 2) (bv ^^^ H) := by
      rw [← wht2D_modulate r 2 H]
      unfold wht2D; rw [hneg, ← sumInt_add]; apply sumInt_congr; intro u _
      rw [hneg, ← sumInt_add]; apply sumInt_congr; intro v _
      dsimp only
      have halg : ∀ a b : Int, -a * (1 - b) = -a + a * b := fun a b => by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]
      rw [halg, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    rw [hsplit, wht2D_chi_spike r 2 H bu bv h2_lt_R hH_lt_R hbu hbv, hRK,
        hW_M2 (bu ^^^ 2) (bv ^^^ H) (xor_lt_two_pow hbu h2_lt_R) (xor_lt_two_pow hbv hH_lt_R)] at h
    have hbu2_xor : bu ^^^ 2 = (bu % H ^^^ 2) + H * (bu / H) := by
      have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
      have h2_eq : (2 : Nat) = 2 + H * 0 := by omega
      conv => lhs; arg 1; rw [hbu_eq]
      conv => lhs; arg 2; rw [h2_eq]
      rw [xor_add_mul_pow (r := k - 3) (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega), Nat.xor_zero]
    have hbu2_div : (bu ^^^ 2) / H = bu / H := by
      rw [hbu2_xor, add_mul_pow_div (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))]
    have hbu2_mod : (bu ^^^ 2) % H ^^^ 1 = (bu % H) ^^^ 3 := by
      rw [hbu2_xor, add_mul_pow_mod (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega)),
          Nat.xor_assoc]; rfl
    have hbvH_xor : bv ^^^ H = bv % H + H * ((bv / H) ^^^ 1) := by
      have hbv_eq : bv = bv % H + H * (bv / H) := by have := Nat.div_add_mod bv H; omega
      have hH_eq' : H = 0 + H * 1 := by omega
      conv => lhs; arg 1; rw [hbv_eq]
      conv => lhs; arg 2; rw [hH_eq']
      rw [xor_add_mul_pow (r := k - 3) (Nat.mod_lt bv (Nat.two_pow_pos _)) (Nat.two_pow_pos _), Nat.xor_zero]
    have hbvH_div : (bv ^^^ H) / H = 0 ↔ bv / H = 1 := by
      rw [hbvH_xor, add_mul_pow_div (Nat.mod_lt bv (Nat.two_pow_pos _))]
      have hbv_lt2 : bv / H < 2 := by
        have hbv' : bv < H * 2 := by change bv < R at hbv; omega
        exact Nat.div_lt_of_lt_mul hbv'
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hbv_lt2)) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hbvH_mod : (bv ^^^ H) % H = bv % H := by
      rw [hbvH_xor, add_mul_pow_mod (Nat.mod_lt bv (Nat.two_pow_pos _))]
    rw [hbu2_div, hbu2_mod, hbvH_mod] at h
    unfold Wmode at h ⊢; dsimp only [r, H, K] at h hbvH_div ⊢
    by_cases h1 : bu = 2 ∧ bv = 2 ^ (k - 3) <;>
    by_cases h2 : bu / 2 ^ (k - 3) = 1 ∧ bv / 2 ^ (k - 3) = 1
    · have h2' : bu / 2 ^ (k - 3) = 1 ∧ (bv ^^^ 2 ^ (k - 3)) / 2 ^ (k - 3) = 0 := ⟨h2.1, hbvH_div.mpr h2.2⟩
      simp only [h2, h2', and_self, ↓reduceIte] at h ⊢; simp only [h1, and_self, ↓reduceIte] at h ⊢; omega
    · have h2' : ¬ (bu / 2 ^ (k - 3) = 1 ∧ (bv ^^^ 2 ^ (k - 3)) / 2 ^ (k - 3) = 0) :=
        fun hc => h2 ⟨hc.1, hbvH_div.mp hc.2⟩
      simp only [h2, h2', ↓reduceIte] at h ⊢; simp only [h1, and_self, ↓reduceIte] at h ⊢; omega
    · have h2' : bu / 2 ^ (k - 3) = 1 ∧ (bv ^^^ 2 ^ (k - 3)) / 2 ^ (k - 3) = 0 := ⟨h2.1, hbvH_div.mpr h2.2⟩
      simp only [h2, h2', and_self, ↓reduceIte] at h ⊢; simp only [h1, ↓reduceIte] at h ⊢; omega
    · have h2' : ¬ (bu / 2 ^ (k - 3) = 1 ∧ (bv ^^^ 2 ^ (k - 3)) / 2 ^ (k - 3) = 0) :=
        fun hc => h2 ⟨hc.1, hbvH_div.mp hc.2⟩
      simp only [h2, h2', ↓reduceIte] at h ⊢; simp only [h1, ↓reduceIte] at h ⊢; omega

-- ============================================================================
-- SECTION 3C: REDUCED MOMENTS, `D_4` INVARIANCES, AND BOUNDARY FAMILIES
--             `(0, 0)`, `(H - 1, H - 1)`, `(0, H - 1)` (ALL `k ≥ 6`)
-- ============================================================================

/-- Reduced 4th-moment sum `T4_16_sub k ap aq = ∑ (Wmode / 16)^4`. -/
def T4_16_sub (k ap aq : Nat) : Int :=
  sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt (2 ^ (k - 2)) (fun bu => sumInt (2 ^ (k - 2)) (fun bv =>
      (Wmode k ap aq sig t bu bv / 16) ^ 4))))

/-- Odd-part square-difference sum `∑_{w odd} (w^2 - 1)^2` where `w = Wmode / 16`. -/
def odd_sqdiff_sub (k ap aq : Nat) : Int :=
  sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt (2 ^ (k - 2)) (fun bu => sumInt (2 ^ (k - 2)) (fun bv =>
      let w := Wmode k ap aq sig t bu bv / 16
      if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0))))

/-- Even-part 4th-moment sum `∑_{w even} w^4` where `w = Wmode / 16`. -/
def even_w4_sub (k ap aq : Nat) : Int :=
  sumInt 2 (fun sig => sumInt 2 (fun t =>
    sumInt (2 ^ (k - 2)) (fun bu => sumInt (2 ^ (k - 2)) (fun bv =>
      let w := Wmode k ap aq sig t bu bv / 16
      if w % 2 = 0 then w ^ 4 else 0))))

/-- Exact `Wmode` transformation under `aq ↦ aq ^^^ (R - 1)`! -/
theorem Wmode_comp_aq (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (haq : aq < 2 ^ (k - 2)) (hsig : sig < 2) :
    let R := 2 ^ (k - 2)
    Wmode k ap (aq ^^^ (R - 1)) sig t bu bv =
    signBit (ap % 2) * Wmode k ap aq (1 - sig) t (bu ^^^ 1) bv := by
  dsimp only
  rw [Wmode_swap, Wmode_comp_ap k aq ap sig t bv bu hk haq hsig, Wmode_swap]

/-- Exact `Wmode` transformation under complementing BOTH `ap` and `aq`! -/
theorem Wmode_comp_both (k ap aq sig t bu bv : Nat) (hk : k ≥ 4)
    (hap : ap < 2 ^ (k - 2)) (haq : aq < 2 ^ (k - 2)) (hsig : sig < 2) :
    let R := 2 ^ (k - 2)
    Wmode k (ap ^^^ (R - 1)) (aq ^^^ (R - 1)) sig t bu bv =
    signBit ((aq ^^^ (R - 1)) % 2 + ap % 2) * Wmode k ap aq sig t (bu ^^^ 1) (bv ^^^ 1) := by
  dsimp only
  rw [Wmode_comp_ap k ap (aq ^^^ (2 ^ (k - 2) - 1)) sig t bu bv hk hap hsig,
      Wmode_comp_aq k ap aq (1 - sig) t bu (bv ^^^ 1) hk haq (by omega),
      show 1 - (1 - sig) = sig by omega, ← Int.mul_assoc, signBit_add]

theorem int_div16_signBit (s : Nat) (w : Int) (hd : (16 : Int) ∣ w) :
    (signBit s * w) / 16 = signBit s * (w / 16) := by
  rcases hd with ⟨q, rfl⟩
  rcases signBit_cases s with h | h <;> rw [h]
  · simp [Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
  · have h1 : (-1 : Int) * (16 * q) = 16 * (-q) := by omega
    rw [h1, Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0),
        Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
    omega

theorem int_signBit_pow2 (s : Nat) (x : Int) : (signBit s * x) ^ 2 = x ^ 2 := by
  rcases signBit_cases s with h | h <;> rw [h]
  · simp
  · have h1 : (-1 : Int) * x = -x := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.pow_succ, Int.pow_succ, Int.pow_zero]
    simp [Int.neg_mul_neg]

theorem int_signBit_pow4 (s : Nat) (x : Int) : (signBit s * x) ^ 4 = x ^ 4 := by
  rcases signBit_cases s with h | h <;> rw [h]
  · simp
  · have h1 : (-1 : Int) * x = -x := by omega
    rw [h1]
    have h2 : (-x) ^ 4 = ((-x) * (-x)) * ((-x) * (-x)) := by
      simp [Int.pow_succ, Int.mul_assoc]
    have h3 : x ^ 4 = (x * x) * (x * x) := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [h2, h3, Int.neg_mul_neg]

theorem int_signBit_mod2_eq (s : Nat) (x : Int) :
    (signBit s * x) % 2 = 0 ↔ x % 2 = 0 := by
  rcases signBit_cases s with h | h <;> rw [h] <;> omega

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]; exact Int.mul_nonneg hn hn

theorem sumInt_nonneg' (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf m (by omega)
    omega

theorem int_dvd_mul_left (c : Int) {a b : Int} (h : a ∣ b) : a ∣ (c * b) := by
  rcases h with ⟨q, hq⟩; exact ⟨c * q, by rw [hq, Int.mul_left_comm]⟩

theorem T4_sub_eq_65536_T4_16_sub (k ap aq : Nat)
    (hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    T4_sub k ap aq = 65536 * T4_16_sub k ap aq := by
  unfold T4_sub T4_16_sub
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro sig hsig
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro t ht
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro bu hbu
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro bv hbv
  rcases hdvd sig t bu bv hsig ht hbu hbv with ⟨q, hq⟩
  rw [hq, Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
  have : (16 * q) ^ 4 = 65536 * q ^ 4 := by
    simp only [Int.pow_succ, Int.pow_zero]; grind
  exact this

theorem T4_16_sub_nonneg (k ap aq : Nat) : 0 ≤ T4_16_sub k ap aq := by
  unfold T4_16_sub
  have h4 : ∀ x : Int, 0 ≤ x ^ 4 := fun x => by
    have : x ^ 4 = (x * x) * (x * x) := by simp [Int.pow_succ, Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (int_mul_self_nonneg x) (int_mul_self_nonneg x)
  exact sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ =>
    sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ => h4 _))))

theorem odd_sqdiff_sub_nonneg (k ap aq : Nat) : 0 ≤ odd_sqdiff_sub k ap aq := by
  unfold odd_sqdiff_sub
  have h2 : ∀ x : Int, 0 ≤ x ^ 2 := fun x => by
    have : x ^ 2 = x * x := by simp [Int.pow_succ]
    rw [this]; exact int_mul_self_nonneg x
  exact sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ =>
    sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ => by
      dsimp only; split
      · exact h2 _
      · omega))))

theorem even_w4_sub_nonneg (k ap aq : Nat) : 0 ≤ even_w4_sub k ap aq := by
  unfold even_w4_sub
  have h4 : ∀ x : Int, 0 ≤ x ^ 4 := fun x => by
    have : x ^ 4 = (x * x) * (x * x) := by simp [Int.pow_succ, Int.mul_assoc]
    rw [this]; exact Int.mul_nonneg (int_mul_self_nonneg x) (int_mul_self_nonneg x)
  exact sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ =>
    sumInt_nonneg' _ _ (fun _ _ => sumInt_nonneg' _ _ (fun _ _ => by
      dsimp only; split
      · exact h4 _
      · omega))))

theorem odd_sqdiff_sub_swap (k ap aq : Nat) : odd_sqdiff_sub k aq ap = odd_sqdiff_sub k ap aq := by
  unfold odd_sqdiff_sub
  apply sumInt_congr; intro sig _
  apply sumInt_congr; intro t _
  rw [sumInt_swap]
  apply sumInt_congr; intro bu _
  apply sumInt_congr; intro bv _
  simp only [Wmode_swap]

theorem even_w4_sub_swap (k ap aq : Nat) : even_w4_sub k aq ap = even_w4_sub k ap aq := by
  unfold even_w4_sub
  apply sumInt_congr; intro sig _
  apply sumInt_congr; intro t _
  rw [sumInt_swap]
  apply sumInt_congr; intro bu _
  apply sumInt_congr; intro bv _
  simp only [Wmode_swap]

theorem odd_sqdiff_sub_comp_ap (k ap aq : Nat) (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2))
    (hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    odd_sqdiff_sub k (ap ^^^ (2 ^ (k - 2) - 1)) aq = odd_sqdiff_sub k ap aq := by
  unfold odd_sqdiff_sub
  let R := 2 ^ (k - 2)
  have h1lt : 1 < R := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hinner : ∀ sig t, sig < 2 → t < 2 →
      sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k (ap ^^^ (R - 1)) aq sig t bu bv / 16
        if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
      sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k ap aq (1 - sig) t bu bv / 16
        if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) := by
    intro sig t hsig ht
    apply sumInt_congr; intro bu hbu
    rw [← sumInt_xor_reindex (k - 2) 1 h1lt (fun bv =>
      let w := Wmode k ap aq (1 - sig) t bu bv / 16
      if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)]
    apply sumInt_congr; intro bv hbv
    dsimp only
    rw [Wmode_comp_ap k ap aq sig t bu bv hk hap hsig,
        int_div16_signBit _ _ (hdvd (1 - sig) t bu (bv ^^^ 1) (by omega) ht hbu (xor_lt_two_pow hbv h1lt)),
        int_signBit_pow2]
    by_cases he : (Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) / 16) % 2 = 0
    · have he' := (int_signBit_mod2_eq (aq % 2) _).mpr he
      simp [he, he']
    · have he' : (signBit (aq % 2) * (Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) / 16)) % 2 ≠ 0 :=
        fun hc => he ((int_signBit_mod2_eq (aq % 2) _).mp hc)
      simp [he, he']
  rw [sumInt_congr (fun sig hsig => sumInt_congr (fun t ht => hinner sig t hsig ht))]
  dsimp only [R]; simp [sumInt]; omega

theorem even_w4_sub_comp_ap (k ap aq : Nat) (hk : k ≥ 4) (hap : ap < 2 ^ (k - 2))
    (hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k ap aq sig t bu bv) :
    even_w4_sub k (ap ^^^ (2 ^ (k - 2) - 1)) aq = even_w4_sub k ap aq := by
  unfold even_w4_sub
  let R := 2 ^ (k - 2)
  have h1lt : 1 < R := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hinner : ∀ sig t, sig < 2 → t < 2 →
      sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k (ap ^^^ (R - 1)) aq sig t bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) =
      sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k ap aq (1 - sig) t bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) := by
    intro sig t hsig ht
    apply sumInt_congr; intro bu hbu
    rw [← sumInt_xor_reindex (k - 2) 1 h1lt (fun bv =>
      let w := Wmode k ap aq (1 - sig) t bu bv / 16
      if w % 2 = 0 then w ^ 4 else 0)]
    apply sumInt_congr; intro bv hbv
    dsimp only
    rw [Wmode_comp_ap k ap aq sig t bu bv hk hap hsig,
        int_div16_signBit _ _ (hdvd (1 - sig) t bu (bv ^^^ 1) (by omega) ht hbu (xor_lt_two_pow hbv h1lt)),
        int_signBit_pow4]
    by_cases he : (Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) / 16) % 2 = 0
    · have he' := (int_signBit_mod2_eq (aq % 2) _).mpr he
      simp [he, he']
    · have he' : (signBit (aq % 2) * (Wmode k ap aq (1 - sig) t bu (bv ^^^ 1) / 16)) % 2 ≠ 0 :=
        fun hc => he ((int_signBit_mod2_eq (aq % 2) _).mp hc)
      simp [he, he']
  rw [sumInt_congr (fun sig hsig => sumInt_congr (fun t ht => hinner sig t hsig ht))]
  dsimp only [R]; simp [sumInt]; omega

/-- Helper: `H ^^^ (R - 1) = H - 1` where `R = 2^(k-2), H = 2^(k-3)`. -/
theorem H_xor_R_sub_one (k : Nat) (hk : k ≥ 4) :
    2 ^ (k - 3) ^^^ (2 ^ (k - 2) - 1) = 2 ^ (k - 3) - 1 := by
  have hHpos : 0 < 2 ^ (k - 3) := Nat.two_pow_pos _
  have hR2H : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hlt : 2 ^ (k - 3) < 2 ^ (k - 2) := by omega
  rw [xor_pow_sub_one_eq_sub hlt]; omega

/-- Helper: `chi r c (R - 1) = signBit (popcount c)` for small constants `c ∈ {1, 2, 3, H, H+2, H+3}`! -/
theorem chi_2_R1 (r : Nat) (hr : r ≥ 2) : chi r 2 (2 ^ r - 1) = -1 := by
  rw [show (2 : Nat) = 2 ^ 1 by rfl, chi_pow2 r 1 _ (by omega)]
  have hbit : bit 1 (2 ^ r - 1) = 1 := by
    unfold bit
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have h : r = (r - 1) + 1 := by omega
      conv => lhs; rw [h]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 1 ≤ 2 ^ (r - 1) := Nat.two_pow_pos _
    have hdiv : (2 ^ r - 1) / 2 = 2 ^ (r - 1) - 1 := by omega
    have hpow2 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      have h : r - 1 = (r - 2) + 1 := by omega
      conv => lhs; rw [h]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hge2 : 1 ≤ 2 ^ (r - 2) := Nat.two_pow_pos _
    rw [hdiv]; omega
  rw [hbit]; rfl

theorem chi_3_R1 (r : Nat) (hr : r ≥ 2) : chi r 3 (2 ^ r - 1) = 1 := by
  have h3 : (3 : Nat) = 1 ^^^ 2 := rfl
  rw [h3, chi_xor_left, chi_one_pow_sub_one r (by omega), chi_2_R1 r hr]; rfl

theorem chi_H_R1 (r : Nat) (hr : r ≥ 2) : chi r (2 ^ (r - 1)) (2 ^ r - 1) = -1 := by
  rw [chi_pow2 r (r - 1) _ (by omega)]
  have hpow : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    have h : r = (r - 1) + 1 := by omega
    conv => lhs; rw [h]
    rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos _
  have hdiv : (2 ^ r - 1) / 2 ^ (r - 1) = 1 := by
    have h1 : 2 ^ r - 1 = (2 ^ (r - 1) - 1) + 2 ^ (r - 1) * 1 := by omega
    rw [h1, add_mul_pow_div (by omega)]
  unfold bit; rw [hdiv]; rfl

theorem chi_H_plus_2_R1 (r : Nat) (hr : r ≥ 3) : chi r (2 ^ (r - 1) + 2) (2 ^ r - 1) = 1 := by
  have hlt : 2 < 2 ^ (r - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hxor : 2 ^ (r - 1) + 2 = 2 ^ (r - 1) ^^^ 2 := by
    have h := xor_add_mul_pow (r := r - 1) (a1 := 0) (b1 := 1) (a2 := 2) (b2 := 0) (Nat.two_pow_pos _) hlt
    simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.xor_zero] at h
    rw [Nat.add_comm]; exact h.symm
  rw [hxor, chi_xor_left, chi_H_R1 r (by omega), chi_2_R1 r (by omega)]; rfl

theorem chi_H_plus_3_R1 (r : Nat) (hr : r ≥ 3) : chi r (2 ^ (r - 1) + 3) (2 ^ r - 1) = -1 := by
  have hlt : 3 < 2 ^ (r - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hxor : 2 ^ (r - 1) + 3 = 2 ^ (r - 1) ^^^ 3 := by
    have h := xor_add_mul_pow (r := r - 1) (a1 := 0) (b1 := 1) (a2 := 3) (b2 := 0) (Nat.two_pow_pos _) hlt
    simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.xor_zero] at h
    rw [Nat.add_comm]; exact h.symm
  rw [hxor, chi_xor_left, chi_H_R1 r (by omega), chi_3_R1 r (by omega)]; rfl

theorem chi_H_plus_2_H (r : Nat) (hr : r ≥ 3) : chi r (2 ^ (r - 1) + 2) (2 ^ (r - 1)) = -1 := by
  rw [chi_comm, chi_pow2 r (r - 1) _ (by omega)]
  have hlt : 2 < 2 ^ (r - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hdiv : (2 ^ (r - 1) + 2) / 2 ^ (r - 1) = 1 := by
    rw [Nat.add_comm, show 2 + 2 ^ (r - 1) = 2 + 2 ^ (r - 1) * 1 by omega, add_mul_pow_div hlt]
  unfold bit; rw [hdiv]; rfl

theorem chi_small_H (r c : Nat) (hr : r ≥ 3) (hc : c < 2 ^ (r - 1)) : chi r c (2 ^ (r - 1)) = 1 := by
  rw [chi_comm, chi_pow2 r (r - 1) _ (by omega)]
  unfold bit; rw [Nat.div_eq_of_lt hc]; rfl

/-- **COMPLETE FAMILY 1 `(0, 0)` MOMENT SUMMARY (`ALL k ≥ 6`)**:
    Connects `Wmode_00_structure` directly to `odd_sqdiff_sub k 0 0` and `even_w4_sub k 0 0`! -/
theorem Wmode_00_moments (k : Nat) (hk : k ≥ 6) :
    let K : Int := (2 ^ (2 * k - 6) : Int)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < 2 ^ (k - 2) → bv < 2 ^ (k - 2) →
      (16 : Int) ∣ Wmode k 0 0 sig t bu bv) ∧
    odd_sqdiff_sub k 0 0 = odd_sqdiff_00 k ∧
    even_w4_sub k 0 0 = (K / 4) ^ 4 ∧
    (4 * K) ∣ odd_sqdiff_sub k 0 0 ∧
    (8 * K) ∣ even_w4_sub k 0 0 := by
  dsimp only
  let R := 2 ^ (k - 2); let K : Int := (2 ^ (2 * k - 6) : Int)
  have hKpos : 0 < 2 ^ (2 * k - 6) := Nat.two_pow_pos _
  have hK64I : (64 : Int) ∣ K := by
    refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    dsimp only [K]
    have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64, ← Int.pow_add]; congr 1; omega
  have hR2 : (2 ^ (k - 2) : Int) * (2 ^ (k - 2) : Int) = 4 * K := by
    dsimp only [K]; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl
    rw [h4, ← Int.pow_add]; congr 1; omega
  have h00 := Wmode_00_structure k hk
  dsimp only at h00
  have hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k 0 0 sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    by_cases h10 : sig = 1 ∧ t = 0
    · rcases h10 with ⟨rfl, rfl⟩
      exact Wmode_00_10_dvd16_all k bu bv (by omega) hbu hbv
    · rw [Wmode_00_other_modes k sig t bu bv (by omega) hsig ht h10 hbu hbv, hR2]
      split
      · rcases hK64I with ⟨q, hq⟩; exact ⟨16 * q, by omega⟩
      · exact ⟨0, by omega⟩
  have hodd : odd_sqdiff_sub k 0 0 = odd_sqdiff_00 k := by
    unfold odd_sqdiff_sub odd_sqdiff_00
    simp only [sumInt]
    have hzero : ∀ sig t, sig < 2 → t < 2 → ¬ (sig = 1 ∧ t = 0) →
        sumInt R (fun bu => sumInt R (fun bv =>
          let w := Wmode k 0 0 sig t bu bv / 16
          if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) = 0 := by
      intro sig t hsig ht hne
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 0 sig t bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0) = 0 := by
        intro bu bv hbu hbv
        dsimp only
        rw [Wmode_00_other_modes k sig t bu bv (by omega) hsig ht hne hbu hbv, hR2]
        split
        · rcases hK64I with ⟨q, hq⟩
          have : (4 * K) / 16 = 16 * q := by rw [hq]; omega
          rw [this]; simp [show (16 * q) % 2 = 0 by omega]
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h10 : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 0 1 0 bu bv / 16
        if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
        sumInt R (fun bu => sumInt R (fun bv =>
          if isSurvG8 k 0 0 1 0 bu bv then ((Wmode k 0 0 1 0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) := by
      apply sumInt_congr; intro bu hbu
      apply sumInt_congr; intro bv hbv
      dsimp only
      have hs := h00.1 bu bv hbu hbv
      by_cases hS : isSurvG8 k 0 0 1 0 bu bv
      · simp only [hS, ↓reduceIte] at hs ⊢
        simp [show (Wmode k 0 0 1 0 bu bv / 16) % 2 ≠ 0 by omega]
      · simp only [hS, ↓reduceIte] at hs ⊢
        rw [hs]; simp
    have hz00 := hzero 0 0 (by decide) (by decide) (by omega)
    have hz01 := hzero 0 1 (by decide) (by decide) (by omega)
    have hz11 := hzero 1 1 (by decide) (by decide) (by omega)
    dsimp only [R] at hz00 hz01 hz11 h10
    rw [hz00, hz01, hz11, h10]; omega
  have hev : even_w4_sub k 0 0 = (K / 4) ^ 4 := by
    unfold even_w4_sub
    simp only [sumInt]
    have h10 : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 0 1 0 bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 0 1 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hs := h00.1 bu bv hbu hbv
        by_cases hS : isSurvG8 k 0 0 1 0 bu bv
        · simp only [hS, ↓reduceIte] at hs
          simp [show (Wmode k 0 0 1 0 bu bv / 16) % 2 ≠ 0 by omega]
        · simp only [hS, ↓reduceIte] at hs; rw [hs]; simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h01 : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 0 0 1 bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 0 0 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        rw [Wmode_00_other_modes k 0 1 bu bv (by omega) (by decide) (by decide) (by omega) hbu hbv]
        simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h11 : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 0 1 1 bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 0 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        rw [Wmode_00_other_modes k 1 1 bu bv (by omega) (by decide) (by decide) (by omega) hbu hbv]
        simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h00_s : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 0 0 0 bu bv / 16
        if w % 2 = 0 then w ^ 4 else 0)) = (K / 4) ^ 4 := by
      have hpt : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 0 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) =
          if bu = 0 ∧ bv = 0 then (K / 4) ^ 4 else 0 := by
        intro bu bv hbu hbv; dsimp only
        rw [Wmode_00_other_modes k 0 0 bu bv (by omega) (by decide) (by decide) (by omega) hbu hbv, hR2]
        by_cases h0 : bu = 0 ∧ bv = 0
        · simp only [h0, and_self, ↓reduceIte]
          rcases hK64I with ⟨q, hq⟩
          have hdiv : (4 * K) / 16 = K / 4 := by rw [hq]; omega
          have hev2 : (K / 4) % 2 = 0 := by rw [hq]; omega
          rw [hdiv, hev2]; simp
        · simp [h0]
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
      have hRpos : 0 < R := Nat.two_pow_pos _
      have hinner : ∀ bu, bu < R →
          sumInt R (fun bv => if bu = 0 ∧ bv = 0 then (K / 4) ^ 4 else 0) =
          if bu = 0 then (K / 4) ^ 4 else 0 := by
        intro bu _
        by_cases hb : bu = 0
        · subst hb; simp only [true_and, ↓reduceIte]; exact sumInt_single R 0 hRpos ((K / 4) ^ 4)
        · simp only [hb, false_and, ↓reduceIte]; simpa using sumInt_const R 0
      rw [sumInt_congr hinner]
      exact sumInt_single R 0 hRpos ((K / 4) ^ 4)
    dsimp only [R] at h10 h01 h11 h00_s
    rw [h00_s, h01, h10, h11]; omega
  have hev_dvd : (8 * K) ∣ even_w4_sub k 0 0 := by
    rw [hev]; rcases hK64I with ⟨q, hq⟩
    have hd : K / 4 = 16 * q := by rw [hq]; omega
    rw [hd, hq]
    refine ⟨128 * q ^ 3, ?_⟩
    simp only [Int.pow_succ, Int.pow_zero]; grind
  refine ⟨hdvd, hodd, hev, ?_, hev_dvd⟩
  rw [hodd]; exact h00.2

/-- **COMPLETE FAMILY 2A `(H - 1, H - 1)` STRUCTURE & MOMENTS (`ALL k ≥ 6`)**:
    1. `dom = 1` on ALL of `[0, R)^2`: modes `(0, 1)` & `(1, 0)` are odd on `isSurvG8`, `0` elsewhere;
       modes `(0, 0)` & `(1, 1)` are multiples of `32` (actually `128`!).
    2. **EXACT BOUNDARY-PAIR IDENTITY**: `odd_sqdiff_sub k (H - 1) (H - 1) = odd_sqdiff_00 k`!
    3. **EXACT EVEN MOMENT**: `even_w4_sub k (H - 1) (H - 1) = 4 * (K / 8) ^ 4`, divisible by `8 * K`! -/
theorem Wmode_Hm1_Hm1_structure (k : Nat) (hk : k ≥ 6) :
    let R := 2 ^ (k - 2); let H := 2 ^ (k - 3); let K : Int := (2 ^ (2 * k - 6) : Int)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k (H - 1) (H - 1) sig t bu bv) ∧
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      if (sig + t) % 2 = 1 ∧ isSurvG8 k (H - 1) (H - 1) sig t bu bv then
        (Wmode k (H - 1) (H - 1) sig t bu bv / 16) % 2 ≠ 0
      else if isSurvG8 k (H - 1) (H - 1) sig t bu bv then
        (32 : Int) ∣ Wmode k (H - 1) (H - 1) sig t bu bv
      else
        Wmode k (H - 1) (H - 1) sig t bu bv = 0) ∧
    odd_sqdiff_sub k (H - 1) (H - 1) = odd_sqdiff_00 k ∧
    even_w4_sub k (H - 1) (H - 1) = 4 * (K / 8) ^ 4 ∧
    (4 * K) ∣ odd_sqdiff_sub k (H - 1) (H - 1) ∧
    (8 * K) ∣ even_w4_sub k (H - 1) (H - 1) := by
  dsimp only
  let r : Nat := k - 2; let R : Nat := 2 ^ r; let H : Nat := 2 ^ (k - 3)
  let K : Int := (2 ^ (2 * k - 6) : Int)
  have hr : r ≥ 4 := by omega
  have hH_eq : 2 ^ (r - 1) = H := by rw [show r - 1 = k - 3 by omega]
  have hHge8 : H ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hK_eq : (H : Int) * (H : Int) = K := by
    dsimp only [H, K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64, ← Int.pow_add]; congr 1; omega
  have hHlt : H < R := by omega
  have h1lt : 1 < R := by omega
  have h2lt : 2 < R := by omega
  have h3lt : 3 < R := by omega
  have hH2lt : H + 2 < R := by omega
  have hH3lt : H + 3 < R := by omega
  have hHm1 : H - 1 = H ^^^ (R - 1) := (H_xor_R_sub_one k (by omega)).symm
  have h00 := Wmode_00_structure k hk; dsimp only at h00
  have h00m := Wmode_00_moments k hk; dsimp only at h00m
  -- First prove exact formulas on (H, H) -> transport to (H - 1, H - 1) via Wmode_comp_both!
  have hW_HH_dvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k H H sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    have hE := Wmode_HH_exact k bu bv (by omega) hbu hbv; dsimp only at hE
    rw [hK_eq] at hE
    rcases hK64 with ⟨q, hq⟩
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [hE.1]; split <;> split <;> exact Int.dvd_of_emod_eq_zero (by omega)
    · rw [hE.2.2.1]; split
      · exact Wmode_00_10_dvd16_all k _ _ (by omega) (xor_lt_two_pow hbu hH3lt) (xor_lt_two_pow hbv h2lt)
      · exact ⟨0, by omega⟩
    · rw [hE.2.2.2]; split
      · exact Wmode_00_10_dvd16_all k _ _ (by omega) (xor_lt_two_pow hbu h3lt) (xor_lt_two_pow hbv h3lt)
      · exact ⟨0, by omega⟩
    · rw [hE.2.1]; split <;> split <;> exact Int.dvd_of_emod_eq_zero (by omega)
  have hW_Hm1 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      Wmode k (H - 1) (H - 1) sig t bu bv =
        signBit ((H ^^^ (R - 1)) % 2 + H % 2) * Wmode k H H sig t (bu ^^^ 1) (bv ^^^ 1) := by
    intro sig t bu bv hsig _ _ _
    rw [hHm1]; exact Wmode_comp_both k H H sig t bu bv (by omega) hHlt hHlt hsig
  have hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k (H - 1) (H - 1) sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    rw [hW_Hm1 sig t bu bv hsig ht hbu hbv]
    exact int_dvd_mul_left _ (hW_HH_dvd16 sig t _ _ hsig ht (xor_lt_two_pow hbu h1lt) (xor_lt_two_pow hbv h1lt))
  -- Check isSurvG8 equivalence for (H, H) <-> (0, 0) on modes (0, 1) and (1, 0)!
  have hH_even : H % 2 = 0 := by
    have : H = 2 * 2 ^ (k - 4) := by
      show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have : k - 3 = (k - 4) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hHm1_odd : (H - 1) % 2 = 1 := by omega
  have hstruct : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      if (sig + t) % 2 = 1 ∧ isSurvG8 k (H - 1) (H - 1) sig t bu bv then
        (Wmode k (H - 1) (H - 1) sig t bu bv / 16) % 2 ≠ 0
      else if isSurvG8 k (H - 1) (H - 1) sig t bu bv then
        (32 : Int) ∣ Wmode k (H - 1) (H - 1) sig t bu bv
      else
        Wmode k (H - 1) (H - 1) sig t bu bv = 0 := by
    intro sig t bu bv hsig ht hbu hbv
    by_cases hS : isSurvG8 k (H - 1) (H - 1) sig t bu bv
    · rw [hW_Hm1 sig t bu bv hsig ht hbu hbv]
      have hE := Wmode_HH_exact k (bu ^^^ 1) (bv ^^^ 1) (by omega) (xor_lt_two_pow hbu h1lt) (xor_lt_two_pow hbv h1lt)
      dsimp only at hE; rw [hK_eq] at hE
      have hS_HH : isSurvG8 k H H sig t (bu ^^^ 1) (bv ^^^ 1) := by
        have h1 := (isSurvG8_comp_ap k H (H ^^^ (R - 1)) sig t bu bv (by omega) hHlt hsig ht).mp (by rw [← hHm1]; exact hS)
        have h2 := (isSurvG8_comp_aq k H H (1 - sig) t bu (bv ^^^ 1) (by omega) hHlt (by omega) ht).mp h1
        rwa [show 1 - (1 - sig) = sig by omega] at h2
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [show (0 + 0) % 2 = 1 ↔ False by decide, false_and, ↓reduceIte, hS]
        rw [hE.1]; rcases hK64 with ⟨q, hq⟩
        apply int_dvd_mul_left
        split <;> split <;> exact Int.dvd_of_emod_eq_zero (by omega)
      · simp only [show (0 + 1) % 2 = 1 by decide, hS, and_self, ↓reduceIte]
        rw [int_div16_signBit _ _ (hW_HH_dvd16 0 1 _ _ (by decide) (by decide) (xor_lt_two_pow hbu h1lt) (xor_lt_two_pow hbv h1lt))]
        intro hc; have hc' := (int_signBit_mod2_eq _ _).mp hc
        rw [hE.2.2.1] at hc'
        have hS0 : isSurvG8 k 0 0 1 0 ((bu ^^^ 1) ^^^ (H + 3)) ((bv ^^^ 1) ^^^ 2) ∧
            chi r (bu ^^^ 1) H * chi r (bv ^^^ 1) H = 1 := by
          unfold isSurvG8 at hS_HH ⊢; dsimp only at hS_HH ⊢
          rcases hS_HH with ⟨h1, h2, h3⟩
          rw [hH_even] at h1 h2
          simp only [Nat.add_zero, Nat.zero_mul, chi_zero_right, Int.mul_one] at h1 h2 h3 ⊢
          refine ⟨⟨?_, ?_, rfl⟩, h3⟩
          · rw [chi_xor_left, h1, ← hH_eq, chi_H_plus_3_R1 r (by omega)]; rfl
          · rw [chi_xor_left, h2, chi_2_R1 r (by omega)]; rfl
        dsimp only [r, H] at hS0 hc'
        rw [ite_eq_left hS0.2] at hc'
        have hodd0 := h00.1 _ _ (xor_lt_two_pow (xor_lt_two_pow hbu h1lt) hH3lt) (xor_lt_two_pow (xor_lt_two_pow hbv h1lt) h2lt)
        dsimp only [H] at hodd0
        simp only [hS0.1, ↓reduceIte] at hodd0; omega
      · simp only [show (1 + 0) % 2 = 1 by decide, hS, and_self, ↓reduceIte]
        rw [int_div16_signBit _ _ (hW_HH_dvd16 1 0 _ _ (by decide) (by decide) (xor_lt_two_pow hbu h1lt) (xor_lt_two_pow hbv h1lt))]
        intro hc; have hc' := (int_signBit_mod2_eq _ _).mp hc
        rw [hE.2.2.2] at hc'
        have hS0 : isSurvG8 k 0 0 1 0 ((bu ^^^ 1) ^^^ 3) ((bv ^^^ 1) ^^^ 3) ∧
            chi r (bu ^^^ 1) H * chi r (bv ^^^ 1) H = 1 := by
          unfold isSurvG8 at hS_HH ⊢; dsimp only at hS_HH ⊢
          rcases hS_HH with ⟨h1, h2, h3⟩
          rw [hH_even] at h1 h2
          simp only [Nat.add_zero, Nat.mul_zero, chi_zero_right, Int.mul_one] at h1 h2 h3 ⊢
          refine ⟨⟨?_, ?_, rfl⟩, h3⟩
          · rw [chi_xor_left, h1, chi_3_R1 r (by omega)]; rfl
          · rw [chi_xor_left, h2, chi_3_R1 r (by omega)]; rfl
        dsimp only [r, H] at hS0 hc'
        rw [ite_eq_left hS0.2] at hc'
        have hodd0 := h00.1 _ _ (xor_lt_two_pow (xor_lt_two_pow hbu h1lt) h3lt) (xor_lt_two_pow (xor_lt_two_pow hbv h1lt) h3lt)
        simp only [hS0.1, ↓reduceIte] at hodd0; omega
      · simp only [show (1 + 1) % 2 = 1 ↔ False by decide, false_and, ↓reduceIte, hS]
        rw [hE.2.1]; rcases hK64 with ⟨q, hq⟩
        apply int_dvd_mul_left
        split <;> split <;> exact Int.dvd_of_emod_eq_zero (by omega)
    · simp only [hS, and_false, ↓reduceIte]
      have hHm1_lt : H - 1 < 2 ^ (k - 2) := by change H - 1 < R; omega
      exact Wmode_eq_zero_of_not_isSurvG8 k (H - 1) (H - 1) sig t bu bv (by omega)
        hHm1_lt hHm1_lt ht hS
  -- Moments of (H - 1, H - 1) equal moments of (H, H) via comp_ap & comp_aq!
  have hodd_eq_HH : odd_sqdiff_sub k (H - 1) (H - 1) = odd_sqdiff_sub k H H := by
    have hd_comp : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
        (16 : Int) ∣ Wmode k H (H ^^^ (R - 1)) sig t bu bv := by
      intro sig t bu bv hsig ht hbu hbv
      rw [Wmode_comp_aq k H H sig t bu bv (by omega) hHlt hsig]
      exact int_dvd_mul_left _ (hW_HH_dvd16 (1 - sig) t _ _ (by omega) ht (xor_lt_two_pow hbu h1lt) hbv)
    rw [hHm1, odd_sqdiff_sub_comp_ap k H (H ^^^ (R - 1)) (by omega) hHlt hd_comp,
        odd_sqdiff_sub_swap, odd_sqdiff_sub_comp_ap k H H (by omega) hHlt hW_HH_dvd16, odd_sqdiff_sub_swap]
  have hev_eq_HH : even_w4_sub k (H - 1) (H - 1) = even_w4_sub k H H := by
    have hd_comp : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
        (16 : Int) ∣ Wmode k H (H ^^^ (R - 1)) sig t bu bv := by
      intro sig t bu bv hsig ht hbu hbv
      rw [Wmode_comp_aq k H H sig t bu bv (by omega) hHlt hsig]
      exact int_dvd_mul_left _ (hW_HH_dvd16 (1 - sig) t _ _ (by omega) ht (xor_lt_two_pow hbu h1lt) hbv)
    rw [hHm1, even_w4_sub_comp_ap k H (H ^^^ (R - 1)) (by omega) hHlt hd_comp,
        even_w4_sub_swap, even_w4_sub_comp_ap k H H (by omega) hHlt hW_HH_dvd16, even_w4_sub_swap]
  -- Evaluate odd_sqdiff_sub k H H = odd_sqdiff_00 k (exact partition of chi_H = ±1!)
  have hodd_HH : odd_sqdiff_sub k H H = odd_sqdiff_00 k := by
    unfold odd_sqdiff_sub odd_sqdiff_00
    simp only [sumInt]
    have h00_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 0 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 0 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).1; rw [hK_eq] at hE
        rw [hE]; rcases hK64 with ⟨q, hq⟩
        split <;> split
        · simp
        · simp [show (2 * K / 16) % 2 = 0 by rw [hq]; omega]
        · simp [show (-(2 * K) / 16) % 2 = 0 by rw [hq]; omega]
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h11_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 1 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 1 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).2.1; rw [hK_eq] at hE
        rw [hE]; rcases hK64 with ⟨q, hq⟩
        split <;> split
        · simp [show ((-(2 * K) - 2 * K) / 16) % 2 = 0 by rw [hq]; omega]
        · simp [show (-(2 * K) / 16) % 2 = 0 by rw [hq]; omega]
        · simp [show (-(2 * K) / 16) % 2 = 0 by rw [hq]; omega]
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    -- Reindex (0, 1) by (bu ^^^ (H + 3), bv ^^^ 2) -> gives chi_H = -1 half!
    have h01_half : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 0 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
        sumInt R (fun a => sumInt R (fun b =>
          if chi r a H * chi r b H = -1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_xor_reindex r (H + 3) hH3lt]
      apply sumInt_congr; intro a ha
      rw [← sumInt_xor_reindex r 2 h2lt]
      apply sumInt_congr; intro b hb
      dsimp only
      have hE := (Wmode_HH_exact k (a ^^^ (H + 3)) (b ^^^ 2) (by omega)
        (xor_lt_two_pow ha hH3lt) (xor_lt_two_pow hb h2lt)).2.2.1
      rw [xor_cancel_right, xor_cancel_right] at hE
      rw [hE]
      have hchi_flip : chi r (a ^^^ (H + 3)) H * chi r (b ^^^ 2) H = -(chi r a H * chi r b H) := by
        rw [chi_xor_left, chi_xor_left, ← hH_eq]
        have hc1 : chi r (2 ^ (r - 1) + 3) (2 ^ (r - 1)) = -1 := by
          rw [chi_comm, chi_pow2 r (r - 1) _ (by omega)]; unfold bit
          have h3' : 3 < 2 ^ (r - 1) := by omega
          have hdiv : (2 ^ (r - 1) + 3) / 2 ^ (r - 1) = 1 := by
            rw [Nat.add_comm, show 3 + 2 ^ (r - 1) = 3 + 2 ^ (r - 1) * 1 by omega, add_mul_pow_div h3']
          rw [hdiv]; rfl
        rw [hc1, chi_small_H r 2 (by omega) (by omega)]; grind
      rw [hchi_flip]
      have hs := h00.1 a b ha hb
      by_cases hcp : chi r a H * chi r b H = -1
      · have hneg1 : -(chi r a H * chi r b H) = 1 := by omega
        rw [hneg1]; simp only [hcp, true_and, ↓reduceIte]
        by_cases hS : isSurvG8 k 0 0 1 0 a b
        · simp only [hS, ↓reduceIte] at hs ⊢
          simp [show (Wmode k 0 0 1 0 a b / 16) % 2 ≠ 0 by omega]
        · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; simp
      · have hneq1 : ¬ (-(chi r a H * chi r b H) = 1) := by omega
        simp [hcp, hneq1]
    -- Reindex (1, 0) by (bu ^^^ 3, bv ^^^ 3) -> gives chi_H = +1 half!
    have h10_half : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 1 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
        sumInt R (fun a => sumInt R (fun b =>
          if chi r a H * chi r b H = 1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_xor_reindex r 3 h3lt]
      apply sumInt_congr; intro a ha
      rw [← sumInt_xor_reindex r 3 h3lt]
      apply sumInt_congr; intro b hb
      dsimp only
      have hE := (Wmode_HH_exact k (a ^^^ 3) (b ^^^ 3) (by omega)
        (xor_lt_two_pow ha h3lt) (xor_lt_two_pow hb h3lt)).2.2.2
      rw [xor_cancel_right, xor_cancel_right] at hE
      rw [hE]
      have hchi_keep : chi r (a ^^^ 3) H * chi r (b ^^^ 3) H = chi r a H * chi r b H := by
        rw [chi_xor_left, chi_xor_left, ← hH_eq, chi_small_H r 3 (by omega) (by omega)]; grind
      rw [hchi_keep]
      have hs := h00.1 a b ha hb
      by_cases hcp : chi r a H * chi r b H = 1
      · simp only [hcp, true_and, ↓reduceIte]
        by_cases hS : isSurvG8 k 0 0 1 0 a b
        · simp only [hS, ↓reduceIte] at hs ⊢
          simp [show (Wmode k 0 0 1 0 a b / 16) % 2 ≠ 0 by omega]
        · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; simp
      · simp [hcp]
    dsimp only [R] at h00_z h11_z h01_half h10_half
    rw [h00_z, h11_z, h01_half, h10_half]
    have hcomb : sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if chi r a H * chi r b H = -1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) +
        sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if chi r a H * chi r b H = 1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) =
        sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if isSurvG8 k 0 0 1 0 a b then ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_add]; apply sumInt_congr; intro a _
      rw [← sumInt_add]; apply sumInt_congr; intro b _
      have hcp : chi r a H * chi r b H = 1 ∨ chi r a H * chi r b H = -1 := by
        have h1 : chi r a H = 1 ∨ chi r a H = -1 := by unfold chi signBit; split <;> simp
        have h2 : chi r b H = 1 ∨ chi r b H = -1 := by unfold chi signBit; split <;> simp
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      rcases hcp with hcp | hcp <;> by_cases hS : isSurvG8 k 0 0 1 0 a b <;> simp [hcp, hS]
    simp only [Int.zero_add, Int.add_zero]
    dsimp only [r] at hcomb; exact hcomb
  -- Evaluate even_w4_sub k H H = 4 * (K / 8)^4!
  have hev_HH : even_w4_sub k H H = 4 * (K / 8) ^ 4 := by
    unfold even_w4_sub; simp only [sumInt]
    have h01_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 0 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 0 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).2.2.1
        rw [hE]; split
        · have hs := h00.1 _ _ (xor_lt_two_pow hbu hH3lt) (xor_lt_two_pow hbv h2lt)
          dsimp only [H] at hs ⊢
          by_cases hS : isSurvG8 k 0 0 1 0 (bu ^^^ (2 ^ (k - 3) + 3)) (bv ^^^ 2)
          · simp only [hS, ↓reduceIte] at hs; simp [show (Wmode k 0 0 1 0 (bu ^^^ (2 ^ (k - 3) + 3)) (bv ^^^ 2) / 16) % 2 ≠ 0 by omega]
          · simp only [hS, ↓reduceIte] at hs; rw [hs]; simp
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h10_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 1 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 1 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).2.2.2
        rw [hE]; split
        · have hs := h00.1 _ _ (xor_lt_two_pow hbu h3lt) (xor_lt_two_pow hbv h3lt)
          by_cases hS : isSurvG8 k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 3)
          · simp only [hS, ↓reduceIte] at hs; simp [show (Wmode k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 3) / 16) % 2 ≠ 0 by omega]
          · simp only [hS, ↓reduceIte] at hs; rw [hs]; simp
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h2spike : ∀ a1 b1 a2 b2, a1 < R → b1 < R → a2 < R → b2 < R → a1 ≠ a2 →
        sumInt R (fun bu => sumInt R (fun bv =>
          if (bu = a1 ∧ bv = b1) ∨ (bu = a2 ∧ bv = b2) then (K / 8) ^ 4 else 0)) = 2 * (K / 8) ^ 4 := by
      intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hne
      have hsp : ∀ bu, bu < R →
          sumInt R (fun bv => if (bu = a1 ∧ bv = b1) ∨ (bu = a2 ∧ bv = b2) then (K / 8) ^ 4 else 0) =
          (if bu = a1 then (K / 8) ^ 4 else 0) + (if bu = a2 then (K / 8) ^ 4 else 0) := by
        intro bu _
        by_cases h1 : bu = a1
        · have hne' : ¬ (a1 = a2) := hne
          simp only [h1, hne', true_and, false_and, or_false, ↓reduceIte, Int.add_zero]
          exact sumInt_single R b1 hb1 ((K / 8) ^ 4)
        · by_cases h2 : bu = a2
          · have hne'' : ¬ (a2 = a1) := Ne.symm hne
            simp only [h2, hne'', true_and, false_and, false_or, ↓reduceIte, Int.zero_add]
            exact sumInt_single R b2 hb2 ((K / 8) ^ 4)
          · simp only [h1, h2, false_and, or_self, ↓reduceIte, Int.add_zero]
            simpa using sumInt_const R 0
      rw [sumInt_congr hsp, sumInt_add, sumInt_single R a1 ha1 _, sumInt_single R a2 ha2 _]; omega
    have hneg4 : ∀ x : Int, (-x) ^ 4 = x ^ 4 := fun x => by
      have : (-x) ^ 4 = ((-x) * (-x)) * ((-x) * (-x)) := by simp [Int.pow_succ, Int.mul_assoc]
      have h2 : x ^ 4 = (x * x) * (x * x) := by simp [Int.pow_succ, Int.mul_assoc]
      rw [this, h2, Int.neg_mul_neg]
    have h00_s : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 2 * (K / 8) ^ 4 := by
      have hpt : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) =
          if (bu = 3 ∧ bv = 3) ∨ (bu = H + 2 ∧ bv = H + 2) then (K / 8) ^ 4 else 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).1; rw [hK_eq] at hE
        rw [hE]; rcases hK64 with ⟨q, hq⟩
        dsimp only [H]
        by_cases h1 : bu = 3 ∧ bv = 3 <;> by_cases h2 : bu = 2 ^ (k - 3) + 2 ∧ bv = 2 ^ (k - 3) + 2
        · omega
        · simp only [h2, ↓reduceIte, or_false]; simp only [h1, and_self, ↓reduceIte, Int.sub_zero]
          have hd : (2 * K) / 16 = K / 8 := by rw [hq]; omega
          have he : (K / 8) % 2 = 0 := by rw [hq]; omega
          rw [hd, he]; simp
        · simp only [h1, ↓reduceIte, false_or]; simp only [h2, and_self, ↓reduceIte, Int.zero_sub]
          have hd : (-(2 * K)) / 16 = -(K / 8) := by rw [hq]; omega
          have he : (-(K / 8)) % 2 = 0 := by rw [hq]; omega
          rw [hd, he, hneg4]; simp
        · simp [h1, h2]
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
      exact h2spike 3 3 (H + 2) (H + 2) h3lt h3lt hH2lt hH2lt (by omega)
    have h11_s : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k H H 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 2 * (K / 8) ^ 4 := by
      have hpt : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k H H 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) =
          if (bu = H + 3 ∧ bv = 2) ∨ (bu = 2 ∧ bv = H + 3) then (K / 8) ^ 4 else 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_HH_exact k bu bv (by omega) hbu hbv).2.1; rw [hK_eq] at hE
        rw [hE]; rcases hK64 with ⟨q, hq⟩
        dsimp only [H]
        by_cases h1 : bu = 2 ^ (k - 3) + 3 ∧ bv = 2 <;> by_cases h2 : bu = 2 ∧ bv = 2 ^ (k - 3) + 3
        · omega
        · simp only [h2, ↓reduceIte, or_false]; simp only [h1, and_self, ↓reduceIte, Int.sub_zero]
          have hd : (-(2 * K)) / 16 = -(K / 8) := by rw [hq]; omega
          have he : (-(K / 8)) % 2 = 0 := by rw [hq]; omega
          rw [hd, he, hneg4]; simp
        · simp only [h1, ↓reduceIte, false_or]; simp only [h2, and_self, ↓reduceIte, Int.neg_zero, Int.zero_sub]
          have hd : (-(2 * K)) / 16 = -(K / 8) := by rw [hq]; omega
          have he : (-(K / 8)) % 2 = 0 := by rw [hq]; omega
          rw [hd, he, hneg4]; simp
        · simp [h1, h2]
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
      exact h2spike (H + 3) 2 2 (H + 3) hH3lt h2lt h2lt hH3lt (by omega)
    dsimp only [R] at h01_z h10_z h00_s h11_s
    rw [h00_s, h01_z, h10_z, h11_s]; omega
  have hev_dvd : (8 * K) ∣ (4 * (K / 8) ^ 4) := by
    rcases hK64 with ⟨q, hq⟩
    have hd : K / 8 = 8 * q := by rw [hq]; omega
    rw [hd, hq]
    refine ⟨32 * q ^ 3, ?_⟩
    simp only [Int.pow_succ, Int.pow_zero]; grind
  refine ⟨hdvd, hstruct, ?_, ?_, ?_, ?_⟩
  · rw [hodd_eq_HH, hodd_HH]
  · rw [hev_eq_HH, hev_HH]
  · rw [hodd_eq_HH, hodd_HH]; exact h00.2
  · rw [hev_eq_HH, hev_HH]; exact hev_dvd

/-- Helper: for all `m ≥ 6`, `K_m = 2^(2m - 6)` divides `∑_{a, b < 2^(m-2)} (Wmode m 0 0 1 0 a b / 16)^4`! -/
theorem Wmode_00_10_w4_dvd_K (m : Nat) (hm : m ≥ 6) :
    let R := 2 ^ (m - 2)
    let K : Int := (2 : Int) ^ (2 * m - 6)
    K ∣ sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 4)) := by
  dsimp only
  let R : Nat := 2 ^ (m - 2); let K : Int := (2 : Int) ^ (2 * m - 6)
  have hR_eq : (R : Int) * (R : Int) = 4 * K := by
    dsimp only [R, K]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    refine ⟨(2 : Int) ^ (2 * m - 12), ?_⟩
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64, ← Int.pow_add]; congr 1; omega
  have h00 := Wmode_00_structure m hm; dsimp only at h00
  have hparseval : sumInt R (fun a => sumInt R (fun b => Wmode m 0 0 1 0 a b ^ 2)) = (4 * K) * (4 * K) := by
    have hsq : ∀ a b, Wmode m 0 0 1 0 a b ^ 2 = Wmode m 0 0 1 0 a b * Wmode m 0 0 1 0 a b := fun a b => by
      simp [Int.pow_succ]
    rw [sumInt_congr (fun a _ => sumInt_congr (fun b _ => hsq a b))]
    unfold Wmode; rw [sum_wht2D_sq]
    have hF1 : sumInt R (fun u => sumInt R (fun v => Fmode m 0 0 1 0 u v * Fmode m 0 0 1 0 u v)) = 4 * K := by
      have h1 : ∀ u v, Fmode m 0 0 1 0 u v * Fmode m 0 0 1 0 u v = 1 := fun u v => by
        rw [Fmode_00_10_eq_signBit]; exact signBit_sq _
      rw [sumInt_congr (fun u _ => sumInt_congr (fun v _ => h1 u v))]
      rw [sumInt_congr (fun _ _ => by simpa using sumInt_const R 1), sumInt_const]
      exact hR_eq
    have hpow2 : (2 : Int) ^ (2 * (m - 2)) = 4 * K := by
      dsimp only [K]; have h4 : (4 : Int) = 2 ^ 2 := rfl
      rw [h4, ← Int.pow_add]; congr 1; omega
    rw [hpow2, hF1]
  have hw2_sum : 256 * sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 2)) = (4 * K) * (4 * K) := by
    rw [← sumInt_mul_left]
    have hstep : sumInt R (fun a => 256 * sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 2)) =
        sumInt R (fun a => sumInt R (fun b => Wmode m 0 0 1 0 a b ^ 2)) := by
      apply sumInt_congr; intro a ha; rw [← sumInt_mul_left]; apply sumInt_congr; intro b hb
      rcases Wmode_00_10_dvd16_all m a b (by omega) ha hb with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]; simp [Int.pow_succ]; grind
    rw [hstep, hparseval]
  have hR_ge4 : R ≥ 4 := by
    have : 2 ^ 4 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hRev : R = 2 * 2 ^ (m - 3) := by
    show 2 ^ (m - 2) = 2 * 2 ^ (m - 3)
    have h : m - 2 = (m - 3) + 1 := by omega
    conv => lhs; rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hcnt : sumInt R (fun a => sumInt R (fun b =>
      if isSurvG8 m 0 0 1 0 a b then (1 : Int) else 0)) = K := by
    have hchi_cnt : sumInt R (fun a => if chi (m - 2) a (R - 1) = 1 then (1 : Int) else 0) = (R : Int) / 2 := by
      have hsum : sumInt R (fun a => chi (m - 2) a (R - 1)) = 0 := by
        have hR1 : R - 1 < R := by omega
        have hne : R - 1 ≠ 0 := by omega
        have := sumInt_chi_orthog (m - 2) (R - 1) hR1
        simp [hne] at this; exact this
      have h2 : 2 * sumInt R (fun a => if chi (m - 2) a (R - 1) = 1 then (1 : Int) else 0) =
          sumInt R (fun _ => (1 : Int)) + sumInt R (fun a => chi (m - 2) a (R - 1)) := by
        rw [← sumInt_mul_left, ← sumInt_add]; apply sumInt_congr; intro a _
        have h1 : chi (m - 2) a (R - 1) = 1 ∨ chi (m - 2) a (R - 1) = -1 := by unfold chi signBit; split <;> simp
        rcases h1 with h1 | h1 <;> simp [h1]
      rw [hsum, sumInt_const] at h2
      rw [hRev] at h2 ⊢; push_cast at h2 ⊢; omega
    have hfact : sumInt R (fun a => sumInt R (fun b =>
        if isSurvG8 m 0 0 1 0 a b then (1 : Int) else 0)) =
        (sumInt R (fun a => if chi (m - 2) a (R - 1) = 1 then (1 : Int) else 0)) *
        (sumInt R (fun b => if chi (m - 2) b (R - 1) = 1 then (1 : Int) else 0)) := by
      rw [← sumInt_mul_right]; apply sumInt_congr; intro a _
      rw [← sumInt_mul_left]; apply sumInt_congr; intro b _
      have hS_iff : isSurvG8 m 0 0 1 0 a b ↔ chi (m - 2) a (R - 1) = 1 ∧ chi (m - 2) b (R - 1) = 1 := by
        unfold isSurvG8; dsimp only [R]
        simp only [Nat.zero_mod, Nat.add_zero, Nat.mul_zero, chi_zero_right, Int.mul_one, signBit, ↓reduceIte, and_true]
      by_cases ha : chi (m - 2) a (R - 1) = 1 <;> by_cases hb : chi (m - 2) b (R - 1) = 1
      · have hS : isSurvG8 m 0 0 1 0 a b := hS_iff.mpr ⟨ha, hb⟩
        simp [hS, ha, hb]
      · have hS : ¬ isSurvG8 m 0 0 1 0 a b := fun hc => hb (hS_iff.mp hc).2
        simp [hS, ha, hb]
      · have hS : ¬ isSurvG8 m 0 0 1 0 a b := fun hc => ha (hS_iff.mp hc).1
        simp [hS, ha, hb]
      · have hS : ¬ isSurvG8 m 0 0 1 0 a b := fun hc => ha (hS_iff.mp hc).1
        simp [hS, ha, hb]
    rw [hfact, hchi_cnt]
    have hhalf : (R : Int) / 2 = ((2 ^ (m - 3) : Nat) : Int) := by rw [hRev]; push_cast; omega
    have hR2 : (R : Int) = 2 * ((2 ^ (m - 3) : Nat) : Int) := by rw [hRev]; push_cast; rfl
    rw [hhalf]
    have hsq : ((2 ^ (m - 3) : Nat) : Int) * ((2 ^ (m - 3) : Nat) : Int) * 4 = (R : Int) * (R : Int) := by
      rw [hR2]; grind
    omega
  have hsplit : sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 4)) + K =
      2 * sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 2)) + odd_sqdiff_00 m := by
    unfold odd_sqdiff_00; rw [← hcnt]
    rw [← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro a ha
    rw [← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro b hb
    have hs := h00.1 a b ha hb
    by_cases hS : isSurvG8 m 0 0 1 0 a b
    · simp only [hS, ↓reduceIte]
      have hpow4 : ∀ w : Int, w ^ 4 = (w ^ 2 - 1) ^ 2 + 2 * w ^ 2 - 1 := fun w => by
        simp only [Int.pow_succ, Int.pow_zero]; grind
      have := hpow4 (Wmode m 0 0 1 0 a b / 16); omega
    · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; simp
  rcases hK64 with ⟨qK, hqK⟩
  have h1 : K ∣ (2 * sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 2))) := by
    have hw : sumInt R (fun a => sumInt R (fun b => (Wmode m 0 0 1 0 a b / 16) ^ 2)) = K * (4 * qK) := by
      rw [hqK] at hw2_sum ⊢; grind
    rw [hw]; exact ⟨8 * qK, by grind⟩
  have h2 : K ∣ odd_sqdiff_00 m := by
    rcases h00.2 with ⟨q, hq⟩; exact ⟨4 * q, by dsimp only [K]; grind⟩
  rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
  exact ⟨q1 + q2 - 1, by grind⟩

/-- **COMPLETE FAMILY 2B `(0, H - 1)` STRUCTURE & MOMENTS (`ALL k ≥ 6`)**:
    1. `dom = 0` on ALL of `[0, R)^2`: modes `(0, 0)` & `(1, 1)` are odd on `isSurvG8`, `0` elsewhere;
       modes `(0, 1)` & `(1, 0)` are multiples of `32`!
    2. **EXACT ODD MOMENT**: `odd_sqdiff_sub k 0 (H - 1) = odd_sqdiff_00 k`, divisible by `4 * K`!
    3. **EXACT EVEN MOMENT**: for `k ≥ 7`, `4 * K ∣ even_w4_sub k 0 (H - 1)` (in fact `8 * K ∣ even_w4_sub`!)! -/
theorem Wmode_0_Hm1_structure (k : Nat) (hk : k ≥ 6) :
    let R := 2 ^ (k - 2); let H := 2 ^ (k - 3); let K : Int := (2 ^ (2 * k - 6) : Int)
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k 0 (H - 1) sig t bu bv) ∧
    (∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      if (sig + t) % 2 = 0 ∧ isSurvG8 k 0 (H - 1) sig t bu bv then
        (Wmode k 0 (H - 1) sig t bu bv / 16) % 2 ≠ 0
      else if isSurvG8 k 0 (H - 1) sig t bu bv then
        (32 : Int) ∣ Wmode k 0 (H - 1) sig t bu bv
      else
        Wmode k 0 (H - 1) sig t bu bv = 0) ∧
    odd_sqdiff_sub k 0 (H - 1) = odd_sqdiff_00 k ∧
    (4 * K) ∣ odd_sqdiff_sub k 0 (H - 1) ∧
    (k ≥ 7 → (4 * K) ∣ even_w4_sub k 0 (H - 1)) := by
  dsimp only
  let r : Nat := k - 2; let R : Nat := 2 ^ r; let H : Nat := 2 ^ (k - 3)
  let K : Int := (2 ^ (2 * k - 6) : Int)
  have hr : r ≥ 4 := by omega
  have hH_eq : 2 ^ (r - 1) = H := by rw [show r - 1 = k - 3 by omega]
  have hHge8 : H ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hK_eq : (H : Int) * (H : Int) = K := by
    dsimp only [H, K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64, ← Int.pow_add]; congr 1; omega
  have hHlt : H < R := by omega
  have h1lt : 1 < R := by omega
  have h2lt : 2 < R := by omega
  have h3lt : 3 < R := by omega
  have hHm1 : H - 1 = H ^^^ (R - 1) := (H_xor_R_sub_one k (by omega)).symm
  have h00 := Wmode_00_structure k hk; dsimp only at h00
  have hW_0H_dvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k 0 H sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    have hE := Wmode_0H_exact k bu bv (by omega) hbu hbv; dsimp only at hE; rw [hK_eq] at hE
    rcases hK64 with ⟨q, hq⟩
    have hprev16 : ∀ a b, a < H → b < H → (16 : Int) ∣ Wmode (k - 1) 0 0 1 0 a b := fun a b ha hb =>
      Wmode_00_10_dvd16_all (k - 1) a b (by omega) (by rw [show k - 1 - 2 = k - 3 by omega]; exact ha)
        (by rw [show k - 1 - 2 = k - 3 by omega]; exact hb)
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [hE.2.2.1]
      have h1 : (16 : Int) ∣ (if bu = 3 ∧ bv = 0 then 2 * K else 0) := by
        split <;> exact Int.dvd_of_emod_eq_zero (by omega)
      have h2 : (16 : Int) ∣ (if bu / H = 1 ∧ bv / H = 0 then 2 * Wmode (k - 1) 0 0 1 0 (bu % H ^^^ 2) (bv % H) else 0) := by
        split
        · exact int_dvd_mul_left 2 (hprev16 _ _ (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))
            (Nat.mod_lt bv (Nat.two_pow_pos _)))
        · exact ⟨0, by omega⟩
      exact Int.dvd_add h1 h2
    · rw [hE.1]; split
      · exact Wmode_00_10_dvd16_all k _ _ (by omega) (xor_lt_two_pow hbu h2lt) (xor_lt_two_pow hbv hHlt)
      · exact ⟨0, by omega⟩
    · rw [hE.2.1]; split
      · exact Wmode_00_10_dvd16_all k _ _ (by omega) (xor_lt_two_pow hbu h3lt) hbv
      · exact ⟨0, by omega⟩
    · rw [hE.2.2.2]
      have h1 : (16 : Int) ∣ (-(if bu = 2 ∧ bv = H then 2 * K else 0)) := by
        split <;> exact Int.dvd_of_emod_eq_zero (by omega)
      have h2 : (16 : Int) ∣ (if bu / H = 1 ∧ bv / H = 1 then 2 * Wmode (k - 1) 0 0 1 0 (bu % H ^^^ 3) (bv % H) else 0) := by
        split
        · exact int_dvd_mul_left 2 (hprev16 _ _ (xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))
            (Nat.mod_lt bv (Nat.two_pow_pos _)))
        · exact ⟨0, by omega⟩
      exact Int.dvd_add h1 h2
  have hW_0Hm1 : ∀ sig t bu bv, sig < 2 →
      Wmode k 0 (H - 1) sig t bu bv = Wmode k 0 H (1 - sig) t (bu ^^^ 1) bv := by
    intro sig t bu bv hsig
    rw [hHm1, Wmode_comp_aq k 0 H sig t bu bv (by omega) hHlt hsig]; simp [signBit]
  have hdvd : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      (16 : Int) ∣ Wmode k 0 (H - 1) sig t bu bv := by
    intro sig t bu bv hsig ht hbu hbv
    rw [hW_0Hm1 sig t bu bv hsig]
    exact hW_0H_dvd16 (1 - sig) t _ _ (by omega) ht (xor_lt_two_pow hbu h1lt) hbv
  have hH_even : H % 2 = 0 := by
    have : H = 2 * 2 ^ (k - 4) := by
      show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have : k - 3 = (k - 4) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hstruct : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R →
      if (sig + t) % 2 = 0 ∧ isSurvG8 k 0 (H - 1) sig t bu bv then
        (Wmode k 0 (H - 1) sig t bu bv / 16) % 2 ≠ 0
      else if isSurvG8 k 0 (H - 1) sig t bu bv then
        (32 : Int) ∣ Wmode k 0 (H - 1) sig t bu bv
      else
        Wmode k 0 (H - 1) sig t bu bv = 0 := by
    intro sig t bu bv hsig ht hbu hbv
    by_cases hS : isSurvG8 k 0 (H - 1) sig t bu bv
    · rw [hW_0Hm1 sig t bu bv hsig]
      have hE := Wmode_0H_exact k (bu ^^^ 1) bv (by omega) (xor_lt_two_pow hbu h1lt) hbv
      dsimp only at hE; rw [hK_eq] at hE
      have hS_0H : isSurvG8 k 0 H (1 - sig) t (bu ^^^ 1) bv :=
        (isSurvG8_comp_aq k 0 H sig t bu bv (by omega) hHlt hsig ht).mp (by rw [← hHm1]; exact hS)
      have hprev16 : ∀ a b, a < H → b < H → (16 : Int) ∣ Wmode (k - 1) 0 0 1 0 a b := fun a b ha hb =>
        Wmode_00_10_dvd16_all (k - 1) a b (by omega) (by rw [show k - 1 - 2 = k - 3 by omega]; exact ha)
          (by rw [show k - 1 - 2 = k - 3 by omega]; exact hb)
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [show (0 + 0) % 2 = 0 by decide, hS, and_self, ↓reduceIte, show 1 - 0 = 1 by rfl]
        rw [hE.2.1]
        have hS0 : isSurvG8 k 0 0 1 0 ((bu ^^^ 1) ^^^ 3) bv ∧ chi r bv H = 1 := by
          unfold isSurvG8 at hS_0H ⊢; dsimp only at hS_0H ⊢
          rcases hS_0H with ⟨h1, h2, h3⟩
          rw [hH_even] at h1
          simp only [Nat.add_zero, Nat.mul_zero, chi_zero_right, Int.one_mul] at h1 h2 h3 ⊢
          refine ⟨⟨?_, h2, rfl⟩, h3⟩
          rw [chi_xor_left, h1, chi_3_R1 r (by omega)]; rfl
        dsimp only [r, H] at hS0 ⊢
        rw [ite_eq_left hS0.2]
        have hodd0 := h00.1 _ _ (xor_lt_two_pow (xor_lt_two_pow hbu h1lt) h3lt) hbv
        simp only [hS0.1, ↓reduceIte] at hodd0; omega
      · simp only [show (0 + 1) % 2 = 0 ↔ False by decide, false_and, ↓reduceIte, hS, show 1 - 0 = 1 by rfl]
        rw [hE.2.2.2]; rcases hK64 with ⟨q, hq⟩
        have h1 : (32 : Int) ∣ (-(if bu ^^^ 1 = 2 ∧ bv = H then 2 * K else 0)) := by
          split <;> exact Int.dvd_of_emod_eq_zero (by omega)
        have h2 : (32 : Int) ∣ (if (bu ^^^ 1) / H = 1 ∧ bv / H = 1 then
            2 * Wmode (k - 1) 0 0 1 0 ((bu ^^^ 1) % H ^^^ 3) (bv % H) else 0) := by
          split
          · have hlt3 : 3 < H := by omega
            have hmod_lt : (bu ^^^ 1) % H < H := Nat.mod_lt _ (Nat.two_pow_pos _)
            rcases hprev16 _ _ (xor_lt_two_pow hmod_lt hlt3)
              (Nat.mod_lt bv (Nat.two_pow_pos _)) with ⟨q0, hq0⟩
            rw [hq0]; exact ⟨q0, by omega⟩
          · exact ⟨0, by omega⟩
        exact Int.dvd_add h1 h2
      · simp only [show (1 + 0) % 2 = 0 ↔ False by decide, false_and, ↓reduceIte, hS, show 1 - 1 = 0 by rfl]
        rw [hE.2.2.1]; rcases hK64 with ⟨q, hq⟩
        have h1 : (32 : Int) ∣ (if bu ^^^ 1 = 3 ∧ bv = 0 then 2 * K else 0) := by
          split <;> exact Int.dvd_of_emod_eq_zero (by omega)
        have h2 : (32 : Int) ∣ (if (bu ^^^ 1) / H = 1 ∧ bv / H = 0 then
            2 * Wmode (k - 1) 0 0 1 0 ((bu ^^^ 1) % H ^^^ 2) (bv % H) else 0) := by
          split
          · have hlt2 : 2 < H := by omega
            have hmod_lt : (bu ^^^ 1) % H < H := Nat.mod_lt _ (Nat.two_pow_pos _)
            rcases hprev16 _ _ (xor_lt_two_pow hmod_lt hlt2)
              (Nat.mod_lt bv (Nat.two_pow_pos _)) with ⟨q0, hq0⟩
            rw [hq0]; exact ⟨q0, by omega⟩
          · exact ⟨0, by omega⟩
        exact Int.dvd_add h1 h2
      · simp only [show (1 + 1) % 2 = 0 by decide, hS, and_self, ↓reduceIte, show 1 - 1 = 0 by rfl]
        rw [hE.1]
        have hS0 : isSurvG8 k 0 0 1 0 ((bu ^^^ 1) ^^^ 2) (bv ^^^ H) ∧ chi r bv H = 1 := by
          unfold isSurvG8 at hS_0H ⊢; dsimp only at hS_0H ⊢
          rcases hS_0H with ⟨h1, h2, h3⟩
          rw [hH_even] at h1
          simp only [Nat.add_zero, chi_zero_right, Int.one_mul] at h1 h2 h3 ⊢
          refine ⟨⟨?_, ?_, rfl⟩, h3⟩
          · rw [chi_xor_left, h1, chi_2_R1 r (by omega)]; rfl
          · rw [chi_xor_left, h2, ← hH_eq, chi_H_R1 r (by omega)]; rfl
        dsimp only [r, H] at hS0 ⊢
        rw [ite_eq_left hS0.2]
        have hodd0 := h00.1 _ _ (xor_lt_two_pow (xor_lt_two_pow hbu h1lt) h2lt) (xor_lt_two_pow hbv hHlt)
        dsimp only [H] at hodd0
        simp only [hS0.1, ↓reduceIte] at hodd0; omega
    · simp only [hS, and_false, ↓reduceIte]
      have hHm1_lt : H - 1 < 2 ^ (k - 2) := by change H - 1 < R; omega
      exact Wmode_eq_zero_of_not_isSurvG8 k 0 (H - 1) sig t bu bv (by omega)
        (Nat.two_pow_pos _) hHm1_lt ht hS
  -- Moments of (0, H - 1) equal moments of (0, H) via comp_aq!
  have hodd_eq_0H : odd_sqdiff_sub k 0 (H - 1) = odd_sqdiff_sub k 0 H := by
    rw [hHm1, odd_sqdiff_sub_swap, odd_sqdiff_sub_comp_ap k H 0 (by omega) hHlt
        (fun sig t bu bv hsig ht hbu hbv => by rw [Wmode_swap]; exact hW_0H_dvd16 sig t bv bu hsig ht hbv hbu),
        odd_sqdiff_sub_swap]
  have hev_eq_0H : even_w4_sub k 0 (H - 1) = even_w4_sub k 0 H := by
    rw [hHm1, even_w4_sub_swap, even_w4_sub_comp_ap k H 0 (by omega) hHlt
        (fun sig t bu bv hsig ht hbu hbv => by rw [Wmode_swap]; exact hW_0H_dvd16 sig t bv bu hsig ht hbv hbu),
        even_w4_sub_swap]
  have hodd_0H : odd_sqdiff_sub k 0 H = odd_sqdiff_00 k := by
    unfold odd_sqdiff_sub odd_sqdiff_00; simp only [sumInt]
    have h00_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 0 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 H 0 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have h32 : (32 : Int) ∣ Wmode k 0 H 0 0 bu bv := by
          have hE := (Wmode_0H_exact k bu bv (by omega) hbu hbv).2.2.1; rw [hK_eq] at hE
          rw [hE]; rcases hK64 with ⟨q, hq⟩
          have h1 : (32 : Int) ∣ (if bu = 3 ∧ bv = 0 then 2 * K else 0) := by
            split <;> exact Int.dvd_of_emod_eq_zero (by omega)
          have h2 : (32 : Int) ∣ (if bu / H = 1 ∧ bv / H = 0 then
              2 * Wmode (k - 1) 0 0 1 0 (bu % H ^^^ 2) (bv % H) else 0) := by
            split
            · rcases Wmode_00_10_dvd16_all (k - 1) (bu % H ^^^ 2) (bv % H) (by omega)
                (by rw [show k - 1 - 2 = k - 3 by omega]; exact xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))
                (by rw [show k - 1 - 2 = k - 3 by omega]; exact Nat.mod_lt bv (Nat.two_pow_pos _)) with ⟨q0, hq0⟩
              rw [hq0]; exact ⟨q0, by omega⟩
            · exact ⟨0, by omega⟩
          exact Int.dvd_add h1 h2
        rcases h32 with ⟨q, hq⟩; rw [hq]; simp [show (32 * q / 16) % 2 = 0 by omega]
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h11_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 1 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 H 1 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have h32 : (32 : Int) ∣ Wmode k 0 H 1 1 bu bv := by
          have hE := (Wmode_0H_exact k bu bv (by omega) hbu hbv).2.2.2; rw [hK_eq] at hE
          rw [hE]; rcases hK64 with ⟨q, hq⟩
          have h1 : (32 : Int) ∣ (-(if bu = 2 ∧ bv = H then 2 * K else 0)) := by
            split <;> exact Int.dvd_of_emod_eq_zero (by omega)
          have h2 : (32 : Int) ∣ (if bu / H = 1 ∧ bv / H = 1 then
              2 * Wmode (k - 1) 0 0 1 0 (bu % H ^^^ 3) (bv % H) else 0) := by
            split
            · rcases Wmode_00_10_dvd16_all (k - 1) (bu % H ^^^ 3) (bv % H) (by omega)
                (by rw [show k - 1 - 2 = k - 3 by omega]; exact xor_lt_two_pow (Nat.mod_lt bu (Nat.two_pow_pos _)) (by omega))
                (by rw [show k - 1 - 2 = k - 3 by omega]; exact Nat.mod_lt bv (Nat.two_pow_pos _)) with ⟨q0, hq0⟩
              rw [hq0]; exact ⟨q0, by omega⟩
            · exact ⟨0, by omega⟩
          exact Int.dvd_add h1 h2
        rcases h32 with ⟨q, hq⟩; rw [hq]; simp [show (32 * q / 16) % 2 = 0 by omega]
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h01_half : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 0 1 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
        sumInt R (fun a => sumInt R (fun b =>
          if chi r b H = -1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_xor_reindex r 2 h2lt]; apply sumInt_congr; intro a ha
      rw [← sumInt_xor_reindex r H hHlt]; apply sumInt_congr; intro b hb
      dsimp only
      have hE := (Wmode_0H_exact k (a ^^^ 2) (b ^^^ H) (by omega)
        (xor_lt_two_pow ha h2lt) (xor_lt_two_pow hb hHlt)).1
      rw [xor_cancel_right, xor_cancel_right] at hE; rw [hE]
      have hflip : chi r (b ^^^ H) H = -chi r b H := by
        rw [chi_xor_left, ← hH_eq, chi_pow2 r (r - 1) (2 ^ (r - 1)) (by omega)]
        unfold bit; rw [Nat.div_self (Nat.two_pow_pos _)]; simp [signBit]
      rw [hflip]
      have hs := h00.1 a b ha hb
      dsimp only [r, H]
      by_cases hcv : chi (k - 2) b (2 ^ (k - 3)) = -1
      · have hneg1 : -chi (k - 2) b (2 ^ (k - 3)) = 1 := by omega
        rw [hneg1]; simp only [hcv, true_and, ↓reduceIte]
        by_cases hS : isSurvG8 k 0 0 1 0 a b
        · simp only [hS, ↓reduceIte] at hs ⊢; simp [show (Wmode k 0 0 1 0 a b / 16) % 2 ≠ 0 by omega]
        · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; simp
      · have hneq1 : ¬ (-chi (k - 2) b (2 ^ (k - 3)) = 1) := by omega
        simp [hcv, hneq1]
    have h10_half : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 1 0 bu bv / 16; if w % 2 ≠ 0 then (w ^ 2 - 1) ^ 2 else 0)) =
        sumInt R (fun a => sumInt R (fun b =>
          if chi r b H = 1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_xor_reindex r 3 h3lt]; apply sumInt_congr; intro a ha
      apply sumInt_congr; intro b hb; dsimp only
      have hE := (Wmode_0H_exact k (a ^^^ 3) b (by omega) (xor_lt_two_pow ha h3lt) hb).2.1
      rw [xor_cancel_right] at hE; rw [hE]
      have hs := h00.1 a b ha hb
      dsimp only [r, H]
      by_cases hcv : chi (k - 2) b (2 ^ (k - 3)) = 1
      · simp only [hcv, true_and, ↓reduceIte]
        by_cases hS : isSurvG8 k 0 0 1 0 a b
        · simp only [hS, ↓reduceIte] at hs ⊢; simp [show (Wmode k 0 0 1 0 a b / 16) % 2 ≠ 0 by omega]
        · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; simp
      · simp [hcv]
    dsimp only [R] at h00_z h11_z h01_half h10_half
    rw [h00_z, h11_z, h01_half, h10_half]
    have hcomb : sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if chi r b H = -1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) +
        sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if chi r b H = 1 ∧ isSurvG8 k 0 0 1 0 a b then
            ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) =
        sumInt (2 ^ r) (fun a => sumInt (2 ^ r) (fun b =>
          if isSurvG8 k 0 0 1 0 a b then ((Wmode k 0 0 1 0 a b / 16) ^ 2 - 1) ^ 2 else 0)) := by
      rw [← sumInt_add]; apply sumInt_congr; intro a _
      rw [← sumInt_add]; apply sumInt_congr; intro b _
      have hcv : chi r b H = 1 ∨ chi r b H = -1 := by unfold chi signBit; split <;> simp
      rcases hcv with hcv | hcv <;> by_cases hS : isSurvG8 k 0 0 1 0 a b <;> simp [hcv, hS]
    simp only [Int.zero_add, Int.add_zero]
    dsimp only [r] at hcomb; exact hcomb
  -- Prove 4*K ∣ even_w4_sub k 0 H for k ≥ 7!
  have hev_0H_dvd : k ≥ 7 → (4 * K) ∣ even_w4_sub k 0 H := by
    intro hk7
    have hR2H' : 2 ^ (k - 2) = 2 * H := hR2H
    unfold even_w4_sub; simp only [sumInt]
    have h01_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 0 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 H 0 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_0H_exact k bu bv (by omega) hbu hbv).1; rw [hE]
        split
        · have hs := h00.1 _ _ (xor_lt_two_pow hbu h2lt) (xor_lt_two_pow hbv hHlt)
          dsimp only [H] at hs ⊢
          by_cases hS : isSurvG8 k 0 0 1 0 (bu ^^^ 2) (bv ^^^ 2 ^ (k - 3))
          · simp only [hS, ↓reduceIte] at hs; simp [show (Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ 2 ^ (k - 3)) / 16) % 2 ≠ 0 by omega]
          · simp only [hS, ↓reduceIte] at hs; rw [hs]; simp
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    have h10_z : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 1 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
      have h0 : ∀ bu bv, bu < R → bv < R →
          (let w := Wmode k 0 H 1 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
        intro bu bv hbu hbv; dsimp only
        have hE := (Wmode_0H_exact k bu bv (by omega) hbu hbv).2.1; rw [hE]
        split
        · have hs := h00.1 _ _ (xor_lt_two_pow hbu h3lt) hbv
          by_cases hS : isSurvG8 k 0 0 1 0 (bu ^^^ 3) bv
          · simp only [hS, ↓reduceIte] at hs; simp [show (Wmode k 0 0 1 0 (bu ^^^ 3) bv / 16) % 2 ≠ 0 by omega]
          · simp only [hS, ↓reduceIte] at hs; rw [hs]; simp
        · simp
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => h0 bu bv hbu hbv)),
          sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]
      simpa using sumInt_const R 0
    let Sprev : Int := sumInt H (fun a => sumInt H (fun b => (Wmode (k - 1) 0 0 1 0 a b / 16) ^ 4))
    have hSprev_dvd : (K / 4) ∣ Sprev := by
      have hd := Wmode_00_10_w4_dvd_K (k - 1) (by omega); dsimp only at hd
      have hkm2 : k - 1 - 2 = k - 3 := by omega
      have hKp : (2 : Int) ^ (2 * (k - 1) - 6) = K / 4 := by
        dsimp only [K]
        have h4 : (2 : Int) ^ (2 * k - 6) = 4 * (2 : Int) ^ (2 * (k - 1) - 6) := by
          have : (4 : Int) = 2 ^ 2 := rfl; rw [this, ← Int.pow_add]; congr 1; omega
        rw [h4]; omega
      rw [hkm2, hKp] at hd; exact hd
    have h00_s : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) =
        (K / 8) ^ 4 + 16 * Sprev := by
      rw [hR2H, sumInt_double, sumInt_add]
      have hlo : sumInt H (fun bu => sumInt R (fun bv =>
          let w := Wmode k 0 H 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = (K / 8) ^ 4 := by
        have hpt : ∀ bu bv, bu < H → bv < R →
            (let w := Wmode k 0 H 0 0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) =
            if bu = 3 ∧ bv = 0 then (K / 8) ^ 4 else 0 := by
          intro bu bv hbu hbv; dsimp only
          have hE := (Wmode_0H_exact k bu bv (by omega) (by omega) hbv).2.2.1
          rw [hK_eq, Nat.div_eq_of_lt hbu] at hE
          simp only [show (0 : Nat) = 1 ↔ False by decide, false_and, ↓reduceIte, Int.add_zero] at hE
          rw [hE]; rcases hK64 with ⟨q, hq⟩
          by_cases h1 : bu = 3 ∧ bv = 0
          · simp only [h1, and_self, ↓reduceIte]
            have hd : (2 * K) / 16 = K / 8 := by rw [hq]; omega
            have he : (K / 8) % 2 = 0 := by rw [hq]; omega
            rw [hd, he]; simp
          · simp [h1]
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
        have hinner : ∀ bu, bu < H →
            sumInt R (fun bv => if bu = 3 ∧ bv = 0 then (K / 8) ^ 4 else 0) =
            if bu = 3 then (K / 8) ^ 4 else 0 := by
          intro bu _
          by_cases h : bu = 3
          · subst h; simp only [true_and, ↓reduceIte]; exact sumInt_single R 0 (Nat.two_pow_pos _) ((K / 8) ^ 4)
          · simp only [h, false_and, ↓reduceIte]; simpa using sumInt_const R 0
        rw [sumInt_congr hinner]
        exact sumInt_single H 3 (by omega) ((K / 8) ^ 4)
      have hhi : sumInt H (fun bu0 => sumInt R (fun bv =>
          let w := Wmode k 0 H 0 0 (H + bu0) bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 16 * Sprev := by
        dsimp only [Sprev]
        conv => rhs; rw [← sumInt_mul_left, ← sumInt_xor_reindex (k - 3) 2 (by omega)]
        apply sumInt_congr; intro bu0 hbu0
        rw [hR2H, sumInt_double, sumInt_add, ← sumInt_mul_left]
        have hbv0 : sumInt H (fun bv0 =>
            let w := Wmode k 0 H 0 0 (H + bu0) bv0 / 16; if w % 2 = 0 then w ^ 4 else 0) =
            sumInt H (fun bv0 => 16 * (Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 2) bv0 / 16) ^ 4) := by
          apply sumInt_congr; intro bv0 hbv0; dsimp only
          have hE := (Wmode_0H_exact k (H + bu0) bv0 (by omega) (by omega) (by omega)).2.2.1
          have hdiv_u : (H + bu0) / H = 1 := by
            rw [Nat.add_comm, show bu0 + H = bu0 + H * 1 by omega, add_mul_pow_div hbu0]
          have hmod_u : (H + bu0) % H = bu0 := by
            rw [Nat.add_comm, show bu0 + H = bu0 + H * 1 by omega, add_mul_pow_mod hbu0]
          have hdiv_v : bv0 / H = 0 := Nat.div_eq_of_lt hbv0
          have hmod_v : bv0 % H = bv0 := Nat.mod_eq_of_lt hbv0
          have hne3 : ¬ (H + bu0 = 3 ∧ bv0 = 0) := by omega
          dsimp only [H] at hdiv_u hmod_u hdiv_v hmod_v hne3
          rw [hdiv_u, hmod_u, hdiv_v, hmod_v] at hE
          have hE' : Wmode k 0 (2 ^ (k - 3)) 0 0 (H + bu0) bv0 =
              2 * Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 2) bv0 := by
            rw [hE, ite_eq_right (fun hc => absurd hc hne3)]; simp
          rcases Wmode_00_10_dvd16_all (k - 1) (bu0 ^^^ 2) bv0 (by omega)
            (by rw [show k - 1 - 2 = k - 3 by omega]; exact xor_lt_two_pow hbu0 (by omega))
            (by rw [show k - 1 - 2 = k - 3 by omega]; exact hbv0) with ⟨q, hq⟩
          rw [hE', hq, Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
          have hd2 : (2 * (16 * q)) / 16 = 2 * q := by omega
          rw [hd2, show (2 * q) % 2 = 0 by omega]; simp only [↓reduceIte, Int.pow_succ, Int.pow_zero]; grind
        have hbv1 : sumInt H (fun bv0 =>
            let w := Wmode k 0 H 0 0 (H + bu0) (H + bv0) / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
          have h0 : ∀ bv0, bv0 < H →
              (let w := Wmode k 0 H 0 0 (H + bu0) (H + bv0) / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
            intro bv0 hbv0; dsimp only
            have hE := (Wmode_0H_exact k (H + bu0) (H + bv0) (by omega) (by omega) (by omega)).2.2.1
            have hdiv_v : (H + bv0) / H = 1 := by
              rw [Nat.add_comm, show bv0 + H = bv0 + H * 1 by omega, add_mul_pow_div hbv0]
            have hne3 : ¬ (H + bu0 = 3 ∧ H + bv0 = 0) := by omega
            dsimp only [H] at hdiv_v hne3
            rw [hdiv_v] at hE
            have hE0 : Wmode k 0 (2 ^ (k - 3)) 0 0 (2 ^ (k - 3) + bu0) (2 ^ (k - 3) + bv0) = 0 := by
              rw [hE, ite_eq_right (fun hc => absurd hc hne3)]; simp
            rw [hE0]; simp
          rw [sumInt_congr h0]; simpa using sumInt_const H 0
        rw [hbv0, hbv1, Int.add_zero]
      dsimp only [R] at hlo hhi; rw [← hR2H', hlo, hhi]
    have h11_s : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k 0 H 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) =
        (K / 8) ^ 4 + 16 * Sprev := by
      have hneg4 : ∀ x : Int, (-x) ^ 4 = x ^ 4 := fun x => by
        have : (-x) ^ 4 = ((-x) * (-x)) * ((-x) * (-x)) := by simp [Int.pow_succ, Int.mul_assoc]
        have h2 : x ^ 4 = (x * x) * (x * x) := by simp [Int.pow_succ, Int.mul_assoc]
        rw [this, h2, Int.neg_mul_neg]
      rw [hR2H, sumInt_double, sumInt_add]
      have hlo : sumInt H (fun bu => sumInt R (fun bv =>
          let w := Wmode k 0 H 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = (K / 8) ^ 4 := by
        have hpt : ∀ bu bv, bu < H → bv < R →
            (let w := Wmode k 0 H 1 1 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) =
            if bu = 2 ∧ bv = H then (K / 8) ^ 4 else 0 := by
          intro bu bv hbu hbv; dsimp only
          have hE := (Wmode_0H_exact k bu bv (by omega) (by omega) hbv).2.2.2
          rw [hK_eq, Nat.div_eq_of_lt hbu] at hE
          simp only [show (0 : Nat) = 1 ↔ False by decide, false_and, ↓reduceIte, Int.add_zero] at hE
          rw [hE]; rcases hK64 with ⟨q, hq⟩
          dsimp only [H]
          by_cases h1 : bu = 2 ∧ bv = 2 ^ (k - 3)
          · simp only [h1, and_self, ↓reduceIte]
            have hd : (-(2 * K)) / 16 = -(K / 8) := by rw [hq]; omega
            have he : (-(K / 8)) % 2 = 0 := by rw [hq]; omega
            rw [hd, he, hneg4]; simp
          · simp [h1]
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
        have hinner : ∀ bu, bu < H →
            sumInt R (fun bv => if bu = 2 ∧ bv = H then (K / 8) ^ 4 else 0) =
            if bu = 2 then (K / 8) ^ 4 else 0 := by
          intro bu _
          by_cases h : bu = 2
          · subst h; simp only [true_and, ↓reduceIte]; exact sumInt_single R H hHlt ((K / 8) ^ 4)
          · simp only [h, false_and, ↓reduceIte]; simpa using sumInt_const R 0
        rw [sumInt_congr hinner]
        exact sumInt_single H 2 (by omega) ((K / 8) ^ 4)
      have hhi : sumInt H (fun bu0 => sumInt R (fun bv =>
          let w := Wmode k 0 H 1 1 (H + bu0) bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 16 * Sprev := by
        dsimp only [Sprev]
        conv => rhs; rw [← sumInt_mul_left, ← sumInt_xor_reindex (k - 3) 3 (by omega)]
        apply sumInt_congr; intro bu0 hbu0
        rw [hR2H, sumInt_double, sumInt_add, ← sumInt_mul_left]
        have hbv0 : sumInt H (fun bv0 =>
            let w := Wmode k 0 H 1 1 (H + bu0) bv0 / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
          have h0 : ∀ bv0, bv0 < H →
              (let w := Wmode k 0 H 1 1 (H + bu0) bv0 / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
            intro bv0 hbv0; dsimp only
            have hE := (Wmode_0H_exact k (H + bu0) bv0 (by omega) (by omega) (by omega)).2.2.2
            have hdiv_v : bv0 / H = 0 := Nat.div_eq_of_lt hbv0
            have hne2 : ¬ (H + bu0 = 2 ∧ bv0 = H) := by omega
            dsimp only [H] at hdiv_v hne2
            rw [hdiv_v] at hE
            have hE0 : Wmode k 0 (2 ^ (k - 3)) 1 1 (2 ^ (k - 3) + bu0) bv0 = 0 := by
              rw [hE, ite_eq_right (fun hc => absurd hc hne2)]; simp
            rw [hE0]; simp
          rw [sumInt_congr h0]; simpa using sumInt_const H 0
        have hbv1 : sumInt H (fun bv0 =>
            let w := Wmode k 0 H 1 1 (H + bu0) (H + bv0) / 16; if w % 2 = 0 then w ^ 4 else 0) =
            sumInt H (fun bv0 => 16 * (Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 3) bv0 / 16) ^ 4) := by
          apply sumInt_congr; intro bv0 hbv0; dsimp only
          have hE := (Wmode_0H_exact k (H + bu0) (H + bv0) (by omega) (by omega) (by omega)).2.2.2
          have hdiv_u : (H + bu0) / H = 1 := by
            rw [Nat.add_comm, show bu0 + H = bu0 + H * 1 by omega, add_mul_pow_div hbu0]
          have hmod_u : (H + bu0) % H = bu0 := by
            rw [Nat.add_comm, show bu0 + H = bu0 + H * 1 by omega, add_mul_pow_mod hbu0]
          have hdiv_v : (H + bv0) / H = 1 := by
            rw [Nat.add_comm, show bv0 + H = bv0 + H * 1 by omega, add_mul_pow_div hbv0]
          have hmod_v : (H + bv0) % H = bv0 := by
            rw [Nat.add_comm, show bv0 + H = bv0 + H * 1 by omega, add_mul_pow_mod hbv0]
          have hne2 : ¬ (H + bu0 = 2 ∧ H + bv0 = H) := by omega
          dsimp only [H] at hdiv_u hmod_u hdiv_v hmod_v hne2
          rw [hdiv_u, hmod_u, hdiv_v, hmod_v] at hE
          have hE' : Wmode k 0 (2 ^ (k - 3)) 1 1 (2 ^ (k - 3) + bu0) (2 ^ (k - 3) + bv0) =
              2 * Wmode (k - 1) 0 0 1 0 (bu0 ^^^ 3) bv0 := by
            rw [hE, ite_eq_right (fun hc => absurd hc hne2)]; simp
          rcases Wmode_00_10_dvd16_all (k - 1) (bu0 ^^^ 3) bv0 (by omega)
            (by rw [show k - 1 - 2 = k - 3 by omega]; exact xor_lt_two_pow hbu0 (by omega))
            (by rw [show k - 1 - 2 = k - 3 by omega]; exact hbv0) with ⟨q, hq⟩
          rw [hE', hq, Int.mul_ediv_cancel_left _ (by decide : (16 : Int) ≠ 0)]
          have hd2 : (2 * (16 * q)) / 16 = 2 * q := by omega
          rw [hd2, show (2 * q) % 2 = 0 by omega]; simp only [↓reduceIte, Int.pow_succ, Int.pow_zero]; grind
        rw [hbv0, hbv1, Int.zero_add]
      dsimp only [R] at hlo hhi; rw [← hR2H', hlo, hhi]
    dsimp only [R] at h01_z h10_z h00_s h11_s
    rw [h00_s, h01_z, h10_z, h11_s]
    have h1 : (4 * K) ∣ (2 * (K / 8) ^ 4) := by
      rcases hK64 with ⟨q, hq⟩
      have hd : K / 8 = 8 * q := by rw [hq]; omega
      rw [hd, hq]; refine ⟨32 * q ^ 3, ?_⟩; simp only [Int.pow_succ, Int.pow_zero]; grind
    have h2 : (4 * K) ∣ (32 * Sprev) := by
      rcases hSprev_dvd with ⟨q, hq⟩; rcases hK64 with ⟨qK, hqK⟩
      have hK4 : 4 * (K / 4) = K := by rw [hqK]; omega
      rw [hq]; refine ⟨2 * q, ?_⟩; grind
    rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
    exact ⟨q1 + q2, by grind⟩
  refine ⟨hdvd, hstruct, ?_, ?_, ?_⟩
  · rw [hodd_eq_0H, hodd_0H]
  · rw [hodd_eq_0H, hodd_0H]; exact h00.2
  · intro hk7; rw [hev_eq_0H]; exact hev_0H_dvd hk7

end MultiplicationMagic
