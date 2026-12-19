/-
  DiagonalEven.lean — Theorem F (`sum_diag_even_mod8`, ALL `k ≥ 7`)
  =================================================================
  Proves unconditionally from first principles (zero `sorry`, zero `admit`,
  zero `native_decide`, zero Mathlib, zero extra axioms):

    `theorem sum_diag_even_mod8 (k : Nat) (hk : k ≥ 7) :`
      `(sumInt (2 ^ (k - 3)) (fun d => (even_w4_sub k d d / (2 : Int) ^ (2 * k - 6)) % 8)) % 8 = 4`

  Imports `DiagEvenLocal` (which provides `P4_val`, `thm_bzero_local`,
  `thm_F_L2b_diag_special_exact`, `Fmode_diag_sec_HH`, `Sdiag`, `Sdiag_symm`,
  `diag_sec_dvd32`, `Wmode_diag_sec_split`, `wht2D_signBit_dC_diag`,
  `diag_sec_bH_odd_structure`).
-/

import MultiplicationMagic.DiagEvenLocal

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 0: LIGHTWEIGHT ALGEBRAIC & COMBINATORIAL HELPERS
-- ============================================================================

private theorem lt2_cases_e {x : Nat} (hx : x < 2) : x = 0 ∨ x = 1 := by omega

private theorem add_mul_lt_two_mul_e {u b H : Nat} (hu : u < H) (hb : b < 2) : u + H * b < 2 * H := by
  rcases lt2_cases_e hb with rfl | rfl <;> omega

private theorem pm1_cases_e (b : Nat) : pm1 b = 1 ∨ pm1 b = -1 := signBit_cases b

private theorem modeVal8_add4_shift_e (a b m0 m1 s t : Nat) (ha : a < 8) (hb : b < 8) :
    modeVal8 ((a + 4 * m0) % 8) ((b + 4 * m1) % 8) s t = pm1 (m0 + m1) * modeVal8 a b s t := by
  have h1 := modeVal8_mod4_shift (a + 4 * m0) (b + 4 * m1) 0 0 s t
  have h2 := modeVal8_mod4_shift a b 0 0 s t
  simp only [Nat.add_zero] at h1 h2
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have hm0 : (a + 4 * m0) % 4 = a % 4 := by omega
  have hm1 : (b + 4 * m1) % 4 = b % 4 := by omega
  have hd0 : (a + 4 * m0) / 4 = a / 4 + m0 := by omega
  have hd1 : (b + 4 * m1) / 4 = b / 4 + m1 := by omega
  rw [hm0, hm1, hd0, hd1] at h1
  rw [h1, h2, ← Int.mul_assoc, ← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_add]
  congr 1; apply signBit_eq_of_mod2; omega

private theorem sumInt2_rev (f : Nat → Int) :
    sumInt 2 (fun x => f (1 - x)) = sumInt 2 f := by
  simp only [sumInt, Int.zero_add, Nat.sub_zero, Nat.sub_self]; omega

private theorem sumInt2D_mul_split_e (Q : Nat) (f : Nat → Nat → Int) :
    sumInt (Q * 2) (fun u => sumInt (Q * 2) (fun v => f u v)) =
    sumInt Q (fun u0 => sumInt Q (fun v0 => sumInt 2 (fun x => sumInt 2 (fun y => f (u0 + Q * x) (v0 + Q * y))))) := by
  rw [sumInt_mul_split, sumInt_swap]
  apply sumInt_congr; intro u0 _
  have h1 : sumInt 2 (fun x => sumInt (Q * 2) (fun v => f (u0 + Q * x) v)) =
      sumInt 2 (fun x => sumInt Q (fun v0 => sumInt 2 (fun y => f (u0 + Q * x) (v0 + Q * y)))) := by
    apply sumInt_congr; intro x _
    rw [sumInt_mul_split, sumInt_swap]
  rw [h1, sumInt_swap]

private theorem sumInt2D_outer_split_e (Q : Nat) (f : Nat → Nat → Int) :
    sumInt (Q * 2) (fun u => sumInt (Q * 2) (fun v => f u v)) =
    sumInt 2 (fun ax => sumInt 2 (fun ay => sumInt Q (fun u0 => sumInt Q (fun v0 => f (u0 + Q * ax) (v0 + Q * ay))))) := by
  rw [sumInt_mul_split]
  apply sumInt_congr; intro ax _
  rw [sumInt_congr (fun u0 _ => sumInt_mul_split Q 2 _), sumInt_swap]

private theorem parity_from_L2a {s00 s10 s01 s11 : Int}
    (hg00 : (s00 + s10 + s01 + s11) % 2 = 0)
    (hdiff : ((s00 - s10 - s01 + s11) / 2 - (s00 + s10 + s01 + s11) / 2) % 2 = 0) :
    s00.natAbs % 2 = s11.natAbs % 2 ∧ s10.natAbs % 2 = s01.natAbs % 2 := by
  omega

private theorem gblk_sym_u_arith {a b c d s sx sy : Int} (hx : sx * sx = 1) :
    s * b + sx * (s * a) + sy * (s * d) + (sx * sy) * (s * c) =
    (s * sx) * (a + sx * b + sy * c + (sx * sy) * d) := by
  rcases int_sq_eq_one hx with rfl | rfl <;> grind

private theorem gblk_sym_v_arith {a b c d s sx sy : Int} (hy : sy * sy = 1) :
    s * c + sx * (s * d) + sy * (s * a) + (sx * sy) * (s * b) =
    (s * sy) * (a + sx * b + sy * c + (sx * sy) * d) := by
  rcases int_sq_eq_one hy with rfl | rfl <;> grind

private theorem gblk_sym_d0_arith (a b c d s sx sy : Int) :
    s * a + sx * (s * b) + sy * (s * c) + (sx * sy) * (s * d) =
    s * (a + sx * b + sy * c + (sx * sy) * d) := by grind

private theorem gblk_sym_d1_arith {a b c d s sx sy : Int} (hx : sx * sx = 1) (hy : sy * sy = 1) :
    s * d + sx * (s * c) + sy * (s * b) + (sx * sy) * (s * a) =
    (s * (sx * sy)) * (a + sx * b + sy * c + (sx * sy) * d) := by
  rcases int_sq_eq_one hx with rfl | rfl <;> rcases int_sq_eq_one hy with rfl | rfl <;> grind

private theorem gblk_wht_4term (a b c d sx sy cu cv : Int) :
    2 * (a * (cu * 1) * (cv * 1) + c * (cu * 1) * (cv * sy) +
        (b * (cu * sx) * (cv * 1) + d * (cu * sx) * (cv * sy))) =
    2 * (a + sx * b + sy * c + (sx * sy) * d) * cu * cv := by grind

private theorem hblk_wht_2mul (g h cu cv : Int) (hgh : g = 2 * h) :
    2 * g * cu * cv = 4 * (h * cu * cv) := by rw [hgh]; grind

private theorem sq_expand_e {a b s : Int} (hs : s * s = 1) :
    (a + s * b) * (a + s * b) = (a * a + b * b) + s * (2 * (a * b)) := by
  rcases int_sq_eq_one hs with rfl | rfl <;> grind

private theorem poly4_odd_id (v : Int) :
    (2 * v) ^ 4 = 16 * (v ^ 2 - 1) ^ 2 + (32 * v ^ 2 - 16) := by grind

private theorem s4_combine_e (a b c d : Int) : a + b + (c + d) = (a + d) + (b + c) := by omega

private theorem natAbs_mod2_of_two_mul {a b : Int} (h : 2 * a = b ∨ 2 * a = -b) :
    a.natAbs % 2 = (b / 2).natAbs % 2 := by
  rcases h with h | h <;> omega

-- ============================================================================
-- SECTION 1: SPECIAL CASE `d ∈ {Q2 - 1, Q2}` OF `8 * K ∣ E_3, E_4`
-- ============================================================================

private theorem special16_pt_eq (k d sig u0 v0 x2 y2 x3 y3 : Nat) (hk : k ≥ 7)
    (hspec_d : d = 2 ^ (k - 4) - 1 ∨ d = 2 ^ (k - 4)) (hsig : sig < 2)
    (hu0 : u0 < 2 ^ (k - 4)) (hv0 : v0 < 2 ^ (k - 4))
    (hx2 : x2 < 2) (hy2 : y2 < 2) (hx3 : x3 < 2) (hy3 : y3 < 2) :
    let q := k - 4; let Q2 := 2 ^ q; let H := 2 ^ (k - 3)
    let isH2m1 : Nat := if d = Q2 - 1 then 1 else 0
    let tv : Nat := if sig = 0 then d % 2 else 1 - d % 2
    Fmode k d d sig tv ((u0 + Q2 * x3) + H * x2) ((v0 + Q2 * y3) + H * y2) =
    special16Pt isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) x2 y2 x3 y3 := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m
  let isH2m1 : Nat := if d = Q2 - 1 then 1 else 0
  let tv : Nat := if sig = 0 then d % 2 else 1 - d % 2
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  rw [hQ_eq] at hspec_d hu0 hv0
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [show m = q + 1 by omega, Nat.pow_succ]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have h2Q : 2 ∣ Q2 := ⟨2 ^ (k - 5), by show 2 ^ q = 2 * 2 ^ (k - 5); rw [show q = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
  have hadd_u : (u0 + Q2 * x3) + H * x2 = u0 + Q2 * (x3 + 2 * x2) := by rw [hH2Q]; grind
  have hadd_v : (v0 + Q2 * y3) + H * y2 = v0 + Q2 * (y3 + 2 * y2) := by rw [hH2Q]; grind
  rw [Fmode_eq_modeVal16 k d d sig tv _ _ (by omega), hadd_u, hadd_v]
  have hV0 := P4_val_shift_Q2 k u0 v0 (x3 + 2 * x2) (y3 + 2 * y2) hk
  dsimp only at hV0
  unfold special16Pt; dsimp only
  have htv_eq : tv = (isH2m1 + sig) % 2 := by
    dsimp only [tv, isH2m1]
    rcases hspec_d with rfl | rfl
    · have hQ1_odd : (Q2 - 1) % 2 = 1 := by rcases h2Q with ⟨c, hc⟩; omega
      simp only [↓reduceIte, hQ1_odd]; rcases lt2_cases_e hsig with rfl | rfl <;> decide
    · have hQ_ev : Q2 % 2 = 0 := by rcases h2Q with ⟨c, hc⟩; omega
      have hne : Q2 ≠ Q2 - 1 := by omega
      simp only [hne, ↓reduceIte, hQ_ev]; rcases lt2_cases_e hsig with rfl | rfl <;> decide
  rw [htv_eq, hV0]; congr 1
  rcases hspec_d with rfl | rfl
  · rw [hQ_eq]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hxu : (u0 + Q2 * (x3 + 2 * x2)) ^^^ (Q2 - 1) = (u0 ^^^ (Q2 - 1)) + Q2 * (x3 + 2 * x2) := by
      have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := x3 + 2 * x2) (a2 := Q2 - 1) (b2 := 0) hu0 (by omega)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
    have hxv : (v0 + Q2 * (y3 + 2 * y2)) ^^^ (Q2 - 1) = (v0 ^^^ (Q2 - 1)) + Q2 * (y3 + 2 * y2) := by
      have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := y3 + 2 * y2) (a2 := Q2 - 1) (b2 := 0) hv0 (by omega)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
    rw [hxu, hxv]
    exact P4_val_shift_Q2_comp k u0 v0 (x3 + 2 * x2) (y3 + 2 * y2) hk hu0 hv0 (by omega) (by omega)
  · rw [hQ_eq]; simp only [show Q2 ≠ Q2 - 1 by omega, ↓reduceIte]
    have hQ2_eq : Q2 = 0 + Q2 * 1 := by omega
    have hxu : (u0 + Q2 * (x3 + 2 * x2)) ^^^ Q2 = u0 + Q2 * ((1 - x3) + 2 * x2) := by
      calc (u0 + Q2 * (x3 + 2 * x2)) ^^^ Q2
          = (u0 + Q2 * (x3 + 2 * x2)) ^^^ (0 + Q2 * 1) := by rw [← hQ2_eq]
        _ = (u0 ^^^ 0) + Q2 * ((x3 + 2 * x2) ^^^ 1) := xor_add_mul_pow (r := q) hu0 (Nat.two_pow_pos q)
        _ = u0 + Q2 * ((1 - x3) + 2 * x2) := by
            rw [Nat.xor_zero]; congr 2
            rcases lt2_cases_e hx3 with rfl | rfl <;> rcases lt2_cases_e hx2 with rfl | rfl <;> decide
    have hxv : (v0 + Q2 * (y3 + 2 * y2)) ^^^ Q2 = v0 + Q2 * ((1 - y3) + 2 * y2) := by
      calc (v0 + Q2 * (y3 + 2 * y2)) ^^^ Q2
          = (v0 + Q2 * (y3 + 2 * y2)) ^^^ (0 + Q2 * 1) := by rw [← hQ2_eq]
        _ = (v0 ^^^ 0) + Q2 * ((y3 + 2 * y2) ^^^ 1) := xor_add_mul_pow (r := q) hv0 (Nat.two_pow_pos q)
        _ = v0 + Q2 * ((1 - y3) + 2 * y2) := by
            rw [Nat.xor_zero]; congr 2
            rcases lt2_cases_e hy3 with rfl | rfl <;> rcases lt2_cases_e hy2 with rfl | rfl <;> decide
    rw [hxu, hxv]
    exact P4_val_shift_Q2 k u0 v0 ((1 - x3) + 2 * x2) ((1 - y3) + 2 * y2) hk

private theorem special16_H4_symm (k d sig bH ax3 ay3 : Nat) (hk : k ≥ 7)
    (hspec_d : d = 2 ^ (k - 4) - 1 ∨ d = 2 ^ (k - 4)) (hsig : sig < 2) (_hbH : bH < 2) (_hax3 : ax3 < 2) (_hay3 : ay3 < 2) :
    let q := k - 4; let Q2 := 2 ^ q; let isH2m1 : Nat := if d = Q2 - 1 then 1 else 0
    let p16 : Nat → Nat → Int := fun u0 v0 =>
      special16Proj isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) bH bH ax3 ay3
    (∀ u0 v0, u0 < Q2 → v0 < Q2 → p16 (u0 ^^^ (Q2 - 1)) v0 = signBit (sig + bH + ax3) * p16 u0 v0) ∧
    (∀ u0 v0, u0 < Q2 → v0 < Q2 → p16 u0 (v0 ^^^ (Q2 - 1)) = signBit (sig + bH + ay3) * p16 u0 v0) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let isH2m1 : Nat := if d = Q2 - 1 then 1 else 0
  let tv : Nat := if sig = 0 then d % 2 else 1 - d % 2
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hQ_eq] at hspec_d
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [show m = q + 1 by omega, Nat.pow_succ]
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [show r = m + 1 by omega, Nat.pow_succ]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hdR : d < R := by rw [hR2H, hH2Q]; rcases hspec_d with rfl | rfl <;> omega
  have htv_lt : tv < 2 := by dsimp only [tv]; rcases lt2_cases_e hsig with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hst_R : signBit (tv + d % 2) = signBit sig := by
    dsimp only [tv]; rcases lt2_cases_e hsig with rfl | rfl
    · simp only [↓reduceIte]; rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]
  have hp16_F : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
      special16Proj isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) bH bH ax3 ay3 =
      sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
        pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) *
        Fmode k d d sig tv ((u0 + Q2 * x3) + H * x2) ((v0 + Q2 * y3) + H * y2))))) := by
    intro u0 v0 hu0 hv0; unfold special16Proj
    apply sumInt_congr; intro x2 hx2; apply sumInt_congr; intro y2 hy2
    apply sumInt_congr; intro x3 hx3; apply sumInt_congr; intro y3 hy3; congr 1
    exact (special16_pt_eq k d sig u0 v0 x2 y2 x3 y3 hk hspec_d hsig hu0 hv0 hx2 hy2 hx3 hy3).symm
  have hcomp_coord : ∀ u0 x2 x3, u0 < Q2 → x2 < 2 → x3 < 2 →
      ((u0 ^^^ (Q2 - 1)) + Q2 * x3) + H * x2 = ((u0 + Q2 * (1 - x3)) + H * (1 - x2)) ^^^ (R - 1) := by
    intro u0 x2 x3 hu0 hx2 hx3
    have hR1 : R - 1 = (Q2 - 1) + Q2 * 3 := by rw [hR2H, hH2Q]; omega
    have hL : ((u0 ^^^ (Q2 - 1)) + Q2 * x3) + H * x2 = (u0 ^^^ (Q2 - 1)) + Q2 * (x3 + 2 * x2) := by rw [hH2Q]; grind
    have hR_ : (u0 + Q2 * (1 - x3)) + H * (1 - x2) = u0 + Q2 * ((1 - x3) + 2 * (1 - x2)) := by rw [hH2Q]; grind
    rw [hL, hR_, hR1, xor_add_mul_pow (r := q) hu0 (by omega : Q2 - 1 < Q2)]
    congr 2; rcases lt2_cases_e hx2 with rfl | rfl <;> rcases lt2_cases_e hx3 with rfl | rfl <;> decide
  have hcoord_lt : ∀ u0 x2 x3, u0 < Q2 → x2 < 2 → x3 < 2 → (u0 + Q2 * x3) + H * x2 < R := by
    intro u0 x2 x3 hu0 hx2 hx3; rw [hR2H, hH2Q]
    rcases lt2_cases_e hx2 with rfl | rfl <;> rcases lt2_cases_e hx3 with rfl | rfl <;> omega
  constructor
  · intro u0 v0 hu0 hv0
    rw [hp16_F _ _ (xor_lt_two_pow hu0 (by omega)) hv0, hp16_F u0 v0 hu0 hv0]
    rw [← sumInt2_rev, ← sumInt_mul_left]
    apply sumInt_congr; intro x2 hx2
    rw [← sumInt_mul_left]; apply sumInt_congr; intro y2 hy2
    rw [← sumInt2_rev, ← sumInt_mul_left]; apply sumInt_congr; intro x3 hx3
    rw [← sumInt_mul_left]; apply sumInt_congr; intro y3 hy3
    have hx2' : 1 - x2 < 2 := by omega
    have hx3' : 1 - x3 < 2 := by omega
    have h11 : 1 - (1 - x2) = x2 := by omega
    have h12 : 1 - (1 - x3) = x3 := by omega
    rw [hcomp_coord u0 (1 - x2) (1 - x3) hu0 hx2' hx3', h11, h12,
        Fmode_symm_ubar k d d sig tv _ _ (by omega) hdR (hcoord_lt u0 x2 x3 hu0 hx2 hx3) htv_lt, hst_R]
    rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 1
    rw [← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_add, ← signBit_add]
    apply signBit_eq_of_mod2
    rcases lt2_cases_e hx2 with rfl | rfl <;> rcases lt2_cases_e hx3 with rfl | rfl <;> omega
  · intro u0 v0 hu0 hv0
    rw [hp16_F _ _ hu0 (xor_lt_two_pow hv0 (by omega)), hp16_F u0 v0 hu0 hv0]
    rw [← sumInt_mul_left]; apply sumInt_congr; intro x2 hx2
    rw [← sumInt2_rev, ← sumInt_mul_left]; apply sumInt_congr; intro y2 hy2
    rw [← sumInt_mul_left]; apply sumInt_congr; intro x3 hx3
    rw [← sumInt2_rev, ← sumInt_mul_left]; apply sumInt_congr; intro y3 hy3
    have hy2' : 1 - y2 < 2 := by omega
    have hy3' : 1 - y3 < 2 := by omega
    have h11 : 1 - (1 - y2) = y2 := by omega
    have h12 : 1 - (1 - y3) = y3 := by omega
    rw [hcomp_coord v0 (1 - y2) (1 - y3) hv0 hy2' hy3', h11, h12,
        Fmode_symm_vbar k d d sig tv _ _ (by omega) hdR (hcoord_lt v0 y2 y3 hv0 hy2 hy3) htv_lt, hst_R]
    rw [← Int.mul_assoc, ← Int.mul_assoc]; congr 1
    rw [← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_add, ← signBit_add]
    apply signBit_eq_of_mod2
    rcases lt2_cases_e hy2 with rfl | rfl <;> rcases lt2_cases_e hy3 with rfl | rfl <;> omega

private theorem wht_1sub2f_mod4 (rq : Nat) (_hrq : rq ≥ 4) (f_q : Nat → Int) (b : Nat) (hb : b < 2 ^ rq) :
    wht rq (fun x => 1 - 2 * f_q x) b = (if b = 0 then (2 ^ rq : Int) else 0) - 2 * wht rq f_q b := by
  unfold wht
  have h1 : sumInt (2 ^ rq) (fun x => (1 - 2 * f_q x) * chi rq b x) =
      sumInt (2 ^ rq) (fun x => chi rq b x) - 2 * sumInt (2 ^ rq) (fun x => f_q x * chi rq b x) := by
    rw [← sumInt_mul_left, ← sumInt_sub]; apply sumInt_congr; intro x _; grind
  rw [h1]; congr 1
  rw [sumInt_congr (fun x _ => chi_comm rq b x), sumInt_chi_orthog rq b hb]

private theorem pull_uv_4_e (s cu su cv sv : Int) :
    s * (cu * su) * (cv * sv) = s * su * sv * cu * cv := by grind
private theorem pull_pm_4_e (x1 x2 x3 s : Int) :
    x1 * s * x2 * x3 = x1 * x2 * x3 * s := by grind
private theorem mul4_16_e (a b : Int) : 4 * (4 * a * b) = 16 * (a * b) := by grind
private theorem pow4_4q_e (q4 : Int) : (4 * q4) ^ 4 = 16 * (2 * q4) ^ 4 := by grind
private theorem mul16_8N_e (N u : Int) : 16 * (8 * N * u) = 128 * N * u := by grind
private theorem h8_split_id_e (z4 zd X Y : Int) :
    (X + 2 * Y) * (1 + 2 * (z4 + 4 * zd)) =
    (X + 2 * Y) * (1 + 2 * z4) + 8 * (X * zd) + 16 * (Y * zd) := by grind
private theorem pull_c_4sum_e (c a b d e m1 m2 m3 m4 : Int) :
    a * (c * m1) + b * (c * m2) + d * (c * m3) + e * (c * m4) =
    c * (a * m1 + b * m2 + d * m3 + e * m4) := by grind
private theorem pow4_2q_e (q2 : Int) : (4 * q2) ^ 4 = 16 * (2 * q2) ^ 4 := by grind
private theorem pair_combine_e (N A B u1 u2 : Int) (h1 : A = 8 * N * u1) (h2 : B - A = 16 * N * u2) :
    16 * (A + B) = 16 * (16 * N) * (u1 + u2) := by grind
private theorem hexp_surv_e (a b c d e : Int) :
    a * b * (1 + c * d * e) = a * b + c * (a * d) * (b * e) := by grind

private theorem sumInt2_4_swap (f : Nat → Nat → Nat → Nat → Int) :
    sumInt 2 (fun x3 => sumInt 2 (fun y3 => sumInt 2 (fun x2 => sumInt 2 (fun y2 => f x2 y2 x3 y3)))) =
    sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt 2 (fun x3 => sumInt 2 (fun y3 => f x2 y2 x3 y3)))) := by
  simp only [sumInt]; omega

private theorem surv_prod8_e (s1 s2 c1 c2 c3 c4 : Int)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hc1 : c1 = 1 ∨ c1 = -1) (hc2 : c2 = 1 ∨ c2 = -1)
    (hc3 : c3 = 1 ∨ c3 = -1) (hc4 : c4 = 1 ∨ c4 = -1) :
    8 * (if c1 = s1 ∧ c2 = s1 ∧ c3 * c4 = s2 then (1 : Int) else 0) =
    (1 + s1 * c1) * (1 + s1 * c2) * (1 + s2 * c3 * c4) := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;>
  rcases hc3 with rfl | rfl <;> rcases hc4 with rfl | rfl <;> decide

private theorem diag_sec_E3_E4_special (k d sig bH : Nat) (hk : k ≥ 7)
    (hspec_d : d = 2 ^ (k - 4) - 1 ∨ d = 2 ^ (k - 4)) (hsig : sig < 2) (hbH : bH < 2) :
    let q := k - 4; let Q2 := 2 ^ q; let H := 2 ^ (k - 3); let K : Int := (2 : Int) ^ (2 * k - 6)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
    (8 * K) ∣ sumInt 2 (fun ax3 => sumInt 2 (fun ay3 =>
      sumInt Q2 (fun bu1 => sumInt Q2 (fun bv1 =>
        G (Wmode k d d sig tv ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH)))))) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let K : Int := (2 : Int) ^ (2 * k - 6); let tv := if sig = 0 then d % 2 else 1 - d % 2
  let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hQ_eq] at hspec_d
  have hmq : m = q + 1 := by omega
  have hr : r = m + 1 := by omega
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [hmq, Nat.pow_succ]
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [hr, Nat.pow_succ]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hdH : d < H := by rw [hH2Q]; rcases hspec_d with rfl | rfl <;> omega
  have hG0 : G 0 = 0 := by decide
  let isH2m1 : Nat := if d = Q2 - 1 then 1 else 0
  have hisH_lt : isH2m1 < 2 := by dsimp only [isH2m1]; split <;> decide
  apply sumInt_dvd; intro ax3 hax3
  apply sumInt_dvd; intro ay3 hay3
  let p16 : Nat → Nat → Int := fun u0 v0 =>
    special16Proj isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) bH bH ax3 ay3
  have hW_p16 : ∀ bu1 bv1, bu1 < Q2 → bv1 < Q2 →
      Wmode k d d sig tv ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH) =
      wht2D q p16 bu1 bv1 := by
    intro bu1 bv1 hbu1 hbv1
    have hbu_H : bu1 + Q2 * ax3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hbu1 hax3; omega
    have hbv_H : bv1 + Q2 * ay3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hbv1 hay3; omega
    have hbu_R : (bu1 + Q2 * ax3) + H * bH < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu_H hbH; omega
    have hbv_R : (bv1 + Q2 * ay3) + H * bH < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv_H hbH; omega
    have hW_S := Wmode_diag_sec_split k d sig ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH)
      (by omega) hdH hsig hbu_R hbv_R
    dsimp only at hW_S
    rw [hH_eq, add_mul_pow_div hbu_H, add_mul_pow_div hbv_H, add_mul_pow_mod hbu_H, add_mul_pow_mod hbv_H] at hW_S
    simp only [↓reduceIte] at hW_S; rw [hW_S]
    unfold wht2D; rw [hH_eq, hH2Q, sumInt2D_mul_split_e, ← sumInt_mul_left]
    apply sumInt_congr; intro u0 hu0; rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
    have hchi_u : ∀ x3, x3 < 2 → chi m (bu1 + Q2 * ax3) (u0 + Q2 * x3) = chi q bu1 u0 * pm1 (ax3 * x3) := by
      intro x3 hx3
      have := chi_add_split q 1 bu1 ax3 u0 x3 hbu1 hu0
      rw [← hmq] at this; rw [this]; congr 1
      rw [chi_bit0 1 ax3 x3 (by decide) hax3, Nat.mod_eq_of_lt hx3]; rfl
    have hchi_v : ∀ y3, y3 < 2 → chi m (bv1 + Q2 * ay3) (v0 + Q2 * y3) = chi q bv1 v0 * pm1 (ay3 * y3) := by
      intro y3 hy3
      have := chi_add_split q 1 bv1 ay3 v0 y3 hbv1 hv0
      rw [← hmq] at this; rw [this]; congr 1
      rw [chi_bit0 1 ay3 y3 (by decide) hay3, Nat.mod_eq_of_lt hy3]; rfl
    have hS_4 : ∀ x3 y3, x3 < 2 → y3 < 2 →
        2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3) =
        sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
          pm1 (bH * x2 + bH * y2) * special16Pt isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) x2 y2 x3 y3)) := by
      intro x3 y3 hx3 hy3
      have hu_H : u0 + Q2 * x3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hu0 hx3; omega
      have hv_H : v0 + Q2 * y3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hv0 hy3; omega
      have h11 : Fmode k d d sig tv ((u0 + Q2 * x3) + H) ((v0 + Q2 * y3) + H) =
          Fmode k d d sig tv (u0 + Q2 * x3) (v0 + Q2 * y3) := by
        have hx : (u0 + Q2 * x3) + H = (u0 + Q2 * x3) ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := u0 + Q2 * x3) (b1 := 0) (a2 := 0) (b2 := 1) hu_H (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        have hy : (v0 + Q2 * y3) + H = (v0 + Q2 * y3) ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := v0 + Q2 * y3) (b1 := 0) (a2 := 0) (b2 := 1) hv_H (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        rw [hx, hy]; exact Fmode_diag_sec_HH k d sig _ _ (by omega) hdH hsig (by rw [hR_eq, hR2H]; omega) (by rw [hR_eq, hR2H]; omega)
      have h01 : Fmode k d d sig tv (u0 + Q2 * x3) ((v0 + Q2 * y3) + H) =
          Fmode k d d sig tv ((u0 + Q2 * x3) + H) (v0 + Q2 * y3) := by
        have hx : u0 + Q2 * x3 = ((u0 + Q2 * x3) + H) ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := u0 + Q2 * x3) (b1 := 1) (a2 := 0) (b2 := 1) hu_H (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.xor_self, Nat.mul_one] at this; exact this.symm
        have hy : (v0 + Q2 * y3) + H = (v0 + Q2 * y3) ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := v0 + Q2 * y3) (b1 := 0) (a2 := 0) (b2 := 1) hv_H (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        conv => lhs; rw [hx, hy]
        exact Fmode_diag_sec_HH k d sig _ _ (by omega) hdH hsig (by rw [hR_eq, hR2H]; omega) (by rw [hR_eq, hR2H]; omega)
      have hp00 := special16_pt_eq k d sig u0 v0 0 0 x3 y3 hk hspec_d hsig hu0 hv0 (by decide) (by decide) hx3 hy3
      have hp01 := special16_pt_eq k d sig u0 v0 0 1 x3 y3 hk hspec_d hsig hu0 hv0 (by decide) (by decide) hx3 hy3
      have hp10 := special16_pt_eq k d sig u0 v0 1 0 x3 y3 hk hspec_d hsig hu0 hv0 (by decide) (by decide) hx3 hy3
      have hp11 := special16_pt_eq k d sig u0 v0 1 1 x3 y3 hk hspec_d hsig hu0 hv0 (by decide) (by decide) hx3 hy3
      dsimp only at hp00 hp01 hp10 hp11
      simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hp00 hp01 hp10 hp11
      dsimp only [tv, H, m] at h11 h01
      unfold Sdiag; dsimp only [H, m, isH2m1]
      rw [hQ_eq] at hp00 hp01 hp10 hp11
      simp only [sumInt, Int.zero_add]
      rw [← hp00, ← hp01, ← hp10, ← hp11, h11, h01]
      rcases lt2_cases_e hbH with rfl | rfl <;>
        simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, show pm1 0 = 1 by decide,
          show pm1 1 = -1 by decide, show pm1 2 = 1 by decide, show signBit 0 = 1 by decide,
          show signBit 1 = -1 by decide, Int.one_mul, Int.neg_mul] <;> omega
    have hpm_add4 : ∀ x2 y2 x3 y3 : Nat,
        pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) =
        pm1 (bH * x2 + bH * y2) * pm1 (ax3 * x3) * pm1 (ay3 * y3) := by
      intro x2 y2 x3 y3
      rw [← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_eq_pm1, ← signBit_add, ← signBit_add]
    have hpull_uv : sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
        (2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3)) *
        (chi q bu1 u0 * pm1 (ax3 * x3)) * (chi q bv1 v0 * pm1 (ay3 * y3)))) =
        (sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
          (2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3)) * pm1 (ax3 * x3) * pm1 (ay3 * y3)))) *
        chi q bu1 u0 * chi q bv1 v0 := by
      rw [← sumInt_mul_right, ← sumInt_mul_right]; apply sumInt_congr; intro x3 _
      rw [← sumInt_mul_right, ← sumInt_mul_right]; apply sumInt_congr; intro y3 _
      exact pull_uv_4_e _ _ _ _ _
    have h2in : 2 * sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
        Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3) * chi m (bu1 + Q2 * ax3) (u0 + Q2 * x3) *
        chi m (bv1 + Q2 * ay3) (v0 + Q2 * y3))) =
        sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
          (2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3)) *
          (chi q bu1 u0 * pm1 (ax3 * x3)) * (chi q bv1 v0 * pm1 (ay3 * y3)))) := by
      rw [← sumInt_mul_left]; apply sumInt_congr; intro x3 hx3
      rw [← sumInt_mul_left]; apply sumInt_congr; intro y3 hy3
      rw [hchi_u x3 hx3, hchi_v y3 hy3]; simp only [Int.mul_assoc]
    rw [h2in, hpull_uv]; congr 2
    dsimp only [p16]; unfold special16Proj
    rw [sumInt_congr (fun x3 hx3 => sumInt_congr (fun y3 hy3 => by rw [hS_4 x3 y3 hx3 hy3]))]
    have h4in : sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
        (sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
          pm1 (bH * x2 + bH * y2) * special16Pt isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) x2 y2 x3 y3))) *
        pm1 (ax3 * x3) * pm1 (ay3 * y3))) =
        sumInt 2 (fun x3 => sumInt 2 (fun y3 => sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
          pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) *
            special16Pt isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) x2 y2 x3 y3)))) := by
      apply sumInt_congr; intro x3 _; apply sumInt_congr; intro y3 _
      rw [← sumInt_mul_right, ← sumInt_mul_right]
      apply sumInt_congr; intro x2 _
      rw [← sumInt_mul_right, ← sumInt_mul_right]
      apply sumInt_congr; intro y2 _
      rw [hpm_add4]; exact pull_pm_4_e _ _ _ _
    rw [h4in]
    exact sumInt2_4_swap (fun x2 y2 x3 y3 =>
      pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) *
        special16Pt isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) x2 y2 x3 y3)
  rw [sumInt_congr (fun bu1 hbu1 => sumInt_congr (fun bv1 hbv1 => by rw [hW_p16 bu1 bv1 hbu1 hbv1]))]
  by_cases hsurv_blk : (ax3 + ay3) % 2 = (if isH2m1 = 1 then 0 else sig)
  · have hp16_odd4 : ∀ u0 v0, u0 < Q2 → v0 < Q2 → (p16 u0 v0).natAbs % 8 = 4 := by
      intro u0 v0 _ _
      have h := thm_F_L2b_diag_special_exact isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) bH ax3 ay3
        hisH_lt hsig (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hbH hax3 hay3
      dsimp only at h; simp only [hsurv_blk, ↓reduceIte] at h; exact h
    have hp16_H4 := special16_H4_symm k d sig bH ax3 ay3 hk hspec_d hsig hbH hax3 hay3
    dsimp only at hp16_H4
    let qm := k - 5
    have hq_succ : q = qm + 1 := by omega
    have hH4 := sumInt_wht2D_H4_reduce qm p16 (signBit (sig + bH + ax3)) (signBit (sig + bH + ay3))
      (signBit_cases _) (signBit_cases _)
      (by rw [← hq_succ]; exact hp16_H4.1) (by rw [← hq_succ]; exact hp16_H4.2) G hG0
    change (8 * K) ∣ sumInt Q2 (fun bu1 => sumInt Q2 (fun bv1 => G (wht2D q p16 bu1 bv1)))
    have hQ2_qm : Q2 = 2 ^ (qm + 1) := by dsimp only [Q2]; rw [hq_succ]
    have hq_wht : ∀ bu1 bv1, wht2D q p16 bu1 bv1 = wht2D (qm + 1) p16 bu1 bv1 := fun bu1 bv1 => by rw [hq_succ]
    rw [hQ2_qm, sumInt_congr (fun bu1 _ => sumInt_congr (fun bv1 _ => by rw [hq_wht bu1 bv1])), hH4]
    let rq := 2 * qm
    have hrq_ge4 : rq ≥ 4 := by dsimp only [rq, qm]; omega
    have h2qm : 2 ^ rq = 2 ^ qm * 2 ^ qm := by dsimp only [rq]; rw [Nat.two_mul, Nat.pow_add]
    let f_q : Nat → Int := fun x => (1 - pack2D qm p16 x / 4) / 2
    have hp_eq_4 : ∀ x, x < 2 ^ rq → pack2D qm p16 x = 4 * (1 - 2 * f_q x) := by
      intro x hx
      have hxm : x % 2 ^ qm < Q2 := Nat.lt_trans (Nat.mod_lt x (Nat.two_pow_pos _))
        (by dsimp only [Q2]; rw [hq_succ, Nat.pow_succ]; have := Nat.two_pow_pos qm; omega)
      have hxd : x / 2 ^ qm < Q2 := Nat.lt_trans (by rw [h2qm] at hx; exact Nat.div_lt_of_lt_mul (by omega))
        (by dsimp only [Q2]; rw [hq_succ, Nat.pow_succ]; have := Nat.two_pow_pos qm; omega)
      have hodd := hp16_odd4 (x % 2 ^ qm) (x / 2 ^ qm) hxm hxd
      dsimp only [f_q, pack2D]; omega
    have h1D_sum : sumInt (2 ^ qm) (fun bu0 => sumInt (2 ^ qm) (fun bv0 => G (4 * wht2D qm p16 bu0 bv0))) =
        sumInt (2 ^ rq) (fun b => G (16 * wht rq (fun x => 1 - 2 * f_q x) b)) := by
      conv => rhs; rw [h2qm, sumInt_mul_split, sumInt_swap]
      apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 _
      congr 1; rw [wht2D_eq_wht qm p16 bu0 bv0 hbu0]
      change 4 * wht rq (pack2D qm p16) (bu0 + 2 ^ qm * bv0) = _
      unfold wht; rw [← sumInt_mul_left, ← sumInt_mul_left]
      apply sumInt_congr; intro x hx; rw [hp_eq_4 x hx]; exact mul4_16_e _ _
    rw [h1D_sum]
    have h128_eq : 128 * (2 ^ rq : Int) = 8 * K := by
      dsimp only [rq, qm, K]; have h128 : (128 : Int) = 2 ^ 7 := rfl; have h8 : (8 : Int) = 2 ^ 3 := rfl
      rw [h128, h8, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
    have h4N : (4 : Int) ∣ (2 ^ rq : Int) := by
      refine ⟨(2 : Int) ^ (rq - 2), ?_⟩; have : (4 : Int) = 2 ^ 2 := rfl
      rw [this, ← Int.pow_add]; congr 1; omega
    have hw0f : wht rq f_q 0 = sumInt (2 ^ rq) f_q := by
      unfold wht; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
    by_cases hev_f : (2 : Int) ∣ sumInt (2 ^ rq) f_q
    · have hstar := generalized_lemma_star_even rq hrq_ge4 f_q hev_f
      have hG_even : ∀ b, b < 2 ^ rq →
          G (16 * wht rq (fun x => 1 - 2 * f_q x) b) = 16 * (wht rq (fun x => 1 - 2 * f_q x) b / 2) ^ 4 := by
        intro b hb
        have h4w : (4 : Int) ∣ wht rq (fun x => 1 - 2 * f_q x) b := by
          have hw0 := wht_1sub2f_mod4 rq hrq_ge4 f_q b hb
          rcases two_dvd_wht_sub_wht0 rq f_q b with ⟨u, hu⟩
          rcases hev_f with ⟨v, hv⟩; rcases h4N with ⟨w, hw⟩; rw [hw0f] at hu
          by_cases hb0 : b = 0
          · subst hb0; simp only [↓reduceIte] at hw0; rw [hw0]; exact ⟨w - v - u, by omega⟩
          · simp only [hb0, ↓reduceIte] at hw0; rw [hw0]; exact ⟨-v - u, by omega⟩
        rcases h4w with ⟨q4, hq4⟩
        dsimp only [G]; rw [hq4]
        have h1 : (16 * (4 * q4) / 32) % 2 = 0 := by omega
        have h2 : 16 * (4 * q4) / 16 = 4 * q4 := by omega
        have h3 : (4 * q4) / 2 = 2 * q4 := by omega
        simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte]; exact pow4_4q_e q4
      rw [sumInt_congr hG_even, sumInt_mul_left]
      rcases hstar with ⟨u, hu⟩; rw [hu, ← h128_eq]; exact ⟨u, mul16_8N_e _ _⟩
    · have hodd_f : sumInt (2 ^ rq) f_q % 2 = 1 := by
        have : sumInt (2 ^ rq) f_q % 2 ≠ 0 := fun h0 => hev_f (Int.dvd_of_emod_eq_zero h0); omega
      have hstar := generalized_lemma_star_odd rq hrq_ge4 f_q hodd_f
      have hG_odd : ∀ b, b < 2 ^ rq →
          G (16 * wht rq (fun x => 1 - 2 * f_q x) b) = 16 * ((wht rq (fun x => 1 - 2 * f_q x) b / 2) ^ 2 - 1) ^ 2 := by
        intro b hb
        have hw_mod4 : wht rq (fun x => 1 - 2 * f_q x) b % 4 = 2 := by
          have hw0 := wht_1sub2f_mod4 rq hrq_ge4 f_q b hb
          rcases two_dvd_wht_sub_wht0 rq f_q b with ⟨u, hu⟩
          rcases h4N with ⟨w, hw⟩; rw [hw0f] at hu
          by_cases hb0 : b = 0
          · subst hb0; simp only [↓reduceIte] at hw0; rw [hw0]; omega
          · simp only [hb0, ↓reduceIte] at hw0; rw [hw0]; omega
        dsimp only [G]
        have h2 : 16 * wht rq (fun x => 1 - 2 * f_q x) b / 32 = wht rq (fun x => 1 - 2 * f_q x) b / 2 := by omega
        have h1 : (wht rq (fun x => 1 - 2 * f_q x) b / 2) % 2 ≠ 0 := by omega
        rw [h2]; split
        · rfl
        · contradiction
      rw [sumInt_congr hG_odd, sumInt_mul_left]
      rcases hstar with ⟨u, hu⟩; rw [hu, ← h128_eq]; exact ⟨u, mul16_8N_e _ _⟩
  · have hp0 : ∀ u0 v0, u0 < Q2 → v0 < Q2 → p16 u0 v0 = 0 := by
      intro u0 v0 _ _
      have h := thm_F_L2b_diag_special_exact isH2m1 sig (u0 % 8) (v0 % 8) (P4_val k u0 v0 % 16) bH ax3 ay3
        hisH_lt hsig (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hbH hax3 hay3
      dsimp only at h; simp only [hsurv_blk, ↓reduceIte] at h; exact h
    have hz : ∀ bu1 bv1, bu1 < Q2 → bv1 < Q2 → G (wht2D q p16 bu1 bv1) = 0 := by
      intro bu1 bv1 _ _
      have hw : wht2D q p16 bu1 bv1 = 0 := by
        unfold wht2D
        have hz1 : ∀ u0, u0 < Q2 → sumInt Q2 (fun v0 => p16 u0 v0 * chi q bu1 u0 * chi q bv1 v0) = 0 := by
          intro u0 hu0
          have hz2 : ∀ v0, v0 < Q2 → p16 u0 v0 * chi q bu1 u0 * chi q bv1 v0 = 0 := fun v0 hv0 => by
            rw [hp0 u0 v0 hu0 hv0, Int.zero_mul, Int.zero_mul]
          rw [sumInt_congr hz2, sumInt_const]; exact Int.mul_zero _
        rw [sumInt_congr hz1, sumInt_const]; exact Int.mul_zero _
      rw [hw, hG0]
    have hzb : ∀ bu1, bu1 < Q2 → sumInt Q2 (fun bv1 => G (wht2D q p16 bu1 bv1)) = 0 := by
      intro bu1 hbu1; rw [sumInt_congr (fun bv1 hbv1 => hz bu1 bv1 hbu1 hbv1), sumInt_const]; exact Int.mul_zero _
    rw [sumInt_congr hzb, sumInt_const]; exact ⟨0, by simp⟩

-- ============================================================================
-- SECTION 2: GENERIC CASE `d ∉ {Q2 - 1, Q2}` & UNIFIED `diag_sec_E3_E4_halfspace`
-- ============================================================================

private theorem Sdiag_generic_abs_eq (k d sig bH u0 v0 x3 y3 : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3)) (hsig : sig < 2) (hbH : bH < 2)
    (hu0 : u0 < 2 ^ (k - 4)) (hv0 : v0 < 2 ^ (k - 4)) (hx3 : x3 < 2) (hy3 : y3 < 2) :
    let Q2 := 2 ^ (k - 4); let d0 := d % 2; let d1 := d / 2 % 2; let d_x3 := d / Q2; let d_lo := d % Q2
    (Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3)).natAbs % 2 =
    (diagGenS d0 d1 d_x3 (u0 % 4) (v0 % 4) (P4_val k u0 v0 % 16) (P4_val k (u0 ^^^ d_lo) (v0 ^^^ d_lo) % 16) sig bH x3 y3).natAbs % 2 := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let d0 := d % 2; let d1 := d / 2 % 2; let d_x3 := d / Q2; let d_lo := d % Q2
  let tv := if sig = 0 then d0 else 1 - d0
  let P0 := P4_val k u0 v0 % 16; let P1 := P4_val k (u0 ^^^ d_lo) (v0 ^^^ d_lo) % 16
  let c : Nat := x3 * (v0 % 8 / 4) + y3 * (u0 % 8 / 4) +
                 xor1 x3 d_x3 * ((v0 ^^^ d_lo) % 8 / 4) + xor1 y3 d_x3 * ((u0 ^^^ d_lo) % 8 / 4)
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH_eq : 2 ^ (k - 3) = H := rfl
  rw [hQ_eq] at hu0 hv0; rw [hH_eq] at hdH
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [show m = q + 1 by omega, Nat.pow_succ]
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [show r = m + 1 by omega, Nat.pow_succ]
  have hdx3_lt : d_x3 < 2 := Nat.div_lt_of_lt_mul (by rw [hH2Q] at hdH; omega)
  have hdlo_lt : d_lo < Q2 := Nat.mod_lt d (Nat.two_pow_pos q)
  have hd_split : d = d_lo + Q2 * d_x3 := by dsimp only [d_lo, d_x3]; have := Nat.div_add_mod d Q2; omega
  have h4Q : 4 ∣ Q2 := ⟨2 ^ (k - 6), by show 2 ^ q = 4 * 2 ^ (k - 6); rw [show q = (k - 6) + 2 by omega, Nat.pow_add]; grind⟩
  have hdlo4 : d_lo % 4 = d0 + 2 * d1 := by
    rcases h4Q with ⟨q4, hq4⟩
    have : d = d_lo + 4 * (q4 * d_x3) := by rw [hq4] at hd_split; grind
    dsimp only [d0, d1]; omega
  have hvu4 : (v0 ^^^ d_lo) % 4 = xor2 (v0 % 4) (d0 + 2 * d1) := by rw [xor_mod4_eq_xor2, hdlo4]
  have huu4 : (u0 ^^^ d_lo) % 4 = xor2 (u0 % 4) (d0 + 2 * d1) := by rw [xor_mod4_eq_xor2, hdlo4]
  have hF_rel : ∀ x2 y2, x2 < 2 → y2 < 2 →
      Fmode k d d sig tv ((u0 + Q2 * x3) + H * x2) ((v0 + Q2 * y3) + H * y2) =
      pm1 c * modeVal16
        ((P0 + (x3 + 2 * x2) * (1 + 2 * (v0 % 4)) + (y3 + 2 * y2) * (1 + 2 * (u0 % 4))) % 16)
        ((P1 + (xor1 x3 d_x3 + 2 * x2) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) +
               (xor1 y3 d_x3 + 2 * y2) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16) sig tv := by
    intro x2 y2 hx2 hy2
    rw [Fmode_eq_modeVal16 k d d sig tv _ _ (by omega)]
    have hadd_u : (u0 + Q2 * x3) + H * x2 = u0 + Q2 * (x3 + 2 * x2) := by rw [hH2Q]; grind
    have hadd_v : (v0 + Q2 * y3) + H * y2 = v0 + Q2 * (y3 + 2 * y2) := by rw [hH2Q]; grind
    have hxu : (u0 + Q2 * (x3 + 2 * x2)) ^^^ d = (u0 ^^^ d_lo) + Q2 * (xor1 x3 d_x3 + 2 * x2) := by
      calc (u0 + Q2 * (x3 + 2 * x2)) ^^^ d
          = (u0 + Q2 * (x3 + 2 * x2)) ^^^ (d_lo + Q2 * d_x3) := by rw [← hd_split]
        _ = (u0 ^^^ d_lo) + Q2 * ((x3 + 2 * x2) ^^^ d_x3) := xor_add_mul_pow (r := q) hu0 hdlo_lt
        _ = (u0 ^^^ d_lo) + Q2 * (xor1 x3 d_x3 + 2 * x2) := by
            congr 2; unfold xor1
            rcases lt2_cases_e hx3 with rfl | rfl <;> rcases lt2_cases_e hx2 with rfl | rfl <;>
            rcases lt2_cases_e hdx3_lt with hdx | hdx <;> rw [hdx] <;> decide
    have hxv : (v0 + Q2 * (y3 + 2 * y2)) ^^^ d = (v0 ^^^ d_lo) + Q2 * (xor1 y3 d_x3 + 2 * y2) := by
      calc (v0 + Q2 * (y3 + 2 * y2)) ^^^ d
          = (v0 + Q2 * (y3 + 2 * y2)) ^^^ (d_lo + Q2 * d_x3) := by rw [← hd_split]
        _ = (v0 ^^^ d_lo) + Q2 * ((y3 + 2 * y2) ^^^ d_x3) := xor_add_mul_pow (r := q) hv0 hdlo_lt
        _ = (v0 ^^^ d_lo) + Q2 * (xor1 y3 d_x3 + 2 * y2) := by
            congr 2; unfold xor1
            rcases lt2_cases_e hy3 with rfl | rfl <;> rcases lt2_cases_e hy2 with rfl | rfl <;>
            rcases lt2_cases_e hdx3_lt with hdx | hdx <;> rw [hdx] <;> decide
    rw [hadd_u, hadd_v, hxu, hxv,
        P4_val_shift_Q2 k u0 v0 (x3 + 2 * x2) (y3 + 2 * y2) hk,
        P4_val_shift_Q2 k (u0 ^^^ d_lo) (v0 ^^^ d_lo) (xor1 x3 d_x3 + 2 * x2) (xor1 y3 d_x3 + 2 * y2) hk]
    have h8_split : ∀ z X Y, (X + 2 * Y) * (1 + 2 * (z % 8)) % 16 =
        ((X + 2 * Y) * (1 + 2 * (z % 4)) + 8 * (X * (z % 8 / 4))) % 16 := by
      intro z X Y
      have h16 : (X + 2 * Y) * (1 + 2 * (z % 8)) =
          (X + 2 * Y) * (1 + 2 * (z % 4)) + 8 * (X * (z % 8 / 4)) + 16 * (Y * (z % 8 / 4)) := by
        have hz8 : z % 8 = z % 4 + 4 * (z % 8 / 4) := by omega
        conv => lhs; rw [hz8]
        exact Int.ofNat.inj (by push_cast; exact h8_split_id_e (z % 4) (z % 8 / 4) X Y)
      rw [h16]; omega
    have hV0_sh : (P0 + (x3 + 2 * x2) * (1 + 2 * (v0 % 8)) + (y3 + 2 * y2) * (1 + 2 * (u0 % 8))) % 16 / 2 =
        (((P0 + (x3 + 2 * x2) * (1 + 2 * (v0 % 4)) + (y3 + 2 * y2) * (1 + 2 * (u0 % 4))) % 16 / 2) +
          4 * (x3 * (v0 % 8 / 4) + y3 * (u0 % 8 / 4))) % 8 := by
      have h1 := h8_split v0 x3 x2; have h2 := h8_split u0 y3 y2; omega
    have hV1_sh : (P1 + (xor1 x3 d_x3 + 2 * x2) * (1 + 2 * ((v0 ^^^ d_lo) % 8)) +
          (xor1 y3 d_x3 + 2 * y2) * (1 + 2 * ((u0 ^^^ d_lo) % 8))) % 16 / 2 =
        (((P1 + (xor1 x3 d_x3 + 2 * x2) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) +
               (xor1 y3 d_x3 + 2 * y2) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16 / 2) +
          4 * (xor1 x3 d_x3 * ((v0 ^^^ d_lo) % 8 / 4) + xor1 y3 d_x3 * ((u0 ^^^ d_lo) % 8 / 4))) % 8 := by
      have h1 := h8_split (v0 ^^^ d_lo) (xor1 x3 d_x3) x2
      have h2 := h8_split (u0 ^^^ d_lo) (xor1 y3 d_x3) y2
      rw [hvu4] at h1; rw [huu4] at h2; omega
    unfold modeVal16; dsimp only [P0, P1] at hV0_sh hV1_sh ⊢
    rw [hV0_sh, hV1_sh]
    rw [modeVal8_add4_shift_e _ _ _ _ sig tv (by omega) (by omega)]
    congr 1; dsimp only [c]; congr 1; omega
  have hu_H : u0 + Q2 * x3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hu0 hx3; omega
  have hv_H : v0 + Q2 * y3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hv0 hy3; omega
  have h11 : Fmode k d d sig tv ((u0 + Q2 * x3) + H) ((v0 + Q2 * y3) + H) =
      Fmode k d d sig tv (u0 + Q2 * x3) (v0 + Q2 * y3) := by
    have hx : (u0 + Q2 * x3) + H = (u0 + Q2 * x3) ^^^ H := by
      have := xor_add_mul_pow (r := m) (a1 := u0 + Q2 * x3) (b1 := 0) (a2 := 0) (b2 := 1) hu_H (Nat.two_pow_pos m)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
    have hy : (v0 + Q2 * y3) + H = (v0 + Q2 * y3) ^^^ H := by
      have := xor_add_mul_pow (r := m) (a1 := v0 + Q2 * y3) (b1 := 0) (a2 := 0) (b2 := 1) hv_H (Nat.two_pow_pos m)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
    rw [hx, hy]; exact Fmode_diag_sec_HH k d sig _ _ (by omega) hdH hsig (by change _ < R; rw [hR2H]; omega) (by change _ < R; rw [hR2H]; omega)
  have h01 : Fmode k d d sig tv (u0 + Q2 * x3) ((v0 + Q2 * y3) + H) =
      Fmode k d d sig tv ((u0 + Q2 * x3) + H) (v0 + Q2 * y3) := by
    have hx : u0 + Q2 * x3 = ((u0 + Q2 * x3) + H) ^^^ H := by
      have := xor_add_mul_pow (r := m) (a1 := u0 + Q2 * x3) (b1 := 1) (a2 := 0) (b2 := 1) hu_H (Nat.two_pow_pos m)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.xor_self, Nat.mul_one] at this; exact this.symm
    have hy : (v0 + Q2 * y3) + H = (v0 + Q2 * y3) ^^^ H := by
      have := xor_add_mul_pow (r := m) (a1 := v0 + Q2 * y3) (b1 := 0) (a2 := 0) (b2 := 1) hv_H (Nat.two_pow_pos m)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
    conv => lhs; rw [hx, hy]
    exact Fmode_diag_sec_HH k d sig _ _ (by omega) hdH hsig (by change _ < R; rw [hR2H]; omega) (by change _ < R; rw [hR2H]; omega)
  have hf00 := hF_rel 0 0 (by decide) (by decide)
  have hf10 := hF_rel 1 0 (by decide) (by decide)
  have hf01 := hF_rel 0 1 (by decide) (by decide)
  have hf11 := hF_rel 1 1 (by decide) (by decide)
  have hsum_eq : 2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3) =
      pm1 (bH * (0 + 0)) * Fmode k d d sig tv ((u0 + Q2 * x3) + H * 0) ((v0 + Q2 * y3) + H * 0) +
      pm1 (bH * (1 + 0)) * Fmode k d d sig tv ((u0 + Q2 * x3) + H * 1) ((v0 + Q2 * y3) + H * 0) +
      pm1 (bH * (0 + 1)) * Fmode k d d sig tv ((u0 + Q2 * x3) + H * 0) ((v0 + Q2 * y3) + H * 1) +
      pm1 (bH * (1 + 1)) * Fmode k d d sig tv ((u0 + Q2 * x3) + H * 1) ((v0 + Q2 * y3) + H * 1) := by
    dsimp only [tv, d0, H, m] at h11 h01
    unfold Sdiag; dsimp only [H, m, tv, d0]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, h11, h01]
    rcases lt2_cases_e hbH with rfl | rfl <;>
      simp only [Nat.zero_mul, Nat.one_mul, show pm1 0 = 1 by decide, show pm1 1 = -1 by decide,
        show pm1 2 = 1 by decide, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
        Int.one_mul, Int.neg_mul] <;> omega
  rw [hf00, hf10, hf01, hf11] at hsum_eq
  let Msum : Int :=
    pm1 (bH * (0 + 0)) * modeVal16 ((P0 + (x3 + 2 * 0) * (1 + 2 * (v0 % 4)) + (y3 + 2 * 0) * (1 + 2 * (u0 % 4))) % 16)
      ((P1 + (xor1 x3 d_x3 + 2 * 0) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) + (xor1 y3 d_x3 + 2 * 0) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16) sig tv +
    pm1 (bH * (1 + 0)) * modeVal16 ((P0 + (x3 + 2 * 1) * (1 + 2 * (v0 % 4)) + (y3 + 2 * 0) * (1 + 2 * (u0 % 4))) % 16)
      ((P1 + (xor1 x3 d_x3 + 2 * 1) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) + (xor1 y3 d_x3 + 2 * 0) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16) sig tv +
    pm1 (bH * (0 + 1)) * modeVal16 ((P0 + (x3 + 2 * 0) * (1 + 2 * (v0 % 4)) + (y3 + 2 * 1) * (1 + 2 * (u0 % 4))) % 16)
      ((P1 + (xor1 x3 d_x3 + 2 * 0) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) + (xor1 y3 d_x3 + 2 * 1) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16) sig tv +
    pm1 (bH * (1 + 1)) * modeVal16 ((P0 + (x3 + 2 * 1) * (1 + 2 * (v0 % 4)) + (y3 + 2 * 1) * (1 + 2 * (u0 % 4))) % 16)
      ((P1 + (xor1 x3 d_x3 + 2 * 1) * (1 + 2 * xor2 (v0 % 4) (d0 + 2 * d1)) + (xor1 y3 d_x3 + 2 * 1) * (1 + 2 * xor2 (u0 % 4) (d0 + 2 * d1))) % 16) sig tv
  have hdiag_eq : diagGenS d0 d1 d_x3 (u0 % 4) (v0 % 4) P0 P1 sig bH x3 y3 = Msum / 2 := rfl
  have h2S : 2 * Sdiag k d sig bH (u0 + Q2 * x3) (v0 + Q2 * y3) = pm1 c * Msum := by
    rw [hsum_eq]; dsimp only [Msum]; exact pull_c_4sum_e _ _ _ _ _ _ _ _ _
  rw [hdiag_eq]
  apply natAbs_mod2_of_two_mul
  rcases pm1_cases_e c with hc | hc <;> rw [hc] at h2S
  · left; simp only [Int.one_mul] at h2S; exact h2S
  · right; simp only [Int.neg_mul, Int.one_mul] at h2S; exact h2S

private theorem pair_G_dvd_8K (rq : Nat) (K : Int) (h1 h2 : Nat → Int)
    (h256 : 16 * (16 * (2 ^ rq : Int)) = 8 * K)
    (hmod : ∀ y, y < 2 ^ rq → (2 : Int) ∣ (h2 y - h1 y)) :
    let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
    (8 * K) ∣ (sumInt (2 ^ rq) (fun b => G (32 * wht rq h1 b)) +
               sumInt (2 ^ rq) (fun b => G (32 * wht rq h2 b))) := by
  dsimp only
  let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
  by_cases hev : (2 : Int) ∣ wht rq h1 0
  · have hev2 : (2 : Int) ∣ wht rq h2 0 := by
      have hd : (2 : Int) ∣ (wht rq h2 0 - wht rq h1 0) := by
        unfold wht; rw [← sumInt_sub]; apply sumInt_dvd; intro y hy
        rw [chi_zero_left, Int.mul_one, Int.mul_one]; exact hmod y hy
      rcases hev with ⟨a, ha⟩; rcases hd with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
    have hG_ev : ∀ h : Nat → Int, (2 : Int) ∣ wht rq h 0 →
        sumInt (2 ^ rq) (fun b => G (32 * wht rq h b)) = 16 * sumInt (2 ^ rq) (fun b => wht rq h b ^ 4) := by
      intro h hh; rw [← sumInt_mul_left]; apply sumInt_congr; intro b _
      have h2b : (2 : Int) ∣ wht rq h b := by
        rcases two_dvd_wht_sub_wht0 rq h b with ⟨u, hu⟩; rcases hh with ⟨v, hv⟩; exact ⟨u + v, by omega⟩
      rcases h2b with ⟨q2, hq2⟩; dsimp only [G]; rw [hq2]
      have h1' : (32 * (2 * q2) / 32) % 2 = 0 := by omega
      have h2' : 32 * (2 * q2) / 16 = 4 * q2 := by omega
      simp only [h1', h2', ne_eq, not_true_eq_false, ↓reduceIte]; exact pow4_2q_e q2
    rw [hG_ev h1 hev, hG_ev h2 hev2, ← Int.mul_add]
    rcases lemma_double_wht4_div_16N rq h1 hev with ⟨u1, hu1⟩
    rcases lemma_wht4_congr_mod2_even rq h1 h2 hev hmod with ⟨u2, hu2⟩
    rw [← h256]; exact ⟨u1 + u2, pair_combine_e _ _ _ u1 u2 hu1 hu2⟩
  · have hodd : wht rq h1 0 % 2 = 1 := by
      have : wht rq h1 0 % 2 ≠ 0 := fun h0 => hev (Int.dvd_of_emod_eq_zero h0); omega
    have hodd2 : wht rq h2 0 % 2 = 1 := by
      have hd : (2 : Int) ∣ (wht rq h2 0 - wht rq h1 0) := by
        unfold wht; rw [← sumInt_sub]; apply sumInt_dvd; intro y hy
        rw [chi_zero_left, Int.mul_one, Int.mul_one]; exact hmod y hy
      rcases hd with ⟨b, hb⟩; omega
    have hG_od : ∀ h : Nat → Int, wht rq h 0 % 2 = 1 →
        sumInt (2 ^ rq) (fun b => G (32 * wht rq h b)) = 16 * sumInt (2 ^ rq) (fun b => (wht rq h b ^ 2 - 1) ^ 2) := by
      intro h hh; rw [← sumInt_mul_left]; apply sumInt_congr; intro b _
      have hob : wht rq h b % 2 = 1 := by rcases two_dvd_wht_sub_wht0 rq h b with ⟨u, hu⟩; omega
      dsimp only [G]
      have h2' : 32 * wht rq h b / 32 = wht rq h b := by omega
      rw [h2']
      split
      · rfl
      · omega
    rw [hG_od h1 hodd, hG_od h2 hodd2, ← Int.mul_add]
    rcases lemma_odd_sum_sq_div_8N rq h1 hodd with ⟨u1, hu1⟩
    rcases lemma_wht4_congr_mod2_odd rq h1 h2 hodd hmod with ⟨u2, hu2⟩
    rw [← h256]; exact ⟨u1 + u2, pair_combine_e _ _ _ u1 u2 hu1 hu2⟩

private theorem diag_sec_E3_E4_generic (k d sig bH : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2)
    (hnspec : ¬ (d = 2 ^ (k - 4) - 1 ∨ d = 2 ^ (k - 4)))
    (hsig : sig < 2) (hbH : bH < 2) :
    let q := k - 4; let Q2 := 2 ^ q; let H := 2 ^ (k - 3); let K : Int := (2 : Int) ^ (2 * k - 6)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
    (8 * K) ∣ sumInt 2 (fun ax3 => sumInt 2 (fun ay3 =>
      sumInt Q2 (fun bu1 => sumInt Q2 (fun bv1 =>
        G (Wmode k d d sig tv ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH)))))) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let K : Int := (2 : Int) ^ (2 * k - 6); let d0 := d % 2; let d1 := d / 2 % 2
  let tv := if sig = 0 then d0 else 1 - d0
  let G : Int → Int := fun W => if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hH_eq] at hd2; rw [hQ_eq] at hnspec
  have hmq : m = q + 1 := by omega
  have hr : r = m + 1 := by omega
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [hmq, Nat.pow_succ]
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [hr, Nat.pow_succ]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hdH : d < H := by omega
  have hG0 : G 0 = 0 := by decide
  let d_x3 := d / Q2; let d_lo := d % Q2
  have hdx3_lt : d_x3 < 2 := Nat.div_lt_of_lt_mul (by rw [hH2Q] at hdH; omega)
  have hdlo_lt : d_lo < Q2 := Nat.mod_lt d (Nat.two_pow_pos q)
  have hd_sp : d = d_lo + Q2 * d_x3 := by dsimp only [d_lo, d_x3]; have := Nat.div_add_mod d Q2; omega
  have hdlo_ne0 : d_lo ≠ 0 := by
    intro h0; rcases lt2_cases_e hdx3_lt with hx | hx <;> rw [h0, hx] at hd_sp
    · omega
    · exact hnspec (Or.inr (by omega))
  have hdlo_neQ : d_lo ≠ Q2 - 1 := by
    intro hQ; rcases lt2_cases_e hdx3_lt with hx | hx <;> rw [hQ, hx] at hd_sp
    · exact hnspec (Or.inl (by omega))
    · rw [hH2Q] at hd2; omega
  let g_blk (ax3 ay3 u0 v0 : Nat) : Int :=
    Sdiag k d sig bH u0 v0 +
    signBit ax3 * Sdiag k d sig bH (u0 + Q2) v0 +
    signBit ay3 * Sdiag k d sig bH u0 (v0 + Q2) +
    signBit (ax3 + ay3) * Sdiag k d sig bH (u0 + Q2) (v0 + Q2)
  let h_blk (ax3 ay3 u0 v0 : Nat) : Int := g_blk ax3 ay3 u0 v0 / 2
  have hS_par_match : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
      (Sdiag k d sig bH u0 v0).natAbs % 2 = (Sdiag k d sig bH (u0 + Q2) (v0 + Q2)).natAbs % 2 ∧
      (Sdiag k d sig bH (u0 + Q2) v0).natAbs % 2 = (Sdiag k d sig bH u0 (v0 + Q2)).natAbs % 2 := by
    intro u0 v0 hu0 hv0
    have h00 := Sdiag_generic_abs_eq k d sig bH u0 v0 0 0 hk hdH hsig hbH hu0 hv0 (by decide) (by decide)
    have h10 := Sdiag_generic_abs_eq k d sig bH u0 v0 1 0 hk hdH hsig hbH hu0 hv0 (by decide) (by decide)
    have h01 := Sdiag_generic_abs_eq k d sig bH u0 v0 0 1 hk hdH hsig hbH hu0 hv0 (by decide) (by decide)
    have h11 := Sdiag_generic_abs_eq k d sig bH u0 v0 1 1 hk hdH hsig hbH hu0 hv0 (by decide) (by decide)
    dsimp only at h00 h10 h01 h11
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h00 h10 h01 h11
    have hL2a := thm_F_L2a_diag_generic d0 d1 d_x3 (u0 % 4) (v0 % 4) (P4_val k u0 v0 % 16)
      (P4_val k (u0 ^^^ d_lo) (v0 ^^^ d_lo) % 16) sig bH (by dsimp only [d0]; omega) (by dsimp only [d1]; omega) hdx3_lt hsig
    dsimp only at hL2a
    rw [h00, h11, h10, h01]
    exact parity_from_L2a hL2a.1 hL2a.2.2.2.2
  have hg_even : ∀ ax3 ay3 u0 v0, ax3 < 2 → ay3 < 2 → u0 < Q2 → v0 < Q2 →
      g_blk ax3 ay3 u0 v0 = 2 * h_blk ax3 ay3 u0 v0 := by
    intro ax3 ay3 u0 v0 hax3 hay3 hu0 hv0
    have ⟨hp1, hp2⟩ := hS_par_match u0 v0 hu0 hv0
    dsimp only [h_blk, g_blk]
    rcases lt2_cases_e hax3 with rfl | rfl <;> rcases lt2_cases_e hay3 with rfl | rfl <;>
      simp only [show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
        show signBit (1 + 1) = 1 by decide] <;> omega
  have hh_congr_00_11 : ∀ u0 v0, u0 < Q2 → v0 < Q2 → (2 : Int) ∣ (h_blk 1 1 u0 v0 - h_blk 0 0 u0 v0) := by
    intro u0 v0 hu0 hv0
    have ⟨hp1, hp2⟩ := hS_par_match u0 v0 hu0 hv0
    dsimp only [h_blk, g_blk]
    simp only [show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
      show signBit (1 + 1) = 1 by decide]
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hh_congr_10_01 : ∀ u0 v0, u0 < Q2 → v0 < Q2 → (2 : Int) ∣ (h_blk 1 0 u0 v0 - h_blk 0 1 u0 v0) := by
    intro u0 v0 hu0 hv0
    have ⟨hp1, hp2⟩ := hS_par_match u0 v0 hu0 hv0
    dsimp only [h_blk, g_blk]
    simp only [show signBit 0 = 1 by decide, show signBit 1 = -1 by decide]
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hW_hblk : ∀ ax3 ay3 bu1 bv1, ax3 < 2 → ay3 < 2 → bu1 < Q2 → bv1 < Q2 →
      Wmode k d d sig tv ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH) =
      4 * wht2D q (h_blk ax3 ay3) bu1 bv1 := by
    intro ax3 ay3 bu1 bv1 hax3 hay3 hbu1 hbv1
    have hbu_H : bu1 + Q2 * ax3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hbu1 hax3; omega
    have hbv_H : bv1 + Q2 * ay3 < H := by rw [hH2Q]; have := add_mul_lt_two_mul_e hbv1 hay3; omega
    have hbu_R : (bu1 + Q2 * ax3) + H * bH < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu_H hbH; omega
    have hbv_R : (bv1 + Q2 * ay3) + H * bH < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv_H hbH; omega
    have hW_S := Wmode_diag_sec_split k d sig ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH)
      (by omega) hdH hsig hbu_R hbv_R
    dsimp only at hW_S
    rw [hH_eq, add_mul_pow_div hbu_H, add_mul_pow_div hbv_H, add_mul_pow_mod hbu_H, add_mul_pow_mod hbv_H] at hW_S
    simp only [↓reduceIte] at hW_S; rw [hW_S]
    unfold wht2D; rw [hH_eq, hH2Q, sumInt2D_mul_split_e, ← sumInt_mul_left, ← sumInt_mul_left]
    apply sumInt_congr; intro u0 hu0; rw [← sumInt_mul_left, ← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
    have hchi_u : ∀ x3, x3 < 2 → chi m (bu1 + Q2 * ax3) (u0 + Q2 * x3) = chi q bu1 u0 * signBit (ax3 * x3) := by
      intro x3 hx3
      have := chi_add_split q 1 bu1 ax3 u0 x3 hbu1 hu0
      rw [← hmq] at this; rw [this]; congr 1
      rw [chi_bit0 1 ax3 x3 (by decide) hax3, Nat.mod_eq_of_lt hx3]
    have hchi_v : ∀ y3, y3 < 2 → chi m (bv1 + Q2 * ay3) (v0 + Q2 * y3) = chi q bv1 v0 * signBit (ay3 * y3) := by
      intro y3 hy3
      have := chi_add_split q 1 bv1 ay3 v0 y3 hbv1 hv0
      rw [← hmq] at this; rw [this]; congr 1
      rw [chi_bit0 1 ay3 y3 (by decide) hay3, Nat.mod_eq_of_lt hy3]
    simp only [sumInt, Int.zero_add]
    rw [hchi_u 0 (by decide), hchi_u 1 (by decide), hchi_v 0 (by decide), hchi_v 1 (by decide)]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show signBit 0 = 1 by decide]
    rw [gblk_wht_4term]
    have h2h := hg_even ax3 ay3 u0 v0 hax3 hay3 hu0 hv0
    dsimp only [g_blk] at h2h; rw [signBit_add ax3 ay3] at h2h
    exact hblk_wht_2mul _ _ _ _ h2h
  have hSdiag_sym := Sdiag_symm k d sig bH (by omega) hdH hsig
  have hh_sym : ∀ ax3 ay3, ax3 < 2 → ay3 < 2 →
      (∀ u0 v0, u0 < Q2 → v0 < Q2 → h_blk ax3 ay3 (u0 ^^^ (Q2 - 1)) v0 = signBit (sig + bH + ax3) * h_blk ax3 ay3 u0 v0) ∧
      (∀ u0 v0, u0 < Q2 → v0 < Q2 → h_blk ax3 ay3 u0 (v0 ^^^ (Q2 - 1)) = signBit (sig + bH + ay3) * h_blk ax3 ay3 u0 v0) ∧
      (∀ u0 v0, u0 < Q2 → v0 < Q2 → h_blk ax3 ay3 (u0 ^^^ d_lo) (v0 ^^^ d_lo) = signBit (sig * tv + d_x3 * (ax3 + ay3)) * h_blk ax3 ay3 u0 v0) := by
    intro ax3 ay3 hax3 hay3
    have hH1 : H - 1 = (Q2 - 1) + Q2 * 1 := by rw [hH2Q]; omega
    have hdiv2_eq : ∀ a b e : Int, a = 2 * (a / 2) → b = 2 * (b / 2) → a = e * b → a / 2 = e * (b / 2) := by
      intro a b e ha hb hab; rw [ha, hb] at hab
      have : 2 * (a / 2) = 2 * (e * (b / 2)) := by rw [hab, Int.mul_left_comm]
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro u0 v0 hu0 hv0
      apply hdiv2_eq _ _ _ (hg_even ax3 ay3 _ v0 hax3 hay3 (xor_lt_two_pow hu0 (by omega)) hv0)
        (hg_even ax3 ay3 u0 v0 hax3 hay3 hu0 hv0)
      dsimp only [g_blk]
      have hx1 : u0 ^^^ (Q2 - 1) = (u0 + Q2) ^^^ (H - 1) := by
        rw [hH1]; have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := 1) (a2 := Q2 - 1) (b2 := 1) hu0 (by omega)
        simp only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] at this ⊢; exact this.symm
      have hx2 : (u0 ^^^ (Q2 - 1)) + Q2 = u0 ^^^ (H - 1) := by
        rw [hH1]; have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := 0) (a2 := Q2 - 1) (b2 := 1) hu0 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.mul_one] at this ⊢; exact this.symm
      have hu0_H : u0 < H := by rw [hH2Q]; omega
      have hv0_H : v0 < H := by rw [hH2Q]; omega
      have hu1_H : u0 + Q2 < H := by rw [hH2Q]; omega
      have hv1_H : v0 + Q2 < H := by rw [hH2Q]; omega
      rw [hx2, hx1,
          hSdiag_sym.1 (u0 + Q2) v0 hu1_H hv0_H,
          hSdiag_sym.1 u0 v0 hu0_H hv0_H,
          hSdiag_sym.1 (u0 + Q2) (v0 + Q2) hu1_H hv1_H,
          hSdiag_sym.1 u0 (v0 + Q2) hu0_H hv1_H,
          signBit_add (sig + bH) ax3, signBit_add ax3 ay3]
      exact gblk_sym_u_arith (signBit_sq ax3)
    · intro u0 v0 hu0 hv0
      apply hdiv2_eq _ _ _ (hg_even ax3 ay3 u0 _ hax3 hay3 hu0 (xor_lt_two_pow hv0 (by omega)))
        (hg_even ax3 ay3 u0 v0 hax3 hay3 hu0 hv0)
      dsimp only [g_blk]
      have hy1 : v0 ^^^ (Q2 - 1) = (v0 + Q2) ^^^ (H - 1) := by
        rw [hH1]; have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := 1) (a2 := Q2 - 1) (b2 := 1) hv0 (by omega)
        simp only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] at this ⊢; exact this.symm
      have hy2 : (v0 ^^^ (Q2 - 1)) + Q2 = v0 ^^^ (H - 1) := by
        rw [hH1]; have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := 0) (a2 := Q2 - 1) (b2 := 1) hv0 (by omega)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.mul_one] at this ⊢; exact this.symm
      have hu0_H : u0 < H := by rw [hH2Q]; omega
      have hv0_H : v0 < H := by rw [hH2Q]; omega
      have hu1_H : u0 + Q2 < H := by rw [hH2Q]; omega
      have hv1_H : v0 + Q2 < H := by rw [hH2Q]; omega
      rw [hy2, hy1,
          hSdiag_sym.2.1 u0 (v0 + Q2) hu0_H hv1_H,
          hSdiag_sym.2.1 (u0 + Q2) (v0 + Q2) hu1_H hv1_H,
          hSdiag_sym.2.1 u0 v0 hu0_H hv0_H,
          hSdiag_sym.2.1 (u0 + Q2) v0 hu1_H hv0_H,
          signBit_add (sig + bH) ay3, signBit_add ax3 ay3]
      exact gblk_sym_v_arith (signBit_sq ay3)
    · intro u0 v0 hu0 hv0
      apply hdiv2_eq _ _ _ (hg_even ax3 ay3 _ _ hax3 hay3 (xor_lt_two_pow hu0 hdlo_lt) (xor_lt_two_pow hv0 hdlo_lt))
        (hg_even ax3 ay3 u0 v0 hax3 hay3 hu0 hv0)
      dsimp only [g_blk]
      have hu0_H : u0 < H := by rw [hH2Q]; omega
      have hv0_H : v0 < H := by rw [hH2Q]; omega
      have hu1_H : u0 + Q2 < H := by rw [hH2Q]; omega
      have hv1_H : v0 + Q2 < H := by rw [hH2Q]; omega
      rcases lt2_cases_e hdx3_lt with hdx | hdx
      · have hd_eq : d = d_lo := by rw [hd_sp, hdx]; omega
        have hxu : (u0 ^^^ d_lo) + Q2 = (u0 + Q2) ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := 1) (a2 := d_lo) (b2 := 0) hu0 hdlo_lt
          simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this.symm
        have hxv : (v0 ^^^ d_lo) + Q2 = (v0 + Q2) ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := 1) (a2 := d_lo) (b2 := 0) hv0 hdlo_lt
          simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this.symm
        rw [hdx, Nat.zero_mul, Nat.add_zero, hxu, hxv, ← hd_eq,
            hSdiag_sym.2.2 u0 v0 hu0_H hv0_H,
            hSdiag_sym.2.2 (u0 + Q2) v0 hu1_H hv0_H,
            hSdiag_sym.2.2 u0 (v0 + Q2) hu0_H hv1_H,
            hSdiag_sym.2.2 (u0 + Q2) (v0 + Q2) hu1_H hv1_H,
            signBit_add ax3 ay3]
        exact gblk_sym_d0_arith _ _ _ _ _ _ _
      · have hd_eq : d = d_lo + Q2 * 1 := by rw [hd_sp, hdx]
        have hx0 : u0 ^^^ d_lo = (u0 + Q2) ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := 1) (a2 := d_lo) (b2 := 1) hu0 hdlo_lt
          simpa only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] using this.symm
        have hx1 : (u0 ^^^ d_lo) + Q2 = u0 ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := u0) (b1 := 0) (a2 := d_lo) (b2 := 1) hu0 hdlo_lt
          simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.mul_one] using this.symm
        have hy0 : v0 ^^^ d_lo = (v0 + Q2) ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := 1) (a2 := d_lo) (b2 := 1) hv0 hdlo_lt
          simpa only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] using this.symm
        have hy1 : (v0 ^^^ d_lo) + Q2 = v0 ^^^ d := by
          rw [hd_eq]; have := xor_add_mul_pow (r := q) (a1 := v0) (b1 := 0) (a2 := d_lo) (b2 := 1) hv0 hdlo_lt
          simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.mul_one] using this.symm
        rw [hdx, Nat.one_mul, hx1, hx0, hy1, hy0,
            hSdiag_sym.2.2 (u0 + Q2) (v0 + Q2) hu1_H hv1_H,
            hSdiag_sym.2.2 u0 (v0 + Q2) hu0_H hv1_H,
            hSdiag_sym.2.2 (u0 + Q2) v0 hu1_H hv0_H,
            hSdiag_sym.2.2 u0 v0 hu0_H hv0_H,
            signBit_add (sig * tv) (ax3 + ay3), signBit_add ax3 ay3]
        exact gblk_sym_d1_arith (signBit_sq ax3) (signBit_sq ay3)
  let s1 := Q2 - 1; let s2 := Q2 * (Q2 - 1); let s3 := d_lo + Q2 * d_lo
  have h2q : 2 ^ (2 * q) = Q2 * Q2 := by rw [Nat.two_mul, Nat.pow_add]
  have hs1 : s1 < 2 ^ (2 * q) := by rw [h2q]; exact Nat.lt_of_lt_of_le (by omega : Q2 - 1 < Q2) (Nat.le_mul_of_pos_right Q2 (by omega))
  have hs2 : s2 < 2 ^ (2 * q) := by rw [h2q]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hs3 : s3 < 2 ^ (2 * q) := by rw [h2q]; exact add_mul_lt_sq hdlo_lt hdlo_lt
  have hne1 : s1 ≠ 0 := by omega
  have hne2 : s2 ≠ 0 ∧ s2 ≠ s1 := ⟨Nat.mul_ne_zero (by omega) (by omega), fun heq => by
    have : Q2 ≤ Q2 * (Q2 - 1) := Nat.le_mul_of_pos_right Q2 (by omega); omega⟩
  have hne3 : s3 ≠ 0 ∧ s3 ≠ s1 ∧ s3 ≠ s2 ∧ s3 ≠ s1 ^^^ s2 := by
    refine ⟨by dsimp only [s3]; omega, ?_, ?_, ?_⟩
    · intro heq; have := congrArg (· / Q2) heq
      rw [add_mul_pow_div hdlo_lt, Nat.div_eq_of_lt (by omega : Q2 - 1 < Q2)] at this; omega
    · intro heq; have := congrArg (· % Q2) heq
      rw [add_mul_pow_mod hdlo_lt, Nat.mul_mod_right] at this; omega
    · intro heq
      have hs12 : s1 ^^^ s2 = (Q2 - 1) + Q2 * (Q2 - 1) := by
        have := xor_add_mul_pow (r := q) (a1 := Q2 - 1) (b1 := 0) (a2 := 0) (b2 := Q2 - 1) (by omega) (Nat.two_pow_pos q)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at this; exact this
      rw [hs12] at heq; have := congrArg (· % Q2) heq
      rw [add_mul_pow_mod hdlo_lt, add_mul_pow_mod (by omega : Q2 - 1 < Q2)] at this; omega
  rcases wht_three_symm_transversal (2 * q) s1 s2 s3 (by omega) hs1 hs2 hs3 hne1 hne2 hne3 with ⟨emb, hemb, hspec⟩
  let rq := 2 * q - 3
  have hblk_red : ∀ ax3 ay3, ax3 < 2 → ay3 < 2 →
      sumInt Q2 (fun bu1 => sumInt Q2 (fun bv1 =>
        G (Wmode k d d sig tv ((bu1 + Q2 * ax3) + H * bH) ((bv1 + Q2 * ay3) + H * bH)))) =
      sumInt (2 ^ rq) (fun b => G (32 * wht rq (fun y => pack2D q (h_blk ax3 ay3) (emb y)) b)) := by
    intro ax3 ay3 hax3 hay3
    rw [sumInt_congr (fun bu1 hbu1 => sumInt_congr (fun bv1 hbv1 => by rw [hW_hblk ax3 ay3 bu1 bv1 hax3 hay3 hbu1 hbv1]))]
    have h1d : sumInt Q2 (fun bu1 => sumInt Q2 (fun bv1 => G (4 * wht2D q (h_blk ax3 ay3) bu1 bv1))) =
        sumInt (2 ^ (2 * q)) (fun b => G (4 * wht (2 * q) (pack2D q (h_blk ax3 ay3)) b)) := by
      conv => rhs; rw [h2q, sumInt_mul_split, sumInt_swap]
      apply sumInt_congr; intro bu1 hbu1; apply sumInt_congr; intro bv1 _
      rw [wht2D_eq_wht q _ bu1 bv1 hbu1]
    rw [h1d]
    have hsy := hh_sym ax3 ay3 hax3 hay3
    have hmod_xor : ∀ x a b, x < 2 ^ (2 * q) → a < Q2 → b < Q2 →
        (x ^^^ (a + Q2 * b)) % Q2 = (x % Q2) ^^^ a ∧ (x ^^^ (a + Q2 * b)) / Q2 = (x / Q2) ^^^ b := by
      intro x a b hx ha hb
      have hx_eq : x = x % Q2 + Q2 * (x / Q2) := by have := Nat.div_add_mod x Q2; omega
      have hxm : x % Q2 < Q2 := Nat.mod_lt x (Nat.two_pow_pos q)
      have hxr := xor_add_mul_pow (r := q) (b1 := x / Q2) (b2 := b) hxm ha
      rw [← hx_eq] at hxr; rw [hxr]
      exact ⟨add_mul_pow_mod (xor_lt_two_pow hxm ha), add_mul_pow_div (xor_lt_two_pow hxm ha)⟩
    have hsp := (hspec (signBit (sig + bH + ax3)) (signBit (sig + bH + ay3)) (signBit (sig * tv + d_x3 * (ax3 + ay3)))
      (signBit_cases _) (signBit_cases _) (signBit_cases _) (pack2D q (h_blk ax3 ay3))
      (fun x hx => by
        unfold pack2D; have hm := hmod_xor x (Q2 - 1) 0 hx (by omega) (Nat.two_pow_pos q)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] at hm
        rw [hm.1, hm.2]; exact hsy.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos q)) (by rw [h2q] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
      (fun x hx => by
        unfold pack2D; have hm := hmod_xor x 0 (Q2 - 1) hx (Nat.two_pow_pos q) (by omega)
        simp only [Nat.zero_add, Nat.xor_zero] at hm
        rw [hm.1, hm.2]; exact hsy.2.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos q)) (by rw [h2q] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
      (fun x hx => by
        unfold pack2D; have hm := hmod_xor x d_lo d_lo hx hdlo_lt hdlo_lt
        rw [hm.1, hm.2]; exact hsy.2.2 _ _ (Nat.mod_lt x (Nat.two_pow_pos q)) (by rw [h2q] at hx; exact Nat.div_lt_of_lt_mul (by omega)))).2.1
      (fun z => G (4 * z)) (by simp [hG0])
    rw [hsp]; apply sumInt_congr; intro b _
    change G (4 * (8 * wht rq (fun y => pack2D q (h_blk ax3 ay3) (emb y)) b)) =
      G (32 * wht rq (fun y => pack2D q (h_blk ax3 ay3) (emb y)) b)
    congr 1; omega
  have h256_eq : 16 * (16 * (2 ^ rq : Int)) = 8 * K := by
    dsimp only [rq, q, K]
    have h16 : (16 : Int) = 2 ^ 4 := rfl; have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h16, h8, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  simp only [sumInt, Int.zero_add]
  rw [hblk_red 0 0 (by decide) (by decide), hblk_red 0 1 (by decide) (by decide),
      hblk_red 1 0 (by decide) (by decide), hblk_red 1 1 (by decide) (by decide), s4_combine_e]
  have hA := pair_G_dvd_8K rq K (fun y => pack2D q (h_blk 0 0) (emb y)) (fun y => pack2D q (h_blk 1 1) (emb y)) h256_eq (by
    intro y hy; have hx := hemb y hy; unfold pack2D
    exact hh_congr_00_11 _ _ (Nat.mod_lt _ (Nat.two_pow_pos q)) (by rw [h2q] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
  have hB := pair_G_dvd_8K rq K (fun y => pack2D q (h_blk 0 1) (emb y)) (fun y => pack2D q (h_blk 1 0) (emb y)) h256_eq (by
    intro y hy; have hx := hemb y hy; unfold pack2D
    exact hh_congr_10_01 _ _ (Nat.mod_lt _ (Nat.two_pow_pos q)) (by rw [h2q] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
  rcases hA with ⟨uA, huA⟩; rcases hB with ⟨uB, huB⟩
  exact ⟨uA + uB, by rw [huA, huB, Int.mul_add]⟩

/-- **UNIVERSAL `8 * K ∣ E_3, E_4` ON EVERY HALF-SPACE `(d, sig, bH)` (`ALL k ≥ 7`, `1 ≤ d ≤ H - 2`)**. -/
theorem diag_sec_E3_E4_halfspace (k d sig bH : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2) (hbH : bH < 2) :
    let H := 2 ^ (k - 3); let K : Int := (2 : Int) ^ (2 * k - 6)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    (8 * K) ∣ sumInt H (fun bu0 => sumInt H (fun bv0 =>
      let W := Wmode k d d sig tv (bu0 + H * bH) (bv0 + H * bH)
      if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4)) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let m := k - 3; let H := 2 ^ m
  have hH2Q : H = Q2 * 2 := by show 2 ^ m = 2 ^ q * 2; rw [show m = q + 1 by omega, Nat.pow_succ]
  change (8 * (2 : Int) ^ (2 * k - 6)) ∣ sumInt H (fun bu0 => sumInt H (fun bv0 => _))
  rw [hH2Q, sumInt2D_outer_split_e]
  by_cases hspec_d : d = 2 ^ (k - 4) - 1 ∨ d = 2 ^ (k - 4)
  · exact diag_sec_E3_E4_special k d sig bH hk hspec_d hsig hbH
  · exact diag_sec_E3_E4_generic k d sig bH hk hd1 hd2 hspec_d hsig hbH

-- ============================================================================
-- SECTION 3: EXACT PARSEVAL `E_1` EVALUATION ON EVERY INTERIOR DIAGONAL `d`
-- ============================================================================

private theorem diag_surv_cnt_half (k d sig bH : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2) (hbH : bH < 2) :
    let H := 2 ^ (k - 3); let K : Int := (2 : Int) ^ (2 * k - 6)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    sumInt H (fun bu0 => sumInt H (fun bv0 =>
      if isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) then (1 : Int) else 0)) = K / 8 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let K : Int := (2 : Int) ^ (2 * k - 6); let d0 := d % 2; let tv := if sig = 0 then d0 else 1 - d0
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  rw [hH_eq] at hd2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hdH : d < H := by omega
  have hH2 : (H : Int) * (H : Int) = K := by dsimp only [H, m, K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  have hR1 : R - 1 = (H - 1) + H * 1 := by omega
  have hchi_R1 : ∀ u0, u0 < H → chi r (u0 + H * bH) (R - 1) = chi m u0 (H - 1) * signBit bH := by
    intro u0 hu0; rw [hR1]
    have := chi_add_split m 1 u0 bH (H - 1) 1 hu0 (by omega)
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 bH 1 (by decide) hbH, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
  have hchi_d : ∀ u0, u0 < H → chi r (u0 + H * bH) d = chi m u0 d := by
    intro u0 hu0; have hd_eq : d = d + H * 0 := by omega
    conv => lhs; rw [hd_eq]
    have := chi_add_split m 1 u0 bH d 0 hu0 hdH
    rw [← hr] at this; rw [this, chi_zero_right, Int.mul_one]
  have hst_R : signBit (tv + d0) = signBit sig := by
    dsimp only [tv, d0]; rcases lt2_cases_e hsig with rfl | rfl
    · simp only [↓reduceIte]; rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]
  have h8 : 8 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
      if isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) then (1 : Int) else 0)) = K := by
    rw [← sumInt_mul_left]
    have hpt : ∀ bu0 bv0, bu0 < H → bv0 < H →
        8 * (if isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) then (1 : Int) else 0) =
        (1 + signBit (sig + bH) * chi m bu0 (H - 1)) *
        (1 + signBit (sig + bH) * chi m bv0 (H - 1)) *
        (1 + signBit (sig * tv) * chi m bu0 d * chi m bv0 d) := by
      intro bu0 bv0 hbu0 hbv0
      have hS_iff : isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) ↔
          chi m bu0 (H - 1) = signBit (sig + bH) ∧ chi m bv0 (H - 1) = signBit (sig + bH) ∧
          chi m bu0 d * chi m bv0 d = signBit (sig * tv) := by
        unfold isSurvG8; dsimp only
        rw [hchi_R1 bu0 hbu0, hchi_R1 bv0 hbv0, hchi_d bu0 hbu0, hchi_d bv0 hbv0, hst_R, signBit_add]
        rcases signBit_cases bH with hb | hb <;> rcases signBit_cases sig with hs | hs <;> rw [hb, hs] <;>
          (constructor <;> rintro ⟨h1, h2, h3⟩ <;> simp only [Int.mul_neg, Int.mul_one, Int.neg_neg] at h1 h2 ⊢ <;> exact ⟨by omega, by omega, h3⟩)
      simp only [hS_iff]
      exact surv_prod8_e (signBit (sig + bH)) (signBit (sig * tv))
        (chi m bu0 (H - 1)) (chi m bv0 (H - 1)) (chi m bu0 d) (chi m bv0 d)
        (signBit_cases _) (signBit_cases _) (signBit_cases _) (signBit_cases _) (signBit_cases _) (signBit_cases _)
    have hstep1 : sumInt H (fun bu0 => 8 * sumInt H (fun bv0 =>
        if isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) then (1 : Int) else 0)) =
        sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (1 + signBit (sig + bH) * chi m bu0 (H - 1)) *
          (1 + signBit (sig + bH) * chi m bv0 (H - 1)) *
          (1 + signBit (sig * tv) * chi m bu0 d * chi m bv0 d))) := by
      apply sumInt_congr; intro bu0 hbu0; rw [← sumInt_mul_left]; exact sumInt_congr (fun bv0 hbv0 => hpt bu0 bv0 hbu0 hbv0)
    rw [hstep1]
    have horth : ∀ c, c < H → c ≠ 0 → sumInt H (fun u => chi m u c) = 0 := by
      intro c hc hne; rw [sumInt_chi_orthog m c hc]; simp [hne]
    have hH1_ne : H - 1 ≠ 0 := by omega
    have hd_ne : d ≠ 0 := by omega
    have hHd_ne : (H - 1) ^^^ d ≠ 0 := by intro h; have := (xor_eq_zero_iff (H - 1) d).mp h; omega
    have h1d : ∀ a : Int, sumInt H (fun u => 1 + a * chi m u (H - 1)) = (H : Int) := by
      intro a; rw [sumInt_add, sumInt_const, Int.mul_one, sumInt_mul_left, horth (H - 1) (by omega) hH1_ne]; omega
    have h1d_d : ∀ a : Int, sumInt H (fun u => (1 + a * chi m u (H - 1)) * chi m u d) = 0 := by
      intro a
      have hrew : ∀ u, (1 + a * chi m u (H - 1)) * chi m u d = chi m u d + a * chi m u ((H - 1) ^^^ d) := by
        intro u; rw [Int.add_mul, Int.one_mul, Int.mul_assoc, ← chi_xor_right]
      rw [sumInt_congr (fun u _ => hrew u), sumInt_add, sumInt_mul_left,
          horth d hdH hd_ne, horth ((H - 1) ^^^ d) (xor_lt_two_pow (by omega) hdH) hHd_ne]; omega
    have hexp : ∀ bu0 bv0,
        (1 + signBit (sig + bH) * chi m bu0 (H - 1)) * (1 + signBit (sig + bH) * chi m bv0 (H - 1)) *
        (1 + signBit (sig * tv) * chi m bu0 d * chi m bv0 d) =
        (1 + signBit (sig + bH) * chi m bu0 (H - 1)) * (1 + signBit (sig + bH) * chi m bv0 (H - 1)) +
        signBit (sig * tv) * ((1 + signBit (sig + bH) * chi m bu0 (H - 1)) * chi m bu0 d) *
          ((1 + signBit (sig + bH) * chi m bv0 (H - 1)) * chi m bv0 d) := fun bu0 bv0 => hexp_surv_e _ _ _ _ _
    have hstep2 : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (1 + signBit (sig + bH) * chi m bu0 (H - 1)) *
        (1 + signBit (sig + bH) * chi m bv0 (H - 1)) *
        (1 + signBit (sig * tv) * chi m bu0 d * chi m bv0 d))) =
        sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (1 + signBit (sig + bH) * chi m bu0 (H - 1)) * (1 + signBit (sig + bH) * chi m bv0 (H - 1)))) +
        sumInt H (fun bu0 => sumInt H (fun bv0 =>
          signBit (sig * tv) * ((1 + signBit (sig + bH) * chi m bu0 (H - 1)) * chi m bu0 d) *
            ((1 + signBit (sig + bH) * chi m bv0 (H - 1)) * chi m bv0 d))) := by
      rw [← sumInt_add]; apply sumInt_congr; intro bu0 _; rw [← sumInt_add]; exact sumInt_congr (fun bv0 _ => hexp bu0 bv0)
    rw [hstep2]
    have hA : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (1 + signBit (sig + bH) * chi m bu0 (H - 1)) * (1 + signBit (sig + bH) * chi m bv0 (H - 1)))) = K := by
      have hfact : sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (1 + signBit (sig + bH) * chi m bu0 (H - 1)) * (1 + signBit (sig + bH) * chi m bv0 (H - 1)))) =
          sumInt H (fun bu0 => 1 + signBit (sig + bH) * chi m bu0 (H - 1)) *
          sumInt H (fun bv0 => 1 + signBit (sig + bH) * chi m bv0 (H - 1)) := by
        rw [← sumInt_mul_right]; apply sumInt_congr; intro bu0 _; rw [← sumInt_mul_left]
      rw [hfact, h1d, hH2]
    have hB : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        signBit (sig * tv) * ((1 + signBit (sig + bH) * chi m bu0 (H - 1)) * chi m bu0 d) *
          ((1 + signBit (sig + bH) * chi m bv0 (H - 1)) * chi m bv0 d))) = 0 := by
      have hfact : sumInt H (fun bu0 => sumInt H (fun bv0 =>
          signBit (sig * tv) * ((1 + signBit (sig + bH) * chi m bu0 (H - 1)) * chi m bu0 d) *
            ((1 + signBit (sig + bH) * chi m bv0 (H - 1)) * chi m bv0 d))) =
          sumInt H (fun bu0 => signBit (sig * tv) * ((1 + signBit (sig + bH) * chi m bu0 (H - 1)) * chi m bu0 d)) *
          sumInt H (fun bv0 => (1 + signBit (sig + bH) * chi m bv0 (H - 1)) * chi m bv0 d) := by
        rw [← sumInt_mul_right]; apply sumInt_congr; intro bu0 _; rw [← sumInt_mul_left]
      rw [hfact, h1d_d, Int.mul_zero]
    rw [hA, hB, Int.add_zero]
  change sumInt H (fun bu0 => sumInt H (fun bv0 =>
    if isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) then (1 : Int) else 0)) = K / 8
  rcases hK64 with ⟨qK, hqK⟩; omega

private theorem diag_Sdiag_sq_dvd8 (k d sig bH : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2) :
    let H := 2 ^ (k - 3)
    (8 : Int) ∣ sumInt H (fun u0 => sumInt H (fun v0 => Sdiag k d sig bH u0 v0 * Sdiag k d sig bH u0 v0)) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let tv := if sig = 0 then d % 2 else 1 - d % 2
  have hH_eq : 2 ^ (k - 3) = H := rfl
  rw [hH_eq] at hd2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hdH : d < H := by omega
  let s1' := H - 1; let s2' := H * (H - 1); let s3' := d + H * d
  have h2m : 2 ^ (2 * m) = H * H := by rw [Nat.two_mul, Nat.pow_add]
  have hs1' : s1' < 2 ^ (2 * m) := by rw [h2m]; exact Nat.lt_of_lt_of_le (by omega : H - 1 < H) (Nat.le_mul_of_pos_right H (by omega))
  have hs2' : s2' < 2 ^ (2 * m) := by rw [h2m]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hs3' : s3' < 2 ^ (2 * m) := by rw [h2m]; exact add_mul_lt_sq hdH hdH
  have hne1' : s1' ≠ 0 := by omega
  have hne2' : s2' ≠ 0 ∧ s2' ≠ s1' := ⟨Nat.mul_ne_zero (by omega) (by omega), fun heq => by
    have : H ≤ H * (H - 1) := Nat.le_mul_of_pos_right H (by omega); omega⟩
  have hne3' : s3' ≠ 0 ∧ s3' ≠ s1' ∧ s3' ≠ s2' ∧ s3' ≠ s1' ^^^ s2' := by
    refine ⟨by dsimp only [s3']; omega, ?_, ?_, ?_⟩
    · intro heq; have := congrArg (· / H) heq
      rw [add_mul_pow_div hdH, Nat.div_eq_of_lt (by omega : H - 1 < H)] at this; omega
    · intro heq; have := congrArg (· % H) heq
      rw [add_mul_pow_mod hdH, Nat.mul_mod_right] at this; omega
    · intro heq
      have hs12 : s1' ^^^ s2' = (H - 1) + H * (H - 1) := by
        have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 0) (a2 := 0) (b2 := H - 1) (by omega) (Nat.two_pow_pos m)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at this; exact this
      rw [hs12] at heq; have := congrArg (· % H) heq
      rw [add_mul_pow_mod hdH, add_mul_pow_mod (by omega : H - 1 < H)] at this; omega
  have hsym := Sdiag_symm k d sig bH (by omega) hdH hsig
  have hmod_xor : ∀ x a b, x < 2 ^ (2 * m) → a < H → b < H →
      (x ^^^ (a + H * b)) % H = (x % H) ^^^ a ∧ (x ^^^ (a + H * b)) / H = (x / H) ^^^ b := by
    intro x a b hx ha hb
    have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
    have hxm : x % H < H := Nat.mod_lt x (Nat.two_pow_pos m)
    have hxr := xor_add_mul_pow (r := m) (b1 := x / H) (b2 := b) hxm ha
    rw [← hx_eq] at hxr; rw [hxr]
    exact ⟨add_mul_pow_mod (xor_lt_two_pow hxm ha), add_mul_pow_div (xor_lt_two_pow hxm ha)⟩
  rcases wht_three_symm_reduce (2 * m) s1' s2' s3' (by omega) hs1' hs2' hs3' hne1' hne2' hne3'
    (signBit (sig + bH)) (signBit (sig + bH)) (signBit (sig * tv))
    (signBit_cases _) (signBit_cases _) (signBit_cases _) (pack2D m (Sdiag k d sig bH))
    (fun x hx => by
      unfold pack2D; have hm := hmod_xor x (H - 1) 0 hx (by omega) (Nat.two_pow_pos m)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] at hm
      rw [hm.1, hm.2]; exact hsym.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos m)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
    (fun x hx => by
      unfold pack2D; have hm := hmod_xor x 0 (H - 1) hx (Nat.two_pow_pos m) (by omega)
      simp only [Nat.zero_add, Nat.xor_zero] at hm
      rw [hm.1, hm.2]; exact hsym.2.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos m)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
    (fun x hx => by
      unfold pack2D; have hm := hmod_xor x d d hx hdH hdH
      rw [hm.1, hm.2]; exact hsym.2.2 _ _ (Nat.mod_lt x (Nat.two_pow_pos m)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)))
    with ⟨fq, _, hsq8, _, _⟩
  have hsq_eq : sumInt H (fun u0 => sumInt H (fun v0 => Sdiag k d sig bH u0 v0 * Sdiag k d sig bH u0 v0)) =
      sumInt (2 ^ (2 * m)) (fun x => pack2D m (Sdiag k d sig bH) x * pack2D m (Sdiag k d sig bH) x) := by
    have hw := wht2D_eq_wht m (fun u0 v0 => Sdiag k d sig bH u0 v0 * Sdiag k d sig bH u0 v0) 0 0 (Nat.two_pow_pos m)
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    unfold wht2D wht at hw; simp only [chi_zero_left, Int.mul_one] at hw; exact hw
  rw [hsq_eq, hsq8]; exact ⟨_, rfl⟩

private theorem diag_F_prod_H0 (k d sig u0 v0 : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3)) (hsig : sig < 2) (hu0 : u0 < 2 ^ (k - 3)) :
    let H := 2 ^ (k - 3); let d0 := d % 2; let d1 := d / 2 % 2
    let tv := if sig = 0 then d0 else 1 - d0
    let c0 := (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2
    let c1 := (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2
    Fmode k d d sig tv u0 v0 * Fmode k d d sig tv (u0 + H) v0 =
      if c0 = tv ∧ c1 = tv then signBit (d0 + d1) else 0 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let d0 := d % 2; let d1 := d / 2 % 2
  let tv := if sig = 0 then d0 else 1 - d0
  have hd4 : d0 + 2 * d1 = d % 4 := by dsimp only [d0, d1]; omega
  have hxor_u : (u0 + H) ^^^ d = (u0 ^^^ d) + H := by
    have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 1) (a2 := d) (b2 := 0) hu0 hdH
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this
  have hF0 : Fmode k d d sig tv u0 v0 = modeVal8 (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8) sig tv :=
    Fmode_eq_modeVal8 k d d sig tv u0 v0 (by omega)
  have h1s := P_val_shift_H k u0 v0 1 0 (by omega)
  have h2s := P_val_shift_H k (u0 ^^^ d) (v0 ^^^ d) 1 0 (by omega)
  dsimp only at h1s h2s; simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at h1s h2s
  rw [xor_mod4_eq_xor2] at h2s
  have hF1 : Fmode k d d sig tv (u0 + H) v0 =
      modeVal8 ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8)
        ((P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8) sig tv := by
    rw [Fmode_eq_modeVal8 k d d sig tv (u0 + H) v0 (by omega), hxor_u, h1s, h2s]
  have hc0_eq : (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 =
      (P_val k u0 v0 % 8 / 2 % 2 + P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2) % 2 := by
    rw [← P_val_div2_mod2 k u0 v0 (by omega), ← P_val_div2_mod2 k (u0 ^^^ d) (v0 ^^^ d) (by omega)]; omega
  have hc1_eq : (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2 =
      ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8 / 2 % 2 +
       (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 / 2 % 2) % 2 := by
    rw [← P_val_div2_mod2 k (u0 + H) v0 (by omega), ← P_val_div2_mod2 k ((u0 + H) ^^^ d) (v0 ^^^ d) (by omega), hxor_u]
    have h1' : P_val k (u0 + H) v0 / 2 % 2 = P_val k (u0 + H) v0 % 8 / 2 % 2 := by omega
    have h2' : P_val k ((u0 ^^^ d) + H) (v0 ^^^ d) / 2 % 2 = P_val k ((u0 ^^^ d) + H) (v0 ^^^ d) % 8 / 2 % 2 := by omega
    rw [h1', h2', h1s, h2s]
  have hE := (thm_E1_local d0 d1 (u0 % 4) (v0 % 4) (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
    0 0 sig (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by decide) hsig).2.2
  simp only [Nat.sub_zero, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mod_mod] at hE
  rw [hd4] at hE
  rw [hF0, hF1, hc0_eq, hc1_eq]
  change modeVal8 (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8) sig tv *
      modeVal8 ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8)
        ((P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8) sig tv =
      if (P_val k u0 v0 % 8 / 2 % 2 + P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2) % 2 = tv ∧
         ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8 / 2 % 2 +
          (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 / 2 % 2) % 2 = tv then
        signBit (d0 + d1) else 0
  by_cases hcond : (P_val k u0 v0 % 8 / 2 % 2 + P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2) % 2 = tv ∧
      ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8 / 2 % 2 +
       (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 / 2 % 2) % 2 = tv
  · simp only [hcond]
    have hne0 : modeVal8 (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8) sig tv ≠ 0 := by
      unfold modeVal8; dsimp only; simp only [hcond.1, ↓reduceIte]; rcases pm1_cases_e _ with h | h <;> rw [h] <;> decide
    have hne1 : modeVal8 ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8)
        ((P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8) sig tv ≠ 0 := by
      unfold modeVal8; dsimp only; simp only [hcond.2, ↓reduceIte]; rcases pm1_cases_e _ with h | h <;> rw [h] <;> decide
    exact hE hne0 hne1
  · simp only [hcond, ↓reduceIte]
    by_cases h1 : (P_val k u0 v0 % 8 / 2 % 2 + P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2) % 2 = tv
    · have h2 : ¬ (((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8 / 2 % 2 +
          (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 / 2 % 2) % 2 = tv) := fun hc => hcond ⟨h1, hc⟩
      unfold modeVal8; dsimp only; simp only [h2, ↓reduceIte, Int.mul_zero]
    · unfold modeVal8; dsimp only; simp only [h1, ↓reduceIte, Int.zero_mul]

private theorem pt_D_diff_e {d0 c0 c1 : Nat} (hd0 : d0 < 2) (hc0 : c0 < 2) (hc1 : c1 < 2) (eta : Int) :
    4 * ((if c0 = d0 ∧ c1 = d0 then eta else 0) - (if c0 = 1 - d0 ∧ c1 = 1 - d0 then eta else 0)) =
    2 * eta * signBit d0 * (signBit c0 + signBit c1) := by
  rcases lt2_cases_e hd0 with rfl | rfl <;> rcases lt2_cases_e hc0 with rfl | rfl <;>
  rcases lt2_cases_e hc1 with rfl | rfl <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
      and_self, and_false, false_and, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide] <;> omega

private theorem pt_D_sum_e {d0 c0 c1 m2 : Nat} (hd0 : d0 < 2) (hc0 : c0 < 2) (hc1 : c1 < 2) (hm2 : m2 < 2)
    (hrel : (c0 + c1) % 2 = (m2 + d0) % 2) (eta s : Int) (hs : s * s = 1) :
    2 * ((if c0 = d0 ∧ c1 = d0 then eta else 0) + (if c0 = 1 - d0 ∧ c1 = 1 - d0 then eta else 0)) =
    eta * (2 * ((if m2 = d0 then s else 0) * (if m2 = d0 then s else 0))) := by
  rcases lt2_cases_e hd0 with rfl | rfl <;> rcases lt2_cases_e hc0 with rfl | rfl <;>
  rcases lt2_cases_e hc1 with rfl | rfl <;> rcases lt2_cases_e hm2 with rfl | rfl <;>
    (try omega) <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
      and_self, and_false, false_and, hs] <;> omega

private theorem mod2_c0_c1_rel {a b c d x y d0 : Nat}
    (h : ((a + b) % 2 + (c + d) % 2) % 2 = (x % 8 % 2 + y % 8 % 2 + d0) % 2) :
    ((a + b) % 2 + (c + d) % 2) % 2 = ((x % 2 + y % 2) % 2 + d0) % 2 := by omega

private theorem hrel_from_E1_e (k d u0 v0 : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3)) (hu0 : u0 < 2 ^ (k - 3)) :
    let H := 2 ^ (k - 3)
    ((multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 +
     (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2) % 2 =
    ((multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2 + d % 2) % 2 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let d0 := d % 2; let d1 := d / 2 % 2
  have hd4 : d0 + 2 * d1 = d % 4 := by dsimp only [d0, d1]; omega
  have hxor_u : (u0 + H) ^^^ d = (u0 ^^^ d) + H := by
    have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 1) (a2 := d) (b2 := 0) hu0 hdH
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this
  have hc0_eq : (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 =
      (P_val k u0 v0 % 8 / 2 % 2 + P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2) % 2 := by
    rw [← P_val_div2_mod2 k u0 v0 (by omega), ← P_val_div2_mod2 k (u0 ^^^ d) (v0 ^^^ d) (by omega)]; omega
  have h1s := P_val_shift_H k u0 v0 1 0 (by omega)
  have h2s := P_val_shift_H k (u0 ^^^ d) (v0 ^^^ d) 1 0 (by omega)
  dsimp only at h1s h2s; simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at h1s h2s
  rw [xor_mod4_eq_xor2] at h2s
  have hc1_eq : (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2 =
      ((P_val k u0 v0 % 8 + (1 + 2 * (v0 % 4))) % 8 / 2 % 2 +
       (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 / 2 % 2) % 2 := by
    rw [← P_val_div2_mod2 k (u0 + H) v0 (by omega), ← P_val_div2_mod2 k ((u0 + H) ^^^ d) (v0 ^^^ d) (by omega), hxor_u]
    have h1' : P_val k (u0 + H) v0 / 2 % 2 = P_val k (u0 + H) v0 % 8 / 2 % 2 := by omega
    have h2' : P_val k ((u0 ^^^ d) + H) (v0 ^^^ d) / 2 % 2 = P_val k ((u0 ^^^ d) + H) (v0 ^^^ d) % 8 / 2 % 2 := by omega
    rw [h1', h2', h1s, h2s]
  have hM0 := P_val_mod2 k u0 v0; have hM1 := P_val_mod2 k (u0 ^^^ d) (v0 ^^^ d)
  have hE := (thm_E1_local d0 d1 (u0 % 4) (v0 % 4) (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
    0 0 0 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by decide) (by decide)).1
  simp only [Nat.sub_zero, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mod_mod] at hE
  rw [hd4] at hE
  rw [hc0_eq, hc1_eq, ← hM0, ← hM1]; exact mod2_c0_c1_rel hE

private theorem diag_D_val_diff_and_sum (k d : Nat) (hk : k ≥ 7) (hdH : d < 2 ^ (k - 3)) :
    let H := 2 ^ (k - 3); let d0 := d % 2; let d1 := d / 2 % 2; let eta : Int := signBit (d0 + d1)
    let D0 := 2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 (u0 + H) v0))
    let D1 := 2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0))
    2 * (D0 - D1) = eta * signBit d0 * I_val k d d ∧ (64 : Int) ∣ (D0 + D1) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 := d % 2; let d1 := d / 2 % 2; let eta : Int := signBit (d0 + d1)
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [show r = m + 1 by omega, Nat.pow_succ]
  have hH2 : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = K := by
    dsimp only [K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  constructor
  · have hI_split : I_val k d d = 2 * sumInt H (fun u0 => sumInt H (fun v0 =>
        signBit (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) +
        signBit (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)))) := by
      have hW0 := wht2D_signBit_dC_diag k d 0 0 0 (by omega) hdH (by decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hI_eq := I_val_eq_Wmode_prev k d d (by omega) hdH hdH; simp only [↓reduceIte] at hI_eq
      dsimp only at hW0; simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at hW0
      rw [hI_eq, ← hW0]
      unfold wht2D; simp only [chi_zero_left, Int.mul_one]
      change sumInt R (fun u => sumInt R (fun v => signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)))) = _
      rw [hR2H, sumInt2D_mul_split_e, ← sumInt_mul_left]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
      simp only [sumInt, Int.zero_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      have hHH : ∀ u v, u < R → v < R →
          (multBit (k - 1) (u ^^^ H) (v ^^^ H) + multBit (k - 1) ((u ^^^ H) ^^^ d) ((v ^^^ H) ^^^ d)) % 2 =
          (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) % 2 := by
        intro u v hu hv
        have hf := Fmode_diag_sec_HH k d 0 u v (by omega) hdH (by decide) hu hv
        simp only [↓reduceIte] at hf
        have ha := congrArg Int.natAbs hf
        unfold Fmode at ha; dsimp only at ha
        by_cases h1 : (multBit (k - 1) (u ^^^ H) (v ^^^ H) + multBit (k - 1) ((u ^^^ H) ^^^ d) ((v ^^^ H) ^^^ d)) % 2 = d0 <;>
        by_cases h2 : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) % 2 = d0
        · omega
        · dsimp only [d0, H, m] at h1 h2; simp only [h1, h2, ↓reduceIte] at ha
          rcases signBit_cases _ with s1 | s1 <;> rw [s1] at ha <;> simp at ha
        · dsimp only [d0, H, m] at h1 h2; simp only [h1, h2, ↓reduceIte] at ha
          rcases signBit_cases _ with s2 | s2 <;> rw [s2] at ha <;> simp at ha
        · omega
      have h11 : signBit (multBit (k - 1) (u0 + H) (v0 + H) + multBit (k - 1) ((u0 + H) ^^^ d) ((v0 + H) ^^^ d)) =
          signBit (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) := by
        have hx : u0 + H = u0 ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 0) (a2 := 0) (b2 := 1) hu0 (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        have hy : v0 + H = v0 ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := 0) (a2 := 0) (b2 := 1) hv0 (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        rw [hx, hy]; exact signBit_eq_of_mod2 (hHH u0 v0 (by rw [hR2H]; omega) (by rw [hR2H]; omega))
      have h01 : signBit (multBit (k - 1) u0 (v0 + H) + multBit (k - 1) (u0 ^^^ d) ((v0 + H) ^^^ d)) =
          signBit (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) := by
        have hx : u0 = (u0 + H) ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 1) (a2 := 0) (b2 := 1) hu0 (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.xor_self, Nat.mul_one] at this; exact this.symm
        have hy : v0 + H = v0 ^^^ H := by
          have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := 0) (a2 := 0) (b2 := 1) hv0 (Nat.two_pow_pos m)
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
        conv => lhs; rw [hx, hy]
        exact signBit_eq_of_mod2 (hHH (u0 + H) v0 (by rw [hR2H]; omega) (by rw [hR2H]; omega))
      rw [h11, h01]; omega
    rw [hI_split, ← Int.mul_sub, ← sumInt_sub]
    have hL : 2 * (2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 (u0 + H) v0) -
        sumInt H (fun v0 => Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0))) =
        sumInt H (fun u0 => sumInt H (fun v0 => 4 * (Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 (u0 + H) v0 -
          Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0))) := by
      rw [← Int.mul_assoc, ← sumInt_mul_left]; apply sumInt_congr; intro u0 _
      rw [← sumInt_sub, ← sumInt_mul_left]; rfl
    have hR : eta * signBit d0 * (2 * sumInt H (fun u0 => sumInt H (fun v0 =>
        signBit (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) +
        signBit (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d))))) =
        sumInt H (fun u0 => sumInt H (fun v0 =>
          2 * eta * signBit d0 * (signBit (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) +
            signBit (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d))))) := by
      rw [← Int.mul_assoc, Int.mul_comm (eta * signBit d0) 2, ← sumInt_mul_left]
      apply sumInt_congr; intro u0 _; rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 _
      ac_rfl
    rw [hL, hR]; apply sumInt_congr; intro u0 hu0; apply sumInt_congr; intro v0 _
    have hp0 := diag_F_prod_H0 k d 0 u0 v0 hk hdH (by decide) hu0
    have hp1 := diag_F_prod_H0 k d 1 u0 v0 hk hdH (by decide) hu0
    dsimp only at hp0 hp1; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hp0 hp1
    rw [hp0, hp1]
    rw [← signBit_mod2 (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)),
        ← signBit_mod2 (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d))]
    exact pt_D_diff_e (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) eta
  · have hD_sum_eq :
        2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 (u0 + H) v0)) +
        2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0)) =
        eta * (K + signBit d0 * I_val (k - 1) d d) := by
      have hS_prev := Fmode_supp_eq (k - 1) d d 0 d0 (by dsimp only [d0]; omega); dsimp only at hS_prev
      rw [show k - 1 - 2 = m by omega, hH2] at hS_prev
      rw [← hS_prev, ← Int.mul_add, ← sumInt_add, ← Int.mul_assoc, ← sumInt_mul_left, ← sumInt_mul_left]
      apply sumInt_congr; intro u0 hu0
      rw [← sumInt_add, ← sumInt_mul_left, ← sumInt_mul_left]
      apply sumInt_congr; intro v0 _
      rw [Int.mul_assoc]
      have hp0 := diag_F_prod_H0 k d 0 u0 v0 hk hdH (by decide) hu0
      have hp1 := diag_F_prod_H0 k d 1 u0 v0 hk hdH (by decide) hu0
      dsimp only at hp0 hp1; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hp0 hp1
      rw [hp0, hp1]
      have hrel := hrel_from_E1_e k d u0 v0 hk hdH hu0
      dsimp only at hrel
      unfold Fmode; rw [show k - 1 - 1 = k - 2 by omega]; dsimp only
      exact pt_D_sum_e (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hrel eta _ (signBit_sq _)
    have hI_prev : (64 : Int) ∣ I_val (k - 1) d d := by
      apply I_val_prev_div64 k d d hk hdH hdH
      intro a b ha hb hab
      by_cases hk7 : k = 7
      · subst hk7; exact Wmode_k5_quad_base a b (by simpa using ha) (by simpa using hb) hab
      · have ih2 := indHyp_all (k - 2) (by omega)
        exact ih2.1 a b 0 (a % 2) 0 0 (by rw [show k - 2 - 2 = k - 4 by omega]; exact ha)
          (by rw [show k - 2 - 2 = k - 4 by omega]; exact hb) (by decide) (by omega)
          (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    rw [hD_sum_eq]
    rcases hK64 with ⟨qK, hqK⟩; rcases hI_prev with ⟨qI, hqI⟩
    rcases signBit_cases (d0 + d1) with he | he <;> rcases signBit_cases d0 with hs | hs <;>
      dsimp only [eta] <;> rw [he, hs, hqK, hqI]
    · exact ⟨qK + qI, by omega⟩
    · exact ⟨qK - qI, by omega⟩
    · exact ⟨-(qK + qI), by omega⟩
    · exact ⟨-(qK - qI), by omega⟩

private theorem mul_1024_sq_e (v : Int) : 1024 * v ^ 2 = (32 * v) * (32 * v) := by grind
private theorem mul_4_sq_e (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by grind
private theorem mul_4_8_e (K q : Int) : 4 * K * (8 * q) = 32 * (K * q) := by grind
private theorem add_sub_mul_e (a b c m u3 u4 : Int) (h3 : a = m * u3) (h4 : b = m * u4) :
    (a + c) + b - c = m * (u3 + u4) := by rw [h3, h4]; grind
private theorem hs01_odd_case_e (s0 s1 qK D0 D1 qI hs he hd : Int)
    (hhs : hs = 1 ∨ hs = -1) (hhe : he = 1 ∨ he = -1) (hhd : hd = 1 ∨ hd = -1)
    (hqIo : qI % 2 = 1)
    (h8s : 8 * (s0 + s1) = 2 * (64 * qK) + hs * (D0 - D1))
    (hdiff : 2 * (D0 - D1) = he * hd * (64 * qI)) : (s0 + s1) % 8 = 4 := by
  rcases hhs with rfl | rfl <;> rcases hhe with rfl | rfl <;> rcases hhd with rfl | rfl <;> omega
private theorem ev_combine_e (K ev e0 e1 q0 q1 s0 s1 : Int)
    (hev : ev = e0 + e1)
    (h0 : e0 - (K * s0 - 2 * K) = 8 * K * q0)
    (h1 : e1 - (K * s1 - 2 * K) = 8 * K * q1) :
    ev = K * (8 * (q0 + q1) + (s0 + s1) - 4) := by grind

/-- Exact `E_1` diagonal identity (`ALL k ≥ 7`, `1 ≤ d ≤ H - 2`):
    `(even_w4_sub k d d / K) % 8 = if (I_val k d d / 64) % 2 = 0 then 4 else 0`! -/
theorem diag_even_w4_mod8 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) :
    let K : Int := (2 : Int) ^ (2 * k - 6)
    (even_w4_sub k d d / K) % 8 = if (I_val k d d / 64) % 2 = 0 then 4 else 0 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 := d % 2; let d1 := d / 2 % 2; let eta : Int := signBit (d0 + d1)
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hH_eq] at hd2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [show r = m + 1 by omega, Nat.pow_succ]
  have hdH : d < H := by omega
  have hKpos : (0 : Int) < K := by
    have hcast : K = ((2 ^ (2 * k - 6) : Nat) : Int) := by dsimp only [K]; push_cast; rfl
    rw [hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hK64 : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  have hH2 : (H : Int) * (H : Int) = K := by dsimp only [H, m, K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  rcases diag_sec_bH_odd_structure k d hk hd1 hd2 with ⟨bH0, bH1, hbH0, hbH1, hxor_bH, hstruct⟩
  dsimp only at hstruct
  have hdom_zero : ∀ sig t, sig < 2 → t < 2 → (sig + t) % 2 = 1 - d0 →
      sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k d d sig t bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) = 0 := by
    intro sig t hsig ht hst
    have ih := indHyp_all k (by omega)
    have hnc : ¬ ((d = 0 ∨ d = 2 ^ (k - 2) - 1) ∧ (d = 0 ∨ d = 2 ^ (k - 2) - 1)) := by rw [hR_eq, hR2H]; omega
    rcases ih.2.1 d d (by rw [hR_eq, hR2H]; omega) (by rw [hR_eq, hR2H]; omega) hnc with ⟨dom, hdom_lt, hdom⟩
    have h00 := ih.2.2.1 d hd1 hd2
    have hd_00 := hdom 0 d0 0 0 (by decide) (by dsimp only [d0]; omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hS00 : isSurvG8 k d d 0 d0 0 0 := by
      unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
      rw [← signBit_mod2 (d0 + d % 2), show (d0 + d % 2) % 2 = 0 by omega]; decide
    have hdom_eq : dom = 1 - d0 := by
      have hne : d0 ≠ dom := by
        intro heq; simp only [show (0 + d0) % 2 = dom by omega, hS00, and_self, ↓reduceIte] at hd_00
        rcases h00 with ⟨q, hq⟩; rw [hq] at hd_00; omega
      omega
    have hpt : ∀ bu bv, bu < R → bv < R →
        (let w := Wmode k d d sig t bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
      intro bu bv hbu hbv; dsimp only
      have h := hdom sig t bu bv hsig ht hbu hbv
      by_cases hS : isSurvG8 k d d sig t bu bv
      · simp only [hst, hdom_eq, hS, and_self, ↓reduceIte] at h; simp [h]
      · simp only [hS, and_false, ↓reduceIte] at h; rw [h]; decide
    have hz1 : ∀ bu, bu < R → sumInt R (fun bv => let w := Wmode k d d sig t bu bv / 16; if w % 2 = 0 then w ^ 4 else 0) = 0 := by
      intro bu hbu; rw [sumInt_congr (fun bv hbv => hpt bu bv hbu hbv), sumInt_const]; exact Int.mul_zero _
    rw [sumInt_congr hz1, sumInt_const]; exact Int.mul_zero _
  let sq_b (sig bH : Nat) : Int :=
    sumInt H (fun u0 => sumInt H (fun v0 => Sdiag k d sig bH u0 v0 * Sdiag k d sig bH u0 v0))
  have hsec_mod8K : ∀ sig, sig < 2 →
      let tv := if sig = 0 then d0 else 1 - d0
      let bH_odd := if sig = 0 then bH0 else bH1
      (8 * K) ∣ (sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k d d sig tv bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) -
        (K * sq_b sig bH_odd / 8 - 2 * K)) ∧
      (8 : Int) ∣ sq_b sig bH_odd := by
    intro sig hsig; dsimp only
    let tv := if sig = 0 then d0 else 1 - d0
    let bH_odd := if sig = 0 then bH0 else bH1
    have hbHo_lt : bH_odd < 2 := by dsimp only [bH_odd]; rcases lt2_cases_e hsig with rfl | rfl <;> assumption
    have hsplit_R : sumInt R (fun bu => sumInt R (fun bv =>
        let w := Wmode k d d sig tv bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) =
        sumInt H (fun bu0 => sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 16) ^ 4)) +
        sumInt H (fun bu0 => sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) / 16) ^ 4)) := by
      have hwev : ∀ bu bv, bu < R → bv < R → (Wmode k d d sig tv bu bv / 16) % 2 = 0 := by
        intro bu bv hbu hbv
        rcases diag_sec_dvd32 k d sig bu bv (by omega) hd1 hd2 hsig hbu hbv with ⟨v, hv⟩
        rw [hv]; omega
      have hdrop_if : sumInt R (fun bu => sumInt R (fun bv =>
          let w := Wmode k d d sig tv bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) =
          sumInt R (fun bu => sumInt R (fun bv => (Wmode k d d sig tv bu bv / 16) ^ 4)) :=
        sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => by dsimp only; simp only [hwev bu bv hbu hbv, ↓reduceIte]))
      rw [hdrop_if, hR2H, sumInt2D_outer_split_e]; simp only [sumInt, Int.zero_add]
      have hvan : ∀ bx by_ bu0 bv0, bx < 2 → by_ < 2 → bx ≠ by_ → bu0 < H → bv0 < H →
          Wmode k d d sig tv (bu0 + H * bx) (bv0 + H * by_) = 0 := by
        intro bx by_ bu0 bv0 hbx hby hne hbu0 hbv0
        have h1 : bu0 + H * bx < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu0 hbx; omega
        have h2 : bv0 + H * by_ < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv0 hby; omega
        have hs := Wmode_diag_sec_split k d sig (bu0 + H * bx) (bv0 + H * by_) (by omega) hdH hsig h1 h2
        dsimp only at hs; rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0] at hs
        simp only [hne, ↓reduceIte] at hs; exact hs
      have hz01 : sumInt H (fun bu0 => sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * 0) (bv0 + H * 1) / 16) ^ 4)) = 0 := by
        have h1 : ∀ bu0, bu0 < H → sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * 0) (bv0 + H * 1) / 16) ^ 4) = 0 := by
          intro bu0 hbu0
          have h2 : ∀ bv0, bv0 < H → (Wmode k d d sig tv (bu0 + H * 0) (bv0 + H * 1) / 16) ^ 4 = 0 := fun bv0 hbv0 => by
            rw [hvan 0 1 bu0 bv0 (by decide) (by decide) (by decide) hbu0 hbv0]; decide
          rw [sumInt_congr h2, sumInt_const]; exact Int.mul_zero _
        rw [sumInt_congr h1, sumInt_const]; exact Int.mul_zero _
      have hz10 : sumInt H (fun bu0 => sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * 1) (bv0 + H * 0) / 16) ^ 4)) = 0 := by
        have h1 : ∀ bu0, bu0 < H → sumInt H (fun bv0 => (Wmode k d d sig tv (bu0 + H * 1) (bv0 + H * 0) / 16) ^ 4) = 0 := by
          intro bu0 hbu0
          have h2 : ∀ bv0, bv0 < H → (Wmode k d d sig tv (bu0 + H * 1) (bv0 + H * 0) / 16) ^ 4 = 0 := fun bv0 hbv0 => by
            rw [hvan 1 0 bu0 bv0 (by decide) (by decide) (by decide) hbu0 hbv0]; decide
          rw [sumInt_congr h2, sumInt_const]; exact Int.mul_zero _
        rw [sumInt_congr h1, sumInt_const]; exact Int.mul_zero _
      rw [hz01, hz10, Int.add_zero, Int.zero_add]
      rcases lt2_cases_e hbHo_lt with h0 | h0 <;> rw [h0] <;> simp [Int.add_comm]
    have hE4_dvd : (8 * K) ∣ sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (Wmode k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) / 16) ^ 4)) := by
      have h64_all : ∀ bu0 bv0, bu0 < H → bv0 < H →
          (64 : Int) ∣ Wmode k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) := by
        intro bu0 bv0 hbu0 hbv0
        have h1 : bu0 + H * (1 - bH_odd) < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu0 (by omega : 1 - bH_odd < 2); omega
        have h2 : bv0 + H * (1 - bH_odd) < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv0 (by omega : 1 - bH_odd < 2); omega
        have hs := hstruct sig (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) hsig h1 h2
        rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0] at hs
        change if isSurvG8 k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) ∧ 1 - bH_odd = 1 - bH_odd then
          if 1 - bH_odd = bH_odd then _ else _ else _ at hs
        have hne : ¬ (1 - bH_odd = bH_odd) := by omega
        by_cases hS : isSurvG8 k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd))
        · simp only [hS, true_and, ↓reduceIte, hne] at hs; exact hs
        · simp only [hS, false_and, ↓reduceIte] at hs; rw [hs]; exact ⟨0, by omega⟩
      have hE := diag_sec_E3_E4_halfspace k d sig (1 - bH_odd) hk hd1 hd2 hsig (by omega)
      dsimp only at hE
      have heq : sumInt H (fun bu0 => sumInt H (fun bv0 =>
          let W := Wmode k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd))
          if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4)) =
          sumInt H (fun bu0 => sumInt H (fun bv0 =>
            (Wmode k d d sig tv (bu0 + H * (1 - bH_odd)) (bv0 + H * (1 - bH_odd)) / 16) ^ 4)) := by
        apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 hbv0; dsimp only
        rcases h64_all bu0 bv0 hbu0 hbv0 with ⟨u, hu⟩; rw [hu]
        have : (64 * u / 32) % 2 = 0 := by omega
        simp [this]
      rwa [heq] at hE
    have hodd_all : ∀ bu0 bv0, bu0 < H → bv0 < H →
        if isSurvG8 k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) then
          (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 32) % 2 ≠ 0
        else Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) = 0 := by
      intro bu0 bv0 hbu0 hbv0
      have h1 : bu0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu0 hbHo_lt; omega
      have h2 : bv0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv0 hbHo_lt; omega
      have hs := hstruct sig (bu0 + H * bH_odd) (bv0 + H * bH_odd) hsig h1 h2
      rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0] at hs
      change if isSurvG8 k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) ∧ bH_odd = bH_odd then
        if bH_odd = bH_odd then _ else _ else _ at hs
      by_cases hS : isSurvG8 k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd)
      · simp only [hS, true_and, ↓reduceIte] at hs ⊢; exact hs
      · simp only [hS, false_and, ↓reduceIte] at hs ⊢; exact hs
    have hE3_dvd := diag_sec_E3_E4_halfspace k d sig bH_odd hk hd1 hd2 hsig hbHo_lt
    dsimp only at hE3_dvd
    have hpars_sq : 1024 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 32) ^ 2)) = 4 * K * sq_b sig bH_odd := by
      have h1024 : 1024 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 32) ^ 2)) =
          sumInt H (fun bu0 => sumInt H (fun bv0 =>
            (2 * wht2D m (Sdiag k d sig bH_odd) bu0 bv0) * (2 * wht2D m (Sdiag k d sig bH_odd) bu0 bv0))) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bu0 hbu0
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bv0 hbv0
        have h1 : bu0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu0 hbHo_lt; omega
        have h2 : bv0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv0 hbHo_lt; omega
        have hW_S := Wmode_diag_sec_split k d sig (bu0 + H * bH_odd) (bv0 + H * bH_odd) (by omega) hdH hsig h1 h2
        dsimp only at hW_S; rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0, add_mul_pow_mod hbu0, add_mul_pow_mod hbv0] at hW_S
        simp only [↓reduceIte] at hW_S
        rcases diag_sec_dvd32 k d sig (bu0 + H * bH_odd) (bv0 + H * bH_odd) (by omega) hd1 hd2 hsig h1 h2 with ⟨v, hv⟩
        rw [← hW_S, hv]; have : 32 * v / 32 = v := by omega
        rw [this]; exact mul_1024_sq_e v
      rw [h1024]
      have h4pull : sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (2 * wht2D m (Sdiag k d sig bH_odd) bu0 bv0) * (2 * wht2D m (Sdiag k d sig bH_odd) bu0 bv0))) =
          4 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
            wht2D m (Sdiag k d sig bH_odd) bu0 bv0 * wht2D m (Sdiag k d sig bH_odd) bu0 bv0)) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bu0 _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bv0 _; exact mul_4_sq_e _
      rw [h4pull, sum_wht2D_sq m (Sdiag k d sig bH_odd)]
      have h2m_K : (2 : Int) ^ (2 * m) = K := by dsimp only [m, K]; congr 1; omega
      rw [h2m_K]; dsimp only [sq_b]; exact (Int.mul_assoc 4 K _).symm
    have h8_sq : (8 : Int) ∣ sq_b sig bH_odd := diag_Sdiag_sq_dvd8 k d sig bH_odd hk hd1 hd2 hsig
    have hE1_odd : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 16) ^ 4)) =
        sumInt H (fun bu0 => sumInt H (fun bv0 =>
          let W := Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd)
          if (W / 32) % 2 ≠ 0 then 16 * ((W / 32) ^ 2 - 1) ^ 2 else (W / 16) ^ 4)) +
        (K * sq_b sig bH_odd / 8 - 2 * K) := by
      have h32_sum : 32 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
          (Wmode k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) / 32) ^ 2)) = K * sq_b sig bH_odd / 8 := by
        rcases h8_sq with ⟨qs, hqs⟩; rw [hqs] at hpars_sq ⊢
        have h1 : 4 * K * (8 * qs) = 32 * (K * qs) := mul_4_8_e K qs
        have h2 : K * (8 * qs) / 8 = K * qs := by
          have hrew : K * (8 * qs) = 8 * (K * qs) := Int.mul_left_comm K 8 qs
          rw [hrew]; omega
        rw [h1] at hpars_sq; rw [h2]; omega
      have h16_cnt : 16 * sumInt H (fun bu0 => sumInt H (fun bv0 =>
          if isSurvG8 k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd) then (1 : Int) else 0)) = 2 * K := by
        rw [diag_surv_cnt_half k d sig bH_odd hk hd1 hd2 hsig hbHo_lt]; rcases hK64 with ⟨qK, hqK⟩; rw [hqK]; omega
      rw [← h32_sum, ← h16_cnt, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bu0 hbu0
      rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bv0 hbv0; dsimp only
      have ho := hodd_all bu0 bv0 hbu0 hbv0
      by_cases hS : isSurvG8 k d d sig tv (bu0 + H * bH_odd) (bv0 + H * bH_odd)
      · simp only [hS, ↓reduceIte] at ho ⊢
        have h1 : bu0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbu0 hbHo_lt; omega
        have h2 : bv0 + H * bH_odd < R := by rw [hR2H]; have := add_mul_lt_two_mul_e hbv0 hbHo_lt; omega
        rcases diag_sec_dvd32 k d sig (bu0 + H * bH_odd) (bv0 + H * bH_odd) (by omega) hd1 hd2 hsig h1 h2 with ⟨v, hv⟩
        rw [hv] at ho ⊢
        have hv1 : 32 * v / 32 = v := by omega
        have hv2 : 32 * v / 16 = 2 * v := by omega
        rw [hv1] at ho ⊢; rw [hv2]
        split
        · rw [Int.mul_one]; exact poly4_odd_id v
        · contradiction
      · simp only [hS, ↓reduceIte] at ho ⊢; rw [ho]; decide
    refine ⟨?_, h8_sq⟩
    rw [hsplit_R, hE1_odd]
    rcases hE3_dvd with ⟨u3, hu3⟩; rcases hE4_dvd with ⟨u4, hu4⟩
    exact ⟨u3 + u4, add_sub_mul_e _ _ _ _ _ _ hu3 hu4⟩
  let D_val (sig : Nat) : Int :=
    let tv := if sig = 0 then d0 else 1 - d0
    2 * sumInt H (fun u0 => sumInt H (fun v0 => Fmode k d d sig tv u0 v0 * Fmode k d d sig tv (u0 + H) v0))
  let S_val (sig : Nat) : Int :=
    let tv := if sig = 0 then d0 else 1 - d0
    sumInt H (fun u0 => sumInt H (fun v0 =>
      Fmode k d d sig tv u0 v0 * Fmode k d d sig tv u0 v0 +
      Fmode k d d sig tv (u0 + H) v0 * Fmode k d d sig tv (u0 + H) v0))
  have hsq_expand : ∀ sig bH, sq_b sig bH = S_val sig + signBit bH * D_val sig := by
    intro sig bH; dsimp only [sq_b, S_val, D_val, Sdiag]
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro u0 _
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro v0 _
    exact sq_expand_e (signBit_sq bH)
  have hS_sum : S_val 0 + S_val 1 = 2 * K := by
    dsimp only [S_val]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]; rw [← sumInt_add]
    have hpt : ∀ u0 v0,
        (Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 u0 v0 + Fmode k d d 0 d0 (u0 + H) v0 * Fmode k d d 0 d0 (u0 + H) v0) +
        (Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) u0 v0 + Fmode k d d 1 (1 - d0) (u0 + H) v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0) = 2 := by
      intro u0 v0
      have h1 : ∀ u v, Fmode k d d 0 d0 u v * Fmode k d d 0 d0 u v +
          Fmode k d d 1 (1 - d0) u v * Fmode k d d 1 (1 - d0) u v = 1 := by
        intro u v; unfold Fmode; dsimp only
        have hd_lt : d0 < 2 := Nat.mod_lt d (by decide)
        have hp_lt : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases hmatch : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) % 2 = d0
        · simp only [hmatch, show d0 ≠ 1 - d0 by omega, ↓reduceIte, signBit_sq]; omega
        · have hm2 : (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) % 2 = 1 - d0 := by omega
          simp only [hm2, show 1 - d0 ≠ d0 by omega, ↓reduceIte, signBit_sq]; omega
      have := h1 u0 v0; have := h1 (u0 + H) v0; omega
    have hsum2 : sumInt H (fun u0 =>
        sumInt H (fun v0 => Fmode k d d 0 d0 u0 v0 * Fmode k d d 0 d0 u0 v0 + Fmode k d d 0 d0 (u0 + H) v0 * Fmode k d d 0 d0 (u0 + H) v0) +
        sumInt H (fun v0 => Fmode k d d 1 (1 - d0) u0 v0 * Fmode k d d 1 (1 - d0) u0 v0 + Fmode k d d 1 (1 - d0) (u0 + H) v0 * Fmode k d d 1 (1 - d0) (u0 + H) v0)) =
        sumInt H (fun _ => (H : Int) * 2) := by
      apply sumInt_congr; intro u0 _
      rw [← sumInt_add, sumInt_congr (fun v0 _ => hpt u0 v0), sumInt_const]
    rw [hsum2, sumInt_const]
    rw [← Int.mul_assoc, hH2, Int.mul_comm]
  have ⟨hD_diff, hD_sum_64⟩ := diag_D_val_diff_and_sum k d hk hdH
  have hev_split : even_w4_sub k d d =
      sumInt R (fun bu => sumInt R (fun bv => let w := Wmode k d d 0 d0 bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) +
      sumInt R (fun bu => sumInt R (fun bv => let w := Wmode k d d 1 (1 - d0) bu bv / 16; if w % 2 = 0 then w ^ 4 else 0)) := by
    unfold even_w4_sub; simp only [sumInt, Int.zero_add]
    rcases lt2_cases_e (Nat.mod_lt d (by decide)) with hd0e | hd0e
    · have h0 : d0 = 0 := hd0e
      have hz01 := hdom_zero 0 1 (by decide) (by decide) (by rw [h0])
      have hz10 := hdom_zero 1 0 (by decide) (by decide) (by rw [h0])
      dsimp only [R, r] at hz01 hz10 ⊢
      rw [h0, hz01, hz10]; simp only [Nat.sub_zero]; omega
    · have h1 : d0 = 1 := hd0e
      have hz00 := hdom_zero 0 0 (by decide) (by decide) (by rw [h1])
      have hz11 := hdom_zero 1 1 (by decide) (by decide) (by rw [h1])
      dsimp only [R, r] at hz00 hz11 ⊢
      rw [h1, hz00, hz11]; simp only [Nat.sub_self]; omega
  have ⟨hM0, h8_0⟩ := hsec_mod8K 0 (by decide); dsimp only at hM0 h8_0
  have ⟨hM1, h8_1⟩ := hsec_mod8K 1 (by decide); dsimp only at hM1 h8_1
  rcases hM0 with ⟨q0, hq0⟩; rcases hM1 with ⟨q1, hq1⟩
  rcases h8_0 with ⟨s0, hs0⟩; rcases h8_1 with ⟨s1, hs1⟩
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hq0 hq1 hs0 hs1
  have hD0_eq : 2 * sumInt (2 ^ (k - 3)) (fun u0 => sumInt (2 ^ (k - 3)) (fun v0 =>
      Fmode k d d 0 (d % 2) u0 v0 * Fmode k d d 0 (d % 2) (u0 + 2 ^ (k - 3)) v0)) = D_val 0 := rfl
  have hD1_eq : 2 * sumInt (2 ^ (k - 3)) (fun u0 => sumInt (2 ^ (k - 3)) (fun v0 =>
      Fmode k d d 1 (1 - d % 2) u0 v0 * Fmode k d d 1 (1 - d % 2) (u0 + 2 ^ (k - 3)) v0)) = D_val 1 := rfl
  rw [hD0_eq, hD1_eq] at hD_diff hD_sum_64
  have hI64 : (64 : Int) ∣ I_val k d d := by
    have hI_eq := I_val_eq_Wmode_prev k d d (by omega) hdH hdH; simp only [↓reduceIte] at hI_eq
    rw [hI_eq]; rcases (indHyp_all (k - 1) (by omega)).1 d d 0 d0 0 0
      (by rw [show k - 1 - 2 = m by omega]; exact hdH) (by rw [show k - 1 - 2 = m by omega]; exact hdH)
      (by decide) (by dsimp only [d0]; omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; omega⟩
  rcases hI64 with ⟨qI, hqI⟩
  rcases hD_sum_64 with ⟨qD, hqD⟩
  rcases hK64 with ⟨qK, hqK⟩
  have hsq_sum : sq_b 0 bH0 + sq_b 1 bH1 = 2 * K + signBit bH0 * D_val 0 + signBit bH1 * D_val 1 := by
    rw [hsq_expand 0 bH0, hsq_expand 1 bH1]; omega
  have hs01_mod8 : (s0 + s1) % 8 = if qI % 2 = 0 then 0 else 4 := by
    have h8s : 8 * (s0 + s1) = 2 * K + signBit bH0 * D_val 0 + signBit bH1 * D_val 1 := by omega
    rw [hqI] at hxor_bH hD_diff
    have hI_div : 64 * qI / 64 = qI := by omega
    rw [hI_div] at hxor_bH
    by_cases hqIe : qI % 2 = 0
    · simp only [hqIe, ↓reduceIte] at hxor_bH ⊢
      have hb_eq : bH0 = bH1 := by omega
      rw [hb_eq] at h8s
      have hfac : signBit bH1 * D_val 0 + signBit bH1 * D_val 1 = signBit bH1 * (D_val 0 + D_val 1) :=
        (Int.mul_add _ _ _).symm
      rw [Int.add_assoc, hfac, hqD, hqK] at h8s
      rcases signBit_cases bH1 with hs | hs <;> rw [hs] at h8s <;> omega
    · have hqIo : qI % 2 = 1 := by omega
      simp only [hqIe, ↓reduceIte]
      rw [hqIo] at hxor_bH
      have hb_ne : bH1 = 1 - bH0 := by omega
      have hs_neg : signBit bH1 = -signBit bH0 := by
        rw [hb_ne]; rcases lt2_cases_e hbH0 with h0 | h0 <;> rw [h0] <;> decide
      rw [hs_neg] at h8s
      have hfac : signBit bH0 * D_val 0 + -signBit bH0 * D_val 1 = signBit bH0 * (D_val 0 - D_val 1) := by
        rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub]
      rw [Int.add_assoc, hfac, hqK] at h8s
      exact hs01_odd_case_e s0 s1 qK (D_val 0) (D_val 1) qI (signBit bH0) (signBit (d0 + d1)) (signBit d0)
        (signBit_cases bH0) (signBit_cases (d0 + d1)) (signBit_cases d0) hqIo h8s hD_diff
  have hK_div_s0 : K * sq_b 0 bH0 / 8 = K * s0 := by
    rw [hs0]; have : K * (8 * s0) = 8 * (K * s0) := Int.mul_left_comm K 8 s0
    rw [this]; omega
  have hK_div_s1 : K * sq_b 1 bH1 / 8 = K * s1 := by
    rw [hs1]; have : K * (8 * s1) = 8 * (K * s1) := Int.mul_left_comm K 8 s1
    rw [this]; omega
  have hev_eq : even_w4_sub k d d = K * (8 * (q0 + q1) + (s0 + s1) - 4) := by
    rw [hK_div_s0] at hq0; rw [hK_div_s1] at hq1
    exact ev_combine_e K _ _ _ q0 q1 s0 s1 hev_split hq0 hq1
  rw [hev_eq, Int.mul_ediv_cancel_left _ (by omega), hqI]
  have hdiv64 : 64 * qI / 64 = qI := by omega
  rw [hdiv64]
  by_cases hqIe : qI % 2 = 0 <;> simp only [hqIe, ↓reduceIte] at hs01_mod8 ⊢ <;> omega

-- ============================================================================
-- SECTION 4: MASTER THEOREM F (`sum_diag_even_mod8`, ALL `k ≥ 7`)
-- ============================================================================

/-- Exact evaluation of `(I_val k d d / 64) % 2` across all `1 ≤ d ≤ H - 2` (`k ≥ 7`):
    - `0` for `1 ≤ d ≤ Q2 - 2` and `d = Q2` (`Q2 - 1` values, ODD!)
    - `1` for `d = Q2 - 1` and `Q2 + 1 ≤ d ≤ H - 2`! -/
theorem diag_I_val_div64_mod2 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) :
    let Q2 := 2 ^ (k - 4)
    (I_val k d d / 64) % 2 = if d ≤ Q2 - 2 ∨ d = Q2 then 0 else 1 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let q := k - 4; let Q2 := 2 ^ q
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  rw [hH_eq] at hd2
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ q; rw [show m = q + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hkm : k - 1 - 2 = m := by omega
  have hI_eq : I_val k d d = 4 * Wmode (k - 1) d d 0 (d % 2) 0 0 := by
    have h := I_val_eq_Wmode_prev k d d (by omega) (by omega) (by omega); simp only [↓reduceIte] at h; exact h
  have ih1 := indHyp_all (k - 1) (by omega)
  rcases ih1.1 d d 0 (d % 2) 0 0 (by rw [hkm]; omega) (by rw [hkm]; omega)
    (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨q0, hq0⟩
  rw [hI_eq, hq0]
  have hdiv : 4 * (16 * q0) / 64 = q0 := by omega
  rw [hdiv]
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (k - 5) := by show 2 ^ q = 2 * 2 ^ (k - 5); rw [show q = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  rw [hQ_eq]
  by_cases h1 : d ≤ Q2 - 2
  · simp only [h1, true_or, ↓reduceIte]
    have h32 := ih1.2.2.1 d hd1 (by rw [show k - 1 - 3 = q by omega]; exact h1)
    rcases h32 with ⟨u, hu⟩; rw [hq0] at hu; omega
  · by_cases h2 : d = Q2 - 1
    · subst h2
      have hne : ¬ (Q2 - 1 ≤ Q2 - 2 ∨ Q2 - 1 = Q2) := by omega
      simp only [hne, ↓reduceIte]
      have hodd := ih1.2.2.2
      rw [show k - 1 - 3 = q by omega] at hodd
      have hd1_odd : (Q2 - 1) % 2 = 1 := by omega
      rw [hd1_odd] at hq0; rw [hq0] at hodd; omega
    · by_cases h3 : d = Q2
      · subst h3
        simp only [or_true, ↓reduceIte]
        have hcomp := Wmode_comp_both (k - 1) (Q2 - 1) (Q2 - 1) 0 0 0 0 (by omega)
          (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide)
        dsimp only at hcomp
        rw [hkm, xor_pow_sub_one_eq_sub (by omega : Q2 - 1 < H), show H - 1 - (Q2 - 1) = Q2 by omega] at hcomp
        rw [hQ2_ev] at hq0; rw [hcomp] at hq0
        have hM := (Wmode_Hm1_Hm1_structure (k - 1) (by omega)).2.1 0 0 1 1 (by decide) (by decide)
          (by rw [hkm]; omega) (by rw [hkm]; omega)
        rw [show k - 1 - 3 = q by omega] at hM
        have hS : isSurvG8 (k - 1) (Q2 - 1) (Q2 - 1) 0 0 1 1 := by
          unfold isSurvG8; rw [hkm]; dsimp only
          rw [chi_one_left m (H - 1) (by omega), chi_one_left m (Q2 - 1) (by omega)]
          have hH1_o : (H - 1) % 2 = 1 := by omega
          have hQ1_o : (Q2 - 1) % 2 = 1 := by omega
          rw [hH1_o, hQ1_o]; decide
        dsimp only [Q2] at hS
        simp only [show ¬ ((0 + 0) % 2 = 1) by decide, false_and, ↓reduceIte, hS] at hM
        rcases hM with ⟨u, hu⟩
        have h01 : 0 ^^^ 1 = 1 := rfl
        rw [h01, hu] at hq0
        rcases signBit_cases _ with hs | hs <;> rw [hs] at hq0 <;> omega
      · have hne : ¬ (d ≤ Q2 - 2 ∨ d = Q2) := by omega
        simp only [hne, ↓reduceIte]
        let d' := d ^^^ (H - 1)
        have hd'_eq : d' = H - 1 - d := xor_pow_sub_one_eq_sub (by omega)
        have hd'_lo : 1 ≤ d' := by omega
        have hd'_hi : d' ≤ Q2 - 2 := by omega
        have hd'_par : d' % 2 = 1 - d % 2 := by omega
        have hd_back : d' ^^^ (H - 1) = d := xor_cancel_right d (H - 1)
        have hcomp := Wmode_comp_both (k - 1) d' d' 0 (d % 2) 0 0 (by omega)
          (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide)
        dsimp only at hcomp
        rw [hkm, hd_back] at hcomp; rw [hcomp] at hq0
        have hnc' : ¬ ((d' = 0 ∨ d' = 2 ^ (k - 1 - 2) - 1) ∧ (d' = 0 ∨ d' = 2 ^ (k - 1 - 2) - 1)) := by
          rw [hkm]; omega
        rcases ih1.2.1 d' d' (by rw [hkm]; omega) (by rw [hkm]; omega) hnc' with ⟨dom', hdom'_lt, hdom'⟩
        have h00' := ih1.2.2.1 d' hd'_lo (by rw [show k - 1 - 3 = q by omega]; exact hd'_hi)
        have hd_00' := hdom' 0 (d' % 2) 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        have hS00' : isSurvG8 (k - 1) d' d' 0 (d' % 2) 0 0 := by
          unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
          rw [← signBit_mod2 (d' % 2 + d' % 2), show (d' % 2 + d' % 2) % 2 = 0 by omega]; decide
        have hdom'_eq : dom' = d % 2 := by
          have hne_d : d' % 2 ≠ dom' := by
            intro heq; simp only [show (0 + d' % 2) % 2 = dom' by omega, hS00', and_self, ↓reduceIte] at hd_00'
            rcases h00' with ⟨u, hu⟩; rw [hu] at hd_00'; omega
          omega
        have hS11' : isSurvG8 (k - 1) d' d' 0 (d % 2) 1 1 := by
          unfold isSurvG8; rw [hkm]; dsimp only
          rw [chi_one_left m (H - 1) (by omega), chi_one_left m d' (by omega)]
          have hH1_o : (H - 1) % 2 = 1 := by omega
          rw [hH1_o, ← signBit_mod2 (d % 2 + d' % 2), show (d % 2 + d' % 2) % 2 = 1 by omega]
          have := signBit_sq (d' % 2); exact ⟨rfl, rfl, by simpa [signBit] using this⟩
        have hd_11' := hdom' 0 (d % 2) 1 1 (by decide) (by omega) (by rw [hkm]; omega) (by rw [hkm]; omega)
        simp only [show (0 + d % 2) % 2 = dom' by omega, hS11', and_self, ↓reduceIte] at hd_11'
        have h01 : 0 ^^^ 1 = 1 := rfl; rw [h01] at hq0
        rcases signBit_cases _ with hs | hs <;> rw [hs] at hq0
        · rw [show Wmode (k - 1) d' d' 0 (d % 2) 1 1 = 16 * q0 by omega] at hd_11'; omega
        · rw [show Wmode (k - 1) d' d' 0 (d % 2) 1 1 = -(16 * q0) by omega] at hd_11'; omega

/-- **MASTER THEOREM F (`sum_diag_even_mod8`, UNCONDITIONAL FOR ALL `k ≥ 7`)**:
    `(∑_{d=0}^{2^(k-3)-1} ((even_w4_sub k d d / 2^(2k-6)) % 8)) % 8 = 4`! -/
theorem sum_diag_even_mod8 (k : Nat) (hk : k ≥ 7) :
    (sumInt (2 ^ (k - 3)) (fun d => (even_w4_sub k d d / (2 : Int) ^ (2 * k - 6)) % 8)) % 8 = 4 := by
  let m := k - 3; let H := 2 ^ m; let q := k - 4; let Q2 := 2 ^ q
  let K : Int := (2 : Int) ^ (2 * k - 6)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ q; rw [show m = q + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hKpos : (0 : Int) < K := by
    have hcast : K = ((2 ^ (2 * k - 6) : Nat) : Int) := by dsimp only [K]; push_cast; rfl
    rw [hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (k - 5) := by show 2 ^ q = 2 * 2 ^ (k - 5); rw [show q = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hpt : ∀ d, d < H →
      (even_w4_sub k d d / K) % 8 = if (1 ≤ d ∧ d ≤ Q2 - 2) ∨ d = Q2 then 4 else 0 := by
    intro d hd
    by_cases h0 : d = 0
    · subst h0
      have hne : ¬ ((1 ≤ 0 ∧ 0 ≤ Q2 - 2) ∨ 0 = Q2) := by omega
      simp only [hne, ↓reduceIte]
      rcases (Wmode_00_moments k (by omega)).2.2.2.2 with ⟨u, hu⟩
      have hrew : even_w4_sub k 0 0 = K * (8 * u) := by rw [hu]; dsimp only [K]; rw [Int.mul_left_comm, Int.mul_assoc]
      rw [hrew, Int.mul_ediv_cancel_left _ (by omega)]; omega
    · by_cases hH1 : d = H - 1
      · subst hH1
        have hne : ¬ ((1 ≤ H - 1 ∧ H - 1 ≤ Q2 - 2) ∨ H - 1 = Q2) := by omega
        simp only [hne, ↓reduceIte]
        rcases (Wmode_Hm1_Hm1_structure k (by omega)).2.2.2.2.2 with ⟨u, hu⟩
        have hrew : even_w4_sub k (H - 1) (H - 1) = K * (8 * u) := by rw [hu]; dsimp only [K]; rw [Int.mul_left_comm, Int.mul_assoc]
        rw [hrew, Int.mul_ediv_cancel_left _ (by omega)]; omega
      · have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ H - 2 := by omega
        rw [diag_even_w4_mod8 k d hk hd1 hd2, diag_I_val_div64_mod2 k d hk hd1 hd2]
        have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
        rw [hQ_eq]
        by_cases hc : d ≤ Q2 - 2 ∨ d = Q2
        · have hc' : (1 ≤ d ∧ d ≤ Q2 - 2) ∨ d = Q2 := by
            rcases hc with h | h
            · exact Or.inl ⟨hd1, h⟩
            · exact Or.inr h
          simp [hc, hc']
        · have hc' : ¬ ((1 ≤ d ∧ d ≤ Q2 - 2) ∨ d = Q2) := by rintro (⟨_, h⟩ | h) <;> exact hc (by omega)
          simp [hc, hc']
  change (sumInt H (fun d => (even_w4_sub k d d / K) % 8)) % 8 = 4
  rw [sumInt_congr hpt]
  have hsum_val : sumInt H (fun d => if (1 ≤ d ∧ d ≤ Q2 - 2) ∨ d = Q2 then (4 : Int) else 0) =
      4 * ((Q2 : Int) - 1) := by
    have hsplit : sumInt H (fun d => if (1 ≤ d ∧ d ≤ Q2 - 2) ∨ d = Q2 then (4 : Int) else 0) =
        sumInt H (fun d => if 1 ≤ d ∧ d ≤ Q2 - 2 then (4 : Int) else 0) +
        sumInt H (fun d => if d = Q2 then (4 : Int) else 0) := by
      rw [← sumInt_add]; apply sumInt_congr; intro d _
      by_cases h1 : 1 ≤ d ∧ d ≤ Q2 - 2 <;> by_cases h2 : d = Q2 <;> (try omega) <;> simp [h1, h2]
    rw [hsplit, sumInt_single H Q2 (by omega) 4]
    have hrange : ∀ n, n ≤ H →
        sumInt n (fun d => if 1 ≤ d ∧ d ≤ Q2 - 2 then (4 : Int) else 0) =
        if n ≤ 1 then 0 else if n ≤ Q2 - 1 then 4 * ((n : Int) - 1) else 4 * ((Q2 : Int) - 2) := by
      intro n
      induction n with
      | zero => intro _; simp [sumInt]
      | succ n ih =>
        intro hn
        simp only [sumInt]
        rw [ih (by omega)]
        by_cases h0 : n = 0
        · subst h0; simp
        · by_cases h1 : n ≤ Q2 - 2
          · have hcond : 1 ≤ n ∧ n ≤ Q2 - 2 := ⟨by omega, h1⟩
            simp only [hcond, and_self, ↓reduceIte]
            by_cases ha : n ≤ 1 <;> by_cases hb : n + 1 ≤ 1 <;> by_cases hc : n ≤ Q2 - 1 <;> by_cases hd' : n + 1 ≤ Q2 - 1 <;>
              simp only [ha, hb, hc, hd', ↓reduceIte] <;> omega
          · have hcond : ¬ (1 ≤ n ∧ n ≤ Q2 - 2) := by omega
            simp only [hcond, ↓reduceIte]
            by_cases ha : n ≤ 1 <;> by_cases hb : n + 1 ≤ 1 <;> by_cases hc : n ≤ Q2 - 1 <;> by_cases hd' : n + 1 ≤ Q2 - 1 <;>
              simp only [ha, hb, hc, hd', ↓reduceIte] <;> omega
    rw [hrange H (Nat.le_refl H)]
    simp only [show ¬ (H ≤ 1) by omega, show ¬ (H ≤ Q2 - 1) by omega, ↓reduceIte]; omega
  rw [hsum_val]; omega

end MultiplicationMagic
