/-
  DiagEvenLocal.lean — Section 1 & 2 of Theorem F (Local Identities, `bH` Split, & `V_5` Half-Space)
  ==================================================================================================
  Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero extra axioms.

  Contains:
    - `P4_val`, `Fmode_eq_modeVal16`, `P4_val_shift_Q2`, `P4_val_shift_Q2_comp`
    - `thm_bzero_local` (pure-Nat 128-state kernel `rfl` proof of the `b_zero` product identity!)
    - `thm_F_L2b_diag_special_exact` (pure-Nat 512-state butterfly `rfl` proof of exact `|W| % 8 = 4` vs `W = 0`!)
    - `Fmode_diag_sec_HH`, `Sdiag`, `Sdiag_symm`, `diag_sec_dvd32`
    - `Wmode_diag_sec_split`, `wht2D_signBit_dC_diag`
    - `diag_sec_v5_parity_diff`, `exists_surv_diag_sec_bH`, `diag_sec_bH_odd_structure`
-/

import MultiplicationMagic.MasterInduction

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 0: CORE HELPERS
-- ============================================================================

theorem add_mul_lt_sq {a b N : Nat} (ha : a < N) (hb : b < N) : a + N * b < N * N := by
  have h1 : N * b + N ≤ N * N := by
    have : N * (b + 1) ≤ N * N := Nat.mul_le_mul_left N hb
    rw [Nat.mul_succ] at this; exact this
  omega

theorem int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact h1

theorem int_sq_eq_one {a : Int} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have h1 : (a - 1) * (a + 1) = 0 := by grind
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · left; omega
  · right; omega

private theorem all1_d {f : Nat → Bool} (h : all1 f = true) {x : Nat} (hx : x < 2) : f x = true := by
  unfold all1 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
  · exact h.1
  · exact h.2

private theorem all2_d {f : Nat → Bool} (h : all2 f = true) {x : Nat} (hx : x < 4) : f x = true := by
  unfold all2 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem all3_d {f : Nat → Bool} (h : all3 f = true) {x : Nat} (hx : x < 8) : f x = true := by
  unfold all3 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem modeNat8_le_d (a b s t : Nat) : modeNat8 a b s t ≤ 2 := by
  unfold modeNat8; dsimp only; split
  · split <;> omega
  · omega

private theorem modeVal8_natAbs_d (v0 v1 s t : Nat) :
    (modeVal8 v0 v1 s t).natAbs = if ((v0 / 2) % 2 + (v1 / 2) % 2) % 2 = t then 1 else 0 := by
  unfold modeVal8 pm1; dsimp only; split
  · split <;> rfl
  · rfl

private theorem bf_le_add_d {x y m : Nat} (hx : x ≤ 2 * m) (hy : y ≤ 2 * m) : x + y ≤ 4 * m := by omega
private theorem bf_le_sub_d {x y m : Nat} (hx : x ≤ 2 * m) (hy : y ≤ 2 * m) : x + 2 * m - y ≤ 4 * m := by omega
private theorem bf_int_add_d (x y m : Nat) :
    ((x + y : Nat) : Int) - (2 * m : Int) = ((x : Int) - m) + ((y : Int) - m) := by omega
private theorem bf_int_sub_d {x y m : Nat} (hy : y ≤ 2 * m) :
    ((x + 2 * m - y : Nat) : Int) - (2 * m : Int) = ((x : Int) - m) - ((y : Int) - m) := by omega

private theorem lt2_cases_d {x : Nat} (hx : x < 2) : x = 0 ∨ x = 1 := by omega

private theorem ok16_ev_d {want w : Nat} {W : Int} (hwant : want < 2) (hW : W = (w : Int) - 16)
    (ho : (if (want == 0) = true then (w % 8 == 4) else (w == 16)) = true) :
    if (0 : Nat) = want then W.natAbs % 8 = 4 else W = 0 := by
  rcases lt2_cases_d hwant with rfl | rfl
  · simp only [↓reduceIte, beq_self_eq_true, beq_iff_eq] at ho ⊢; omega
  · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, show (0 : Nat) ≠ 1 by decide,
      ↓reduceIte, beq_iff_eq] at ho ⊢; omega

private theorem ok16_od_d {want w : Nat} {W : Int} (hwant : want < 2) (hW : W = (w : Int) - 16)
    (ho : (if (want == 1) = true then (w % 8 == 4) else (w == 16)) = true) :
    if (1 : Nat) = want then W.natAbs % 8 = 4 else W = 0 := by
  rcases lt2_cases_d hwant with rfl | rfl
  · simp only [show (0 == 1) = false by decide, Bool.false_eq_true, show (1 : Nat) ≠ 0 by decide,
      ↓reduceIte, beq_iff_eq] at ho ⊢; omega
  · simp only [↓reduceIte, beq_self_eq_true, beq_iff_eq] at ho ⊢; omega

private theorem fwht16_butterfly_eq_d
    (s0000 s0001 s0010 s0011 s0100 s0101 s0110 s0111
     s1000 s1001 s1010 s1011 s1100 s1101 s1110 s1111 : Int)
    (ax2 ay2 ax3 ay3 : Nat) (hax2 : ax2 < 2) (hay2 : ay2 < 2) (hax3 : ax3 < 2) (hay3 : ay3 < 2) :
    let ev (x2 y2 x3 y3 : Nat) : Int :=
      match x2, y2, x3, y3 with
      | 0, 0, 0, 0 => s0000 | 0, 0, 0, 1 => s0001 | 0, 0, 1, 0 => s0010 | 0, 0, 1, 1 => s0011
      | 0, 1, 0, 0 => s0100 | 0, 1, 0, 1 => s0101 | 0, 1, 1, 0 => s0110 | 0, 1, 1, 1 => s0111
      | 1, 0, 0, 0 => s1000 | 1, 0, 0, 1 => s1001 | 1, 0, 1, 0 => s1010 | 1, 0, 1, 1 => s1011
      | 1, 1, 0, 0 => s1100 | 1, 1, 0, 1 => s1101 | 1, 1, 1, 0 => s1110 | _, _, _, _ => s1111
    let op (b : Nat) (x y : Int) : Int := if b = 0 then x + y else x - y
    let a000 := op ay3 s0000 s0001; let a001 := op ay3 s0010 s0011
    let a010 := op ay3 s0100 s0101; let a011 := op ay3 s0110 s0111
    let a100 := op ay3 s1000 s1001; let a101 := op ay3 s1010 s1011
    let a110 := op ay3 s1100 s1101; let a111 := op ay3 s1110 s1111
    let b00 := op ax3 a000 a001; let b01 := op ax3 a010 a011
    let b10 := op ax3 a100 a101; let b11 := op ax3 a110 a111
    let c0 := op ay2 b00 b01; let c1 := op ay2 b10 b11
    sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
      pm1 (ax2 * x2 + ay2 * y2 + ax3 * x3 + ay3 * y3) * ev x2 y2 x3 y3)))) = op ax2 c0 c1 := by
  rcases (by omega : ax2 = 0 ∨ ax2 = 1) with rfl | rfl <;>
  rcases (by omega : ay2 = 0 ∨ ay2 = 1) with rfl | rfl <;>
  rcases (by omega : ax3 = 0 ∨ ax3 = 1) with rfl | rfl <;>
  rcases (by omega : ay3 = 0 ∨ ay3 = 1) with rfl | rfl <;>
  (dsimp only; simp [sumInt, pm1]; try omega)

private theorem bzero_finish (s0 s1 d0 dM2 C0 C1 M1 : Nat)
    (hst : (if (dM2 == 1 - d0) = true then
        (s0 == 1 || s0 == 3) && (s1 == 1 || s1 == 3) &&
        (s0 == s1) == (((1 - d0) + C0 + C1 + M1) % 2 == 0)
      else s0 == 2 && s1 == 2) = true) :
    ((s0 : Int) - 2) * ((s0 : Int) - 2) = (if dM2 = 1 - d0 then 1 else 0) ∧
    ((s1 : Int) - 2) * ((s1 : Int) - 2) = (if dM2 = 1 - d0 then 1 else 0) ∧
    ((s0 : Int) - 2) * ((s1 : Int) - 2) =
      signBit (1 - d0) * (if dM2 = 1 - d0 then signBit (C0 + C1 + M1) else 0) := by
  by_cases hM : dM2 = 1 - d0
  · simp only [hM, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hst ⊢
    rw [← signBit_add]
    rcases hst with ⟨⟨hs0v, hs1v⟩, hpar⟩
    have hpar_iff : s0 = s1 ↔ (1 - d0 + C0 + C1 + M1) % 2 = 0 := by
      constructor
      · intro he; rw [beq_iff_eq.mpr he] at hpar; exact beq_iff_eq.mp hpar.symm
      · intro he; rw [beq_iff_eq.mpr he] at hpar; exact beq_iff_eq.mp hpar
    have hadd_eq : 1 - d0 + (C0 + C1 + M1) = 1 - d0 + C0 + C1 + M1 := by omega
    rw [hadd_eq]; unfold signBit
    rcases hs0v with rfl | rfl <;> rcases hs1v with rfl | rfl
    · simp only [hpar_iff.mp rfl, ↓reduceIte]; decide
    · have hne : ¬ ((1 - d0 + C0 + C1 + M1) % 2 = 0) := fun h => by have := hpar_iff.mpr h; omega
      simp only [hne, ↓reduceIte]; decide
    · have hne : ¬ ((1 - d0 + C0 + C1 + M1) % 2 = 0) := fun h => by have := hpar_iff.mpr h; omega
      simp only [hne, ↓reduceIte]; decide
    · simp only [hpar_iff.mp rfl, ↓reduceIte]; decide
  · have hMb : (dM2 == 1 - d0) = false := by
      cases h : (dM2 == 1 - d0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hM
    simp only [hM, hMb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hst ⊢
    rw [hst.1, hst.2]; simp

private theorem int_4_dvd_ab {A B c0 c1 : Int}
    (hA : A * A = 0 ∨ A * A = 1) (hB : B * B = A * A)
    (hc0 : c0 = 1 ∨ c0 = -1) (hc1 : c1 = 1 ∨ c1 = -1) :
    (4 : Int) ∣ (A * c0 + B * c1 - (A * c0 * (A * c0) + A * c0 * (B * c1))) := by
  rcases hA with h0 | h1
  · have hA0 : A = 0 := int_sq_eq_zero h0
    have hB0 : B = 0 := int_sq_eq_zero (by rw [hB, h0])
    rw [hA0, hB0]; simp
  · rcases int_sq_eq_one h1 with rfl | rfl <;>
    rcases int_sq_eq_one (by rw [hB, h1]) with rfl | rfl <;>
    rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> decide

private theorem bH_odd_branch {b b0 : Nat} {v w0 : Int}
    (hb : b < 2) (hb0 : b0 < 2)
    (hdiff : (32 * v / 32 + w0 / 32) % 2 = if b = b0 then 0 else 1) :
    if b = (if (if w0 / 32 % 2 ≠ 0 then (1 : Nat) else 0) = 1 then b0 else 1 - b0) then
      32 * v / 32 % 2 ≠ 0
    else (64 : Int) ∣ (32 * v) := by
  by_cases hw : w0 / 32 % 2 = 0
  · have hwn : ¬ (w0 / 32 % 2 ≠ 0) := fun h => h hw
    simp only [hwn, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide] at hdiff ⊢
    · exact ⟨v / 2, by omega⟩
    · omega
    · omega
    · exact ⟨v / 2, by omega⟩
  · have h1 : (if w0 / 32 % 2 ≠ 0 then (1 : Nat) else 0) = 1 := by split; rfl; exact absurd hw ‹_›
    rw [h1]
    simp only [↓reduceIte]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide] at hdiff ⊢
    · omega
    · exact ⟨v / 2, by omega⟩
    · exact ⟨v / 2, by omega⟩
    · omega

private theorem mul_four_rearr (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b, ← Int.mul_assoc]

private theorem mul_sign_inv {e f g : Int} (he : e * e = 1) : (e * f) * (e * g) = 1 * (f * g) := by
  rw [mul_four_rearr, he]

private theorem mul_sign_inv_rev {e f g : Int} (he : e * e = 1) : (e * f) * (g * e) = 1 * (f * g) := by
  rw [Int.mul_comm g e, mul_sign_inv he]

private theorem xor_mod_two_pow_d (r x y : Nat) : (x ^^^ y) % 2 ^ r = (x % 2 ^ r) ^^^ (y % 2 ^ r) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < r
  · simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.testBit_xor]
  · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and, Nat.testBit_xor]; rfl

private theorem xor_div_two_pow_d (r x y : Nat) : (x ^^^ y) / 2 ^ r = (x / 2 ^ r) ^^^ (y / 2 ^ r) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]

private theorem xor_right_comm_d (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

private theorem bit_eq_testBit_d (j x : Nat) : bit j x = if x.testBit j then 1 else 0 := by
  unfold bit
  have h : x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
    calc x.testBit j = x.testBit (0 + j) := by rw [Nat.zero_add]
      _ = (x / 2 ^ j).testBit 0 := by rw [Nat.testBit_div_two_pow]
      _ = decide ((x / 2 ^ j) % 2 = 1) := Nat.testBit_zero _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with hm | hm <;> rw [hm] <;> rfl

private theorem mul_sign_eq_target_d {a s t : Int} (h : a * s = t) (hs : s = 1 ∨ s = -1) : a = t * s := by
  rcases hs with rfl | rfl
  · simp only [Int.mul_one] at h ⊢; exact h
  · simp only [Int.mul_neg, Int.mul_one] at h ⊢; omega

private theorem bzero_mod_arith {s0 s1 ssq spr S0 S1 Ssq u4 usq v0 v1 qdu q0 : Int}
    (hU0 : S0 = 8 * s0) (hU1 : S1 = 8 * s1) (hUsq : Ssq = 8 * ssq)
    (hUpr : 16 * qdu = 8 * spr ∨ -(16 * qdu) = 8 * spr)
    (hu4 : s0 + s1 - (ssq + spr) = 4 * u4) (husq : Ssq = 32 * usq)
    (hW0 : 2 * S0 = 32 * v0) (hW1 : 2 * S1 = 32 * v1) (hpar : qdu % 2 = q0 % 2) :
    (v0 + v1) % 2 = q0 % 2 := by
  rcases hUpr with h | h <;> omega

private theorem bzero_xor_finish {v0 v1 q0 : Int} (h : (v0 + v1) % 2 = q0 % 2) :
    ((if (32 * v0 / 32) % 2 ≠ 0 then (1 : Nat) else 0) +
     (if (32 * v1 / 32) % 2 ≠ 0 then 1 else 0)) % 2 = ((64 * q0 / 64) % 2).toNat := by
  have hv0 : 32 * v0 / 32 = v0 := by omega
  have hv1 : 32 * v1 / 32 = v1 := by omega
  have hq0 : 64 * q0 / 64 = q0 := by omega
  rw [hv0, hv1, hq0]
  split <;> split <;> omega

private theorem ite_bzero_xor {p0 p1 bz : Nat} (hp0 : p0 < 2) (hp1 : p1 < 2) (hbz : bz < 2) :
    ((if p0 = 1 then bz else 1 - bz) + (if p1 = 1 then bz else 1 - bz)) % 2 = (p0 + p1) % 2 := by
  rcases lt2_cases_d hp0 with rfl | rfl <;> rcases lt2_cases_d hp1 with rfl | rfl <;>
  rcases lt2_cases_d hbz with rfl | rfl <;> decide

private theorem add_mul_lt_two_mul {u b H : Nat} (hu : u < H) (hb : b < 2) : u + H * b < 2 * H := by
  rcases lt2_cases_d hb with rfl | rfl <;> omega

private theorem mul_sign_eq_one_d {a s : Int} (h : a * s = 1) (hs : s = 1 ∨ s = -1) : a = s := by
  rcases hs with rfl | rfl
  · simp only [Int.mul_one] at h; exact h
  · simp only [Int.mul_neg, Int.mul_one] at h; omega

private theorem bit_two_pow_sub_one_d {m j : Nat} (hj : j < m) : bit j (2 ^ m - 1) = 1 := by
  rw [bit_eq_testBit_d, Nat.testBit_two_pow_sub_one, decide_eq_true hj]; rfl

private theorem bit_xor_d (j a b : Nat) : bit j (a ^^^ b) = (bit j a + bit j b) % 2 := by
  rw [bit_eq_testBit_d, bit_eq_testBit_d, bit_eq_testBit_d, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> rfl

private theorem mul_one_sq {u : Int} : (1 * u) * (1 * u) = 1 * (u * u) := by
  simp only [Int.one_mul]

private theorem mul_one_prod {u v : Int} : (1 * u) * (1 * v) = 1 * (u * v) := by
  simp only [Int.one_mul]

private theorem sq_diff_4_d (z : Int) : (z + 1) * (z + 1) - (z - 1) * (z - 1) = 4 * z := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega

private theorem sdiag_sign_rearr {s b x y : Int} (hb : b * b = 1) :
    s * y + b * (s * x) = (s * b) * (x + b * y) := by grind

private theorem add4_rearr (a b c d : Int) : (a + b) + (c + d) = a + c + (b + d) := by omega

private theorem mod2_eq_of_ite10 {a b d : Nat} (hd : d < 2)
    (h : (if a % 2 = d then (1 : Nat) else 0) = if b % 2 = d then 1 else 0) :
    a % 2 = b % 2 := by
  split at h <;> split at h <;> omega

private theorem mod2_add_mod8 {a b c d x y d0 : Nat}
    (h : ((a + b) % 2 + (c + d) % 2) % 2 = (x % 8 % 2 + y % 8 % 2 + d0) % 2) :
    ((a + b) % 2 + (c + d) % 2) % 2 = ((x % 2 + y % 2) % 2 + d0) % 2 := by omega

private theorem sumInt2D_mul_split (H : Nat) (f : Nat → Nat → Int) :
    sumInt (H * 2) (fun u => sumInt (H * 2) (fun v => f u v)) =
    sumInt H (fun u0 => sumInt H (fun v0 => sumInt 2 (fun x2 => sumInt 2 (fun y2 => f (u0 + H * x2) (v0 + H * y2))))) := by
  rw [sumInt_mul_split, sumInt_swap]
  apply sumInt_congr; intro u0 _
  have h1 : sumInt 2 (fun x2 => sumInt (H * 2) (fun v => f (u0 + H * x2) v)) =
      sumInt 2 (fun x2 => sumInt H (fun v0 => sumInt 2 (fun y2 => f (u0 + H * x2) (v0 + H * y2)))) := by
    apply sumInt_congr; intro x2 _
    rw [sumInt_mul_split, sumInt_swap]
  rw [h1, sumInt_swap]

private theorem wmode_sec_4term (a b cu cv : Int) (buH bvH : Nat) (h1 : buH < 2) (h2 : bvH < 2) :
    (a * (cu * 1) * (cv * 1) + b * (cu * 1) * (cv * signBit bvH)) +
    (b * (cu * signBit buH) * (cv * 1) + a * (cu * signBit buH) * (cv * signBit bvH)) =
    (if buH = bvH then 2 * (a + signBit buH * b) else 0) * cu * cv := by
  rcases lt2_cases_d h1 with rfl | rfl <;> rcases lt2_cases_d h2 with rfl | rfl <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
      show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
      Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.zero_mul,
      Int.mul_add, Int.add_mul, Int.mul_assoc] <;> omega

-- ============================================================================
-- SECTION 1: `P4_val` WINDOW & PURE-NAT LOCAL KERNEL IDENTITIES
-- ============================================================================

/-- Exact 4-bit window `P4_val k u v = ((1 + 2*u)*(1 + 2*v)) / 2^(k - 3)` (`k ≥ 3`). -/
@[inline] def P4_val (k u v : Nat) : Nat := ((1 + 2 * u) * (1 + 2 * v)) / 2 ^ (k - 3)

theorem P4_val_div2 (k u v : Nat) (hk : k ≥ 3) : P4_val k u v / 2 = P_val k u v := by
  unfold P4_val P_val
  rw [Nat.div_div_eq_div_mul]
  have hp : 2 ^ (k - 3) * 2 = 2 ^ (k - 2) := by
    have : k - 2 = (k - 3) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hp]

theorem Fmode_eq_modeVal16 (k ap aq sig t u v : Nat) (hk : k ≥ 3) :
    Fmode k ap aq sig t u v =
    modeVal16 (P4_val k u v % 16) (P4_val k (u ^^^ ap) (v ^^^ aq) % 16) sig t := by
  rw [Fmode_eq_modeVal8 k ap aq sig t u v (by omega)]
  unfold modeVal16
  have h1 : P4_val k u v % 16 / 2 = P_val k u v % 8 := by
    rw [← P4_val_div2 k u v hk]; omega
  have h2 : P4_val k (u ^^^ ap) (v ^^^ aq) % 16 / 2 = P_val k (u ^^^ ap) (v ^^^ aq) % 8 := by
    rw [← P4_val_div2 k (u ^^^ ap) (v ^^^ aq) hk]; omega
  rw [h1, h2]

/-- Shift of `P4_val k` by `(Q2 * X, Q2 * Y)` mod 16 (`Q2 = 2^(k - 4)`, `k ≥ 7`). -/
theorem P4_val_shift_Q2 (k u0 v0 X Y : Nat) (hk : k ≥ 7) :
    let Q2 := 2 ^ (k - 4)
    P4_val k (u0 + Q2 * X) (v0 + Q2 * Y) % 16 =
    (P4_val k u0 v0 % 16 + X * (1 + 2 * (v0 % 8)) + Y * (1 + 2 * (u0 % 8))) % 16 := by
  dsimp only; unfold P4_val
  let Q2 := 2 ^ (k - 4)
  have h2Q : 2 ^ (k - 3) = 2 * Q2 := by
    have : k - 3 = (k - 4) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h16Q : 16 ∣ 2 * Q2 := by
    refine ⟨2 ^ (k - 7), ?_⟩
    have : k - 4 = (k - 7) + 3 := by omega
    show 2 * 2 ^ (k - 4) = 16 * 2 ^ (k - 7)
    rw [this, Nat.pow_add]; grind
  have hexp : (1 + 2 * (u0 + Q2 * X)) * (1 + 2 * (v0 + Q2 * Y)) =
      (1 + 2 * u0) * (1 + 2 * v0) +
      2 ^ (k - 3) * (X * (1 + 2 * v0) + Y * (1 + 2 * u0) + 2 * Q2 * X * Y) := by
    rw [h2Q]; grind
  rw [hexp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rcases h16Q with ⟨qQ, hqQ⟩
  have hterm : 2 * Q2 * X * Y = 16 * (qQ * X * Y) := by rw [hqQ]; grind
  have hv : v0 = 8 * (v0 / 8) + v0 % 8 := (Nat.div_add_mod v0 8).symm
  have hu : u0 = 8 * (u0 / 8) + u0 % 8 := (Nat.div_add_mod u0 8).symm
  have hmod16 : (1 + 2 * u0) * (1 + 2 * v0) / 2 ^ (k - 3) +
      (X * (1 + 2 * v0) + Y * (1 + 2 * u0) + 2 * Q2 * X * Y) =
      ((1 + 2 * u0) * (1 + 2 * v0) / 2 ^ (k - 3) +
        X * (1 + 2 * (v0 % 8)) + Y * (1 + 2 * (u0 % 8))) +
      16 * (X * (v0 / 8) + Y * (u0 / 8) + qQ * X * Y) := by
    rw [hterm]
    have hlin : X * (1 + 2 * v0) + Y * (1 + 2 * u0) =
        X * (1 + 2 * (v0 % 8)) + Y * (1 + 2 * (u0 % 8)) + 16 * (X * (v0 / 8) + Y * (u0 / 8)) := by
      conv => lhs; rw [hv, hu]
      grind
    grind
  rw [hmod16, Nat.add_mul_mod_self_left]; omega

/-- Complement shift `P4_val k ((u0 ^^^ (Q2 - 1)) + Q2 * X) ((v0 ^^^ (Q2 - 1)) + Q2 * Y) % 16` (`k ≥ 7`). -/
theorem P4_val_shift_Q2_comp (k u0 v0 X Y : Nat) (hk : k ≥ 7)
    (hu0 : u0 < 2 ^ (k - 4)) (hv0 : v0 < 2 ^ (k - 4)) (hX : X < 4) (hY : Y < 4) :
    let Q2 := 2 ^ (k - 4)
    P4_val k ((u0 ^^^ (Q2 - 1)) + Q2 * X) ((v0 ^^^ (Q2 - 1)) + Q2 * Y) % 16 =
    (P4_val k u0 v0 % 16 + 128 - (1 + 2 * (v0 % 8)) - (1 + 2 * (u0 % 8)) -
      X * (1 + 2 * (v0 % 8)) - Y * (1 + 2 * (u0 % 8))) % 16 := by
  dsimp only; unfold P4_val
  let Q2 := 2 ^ (k - 4)
  have hu_c : u0 ^^^ (Q2 - 1) = Q2 - 1 - u0 := xor_pow_sub_one_eq_sub hu0
  have hv_c : v0 ^^^ (Q2 - 1) = Q2 - 1 - v0 := xor_pow_sub_one_eq_sub hv0
  rw [hu_c, hv_c]
  have h2Q : 2 ^ (k - 3) = 2 * Q2 := by
    have : k - 3 = (k - 4) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h16Q : 16 ∣ 2 * Q2 := by
    refine ⟨2 ^ (k - 7), ?_⟩
    have : k - 4 = (k - 7) + 3 := by omega
    show 2 * 2 ^ (k - 4) = 16 * 2 ^ (k - 7)
    rw [this, Nat.pow_add]; grind
  have hQge8 : Q2 ≥ 8 := by
    have : 2 ^ 3 ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hmulX : 2 * Q2 * (1 + X) = 2 * Q2 + 2 * (Q2 * X) := by grind
  have hmulY : 2 * Q2 * (1 + Y) = 2 * Q2 + 2 * (Q2 * Y) := by grind
  have hA : 1 + 2 * (Q2 - 1 - u0 + Q2 * X) = 2 * Q2 * (1 + X) - (1 + 2 * u0) := by omega
  have hB : 1 + 2 * (Q2 - 1 - v0 + Q2 * Y) = 2 * Q2 * (1 + Y) - (1 + 2 * v0) := by omega
  rw [hA, hB]
  let A := 2 * Q2 * (1 + X); let B := 2 * Q2 * (1 + Y)
  let a := 1 + 2 * u0; let b := 1 + 2 * v0
  have hleA : a ≤ A := by
    have : 2 * Q2 ≤ A := Nat.le_mul_of_pos_right _ (by omega); omega
  have hleB : b ≤ B := by
    have : 2 * Q2 ≤ B := Nat.le_mul_of_pos_right _ (by omega); omega
  have hprod_nat : (A - a) * (B - b) + 2 ^ (k - 3) * ((1 + X) * b + (1 + Y) * a) =
      a * b + 2 ^ (k - 3) * (2 * Q2 * (1 + X) * (1 + Y)) := by
    have h1 := Nat.mul_sub_right_distrib A a (B - b)
    have h2 := Nat.mul_sub_left_distrib A B b
    have h3 := Nat.mul_sub_left_distrib a B b
    have h4 : a * B ≤ A * B := Nat.mul_le_mul_right B hleA
    have h5 : a * b ≤ a * B := Nat.mul_le_mul_left a hleB
    have h6 : A * b ≤ A * B := Nat.mul_le_mul_left A hleB
    have h7 : a * (B - b) ≤ A * (B - b) := Nat.mul_le_mul_right (B - b) hleA
    have hAB : 2 ^ (k - 3) * (2 * Q2 * (1 + X) * (1 + Y)) = A * B := by rw [h2Q]; dsimp only [A, B]; grind
    have hAbBa : 2 ^ (k - 3) * ((1 + X) * b + (1 + Y) * a) = A * b + a * B := by rw [h2Q]; dsimp only [A, B]; grind
    rw [h1, h2, h3, hAB, hAbBa]; omega
  have hdiv := congrArg (· / 2 ^ (k - 3)) hprod_nat
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)] at hdiv
  rcases h16Q with ⟨qQ, hqQ⟩
  have h16_term : 2 * Q2 * (1 + X) * (1 + Y) = 16 * (qQ * (1 + X) * (1 + Y)) := by rw [hqQ]; grind
  have hv : v0 = 8 * (v0 / 8) + v0 % 8 := (Nat.div_add_mod v0 8).symm
  have hu : u0 = 8 * (u0 / 8) + u0 % 8 := (Nat.div_add_mod u0 8).symm
  have hlin : (1 + X) * b + (1 + Y) * a =
      (1 + X) * (1 + 2 * (v0 % 8)) + (1 + Y) * (1 + 2 * (u0 % 8)) +
      16 * ((1 + X) * (v0 / 8) + (1 + Y) * (u0 / 8)) := by
    dsimp only [a, b]; conv => lhs; rw [hv, hu]
    grind
  have hbound : (1 + X) * (1 + 2 * (v0 % 8)) + (1 + Y) * (1 + 2 * (u0 % 8)) ≤ 120 := by
    have : v0 % 8 ≤ 7 := by omega
    have : u0 % 8 ≤ 7 := by omega
    have : (1 + X) * (1 + 2 * (v0 % 8)) ≤ 4 * 15 := Nat.mul_le_mul (by omega) (by omega)
    have : (1 + Y) * (1 + 2 * (u0 % 8)) ≤ 4 * 15 := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [h16_term, hlin] at hdiv
  have hX_exp : (1 + X) * (1 + 2 * (v0 % 8)) = (1 + 2 * (v0 % 8)) + X * (1 + 2 * (v0 % 8)) := by grind
  have hY_exp : (1 + Y) * (1 + 2 * (u0 % 8)) = (1 + 2 * (u0 % 8)) + Y * (1 + 2 * (u0 % 8)) := by grind
  dsimp only [A, B, a, b] at hdiv; omega

/-- Pure-Nat 128-state checker for the `b_zero` product identity (offset +2 for `s0, s1 ∈ {-1,0,+1}`):
    `s0_off = 2 + f00 ± f01 ∈ {0..4}`, `s0 = (s0_off : Int) - 2`! -/
private def check_bzero_nat (d0 d1 q1 P0 P1 : Nat) : Bool :=
  let d4 := d0 + 2 * d1
  let a0 := 1 + 2 * q1
  let a1 := 1 + 2 * xor2 q1 d4
  let b_zero := 1 - (d0 + d1) % 2
  let f00 := modeNat8 (P0 % 8) (P1 % 8) 0 d0
  let f01 := modeNat8 ((P0 + a0) % 8) ((P1 + a1) % 8) 0 d0
  let f10 := modeNat8 (P0 % 8) (P1 % 8) 1 (1 - d0)
  let f11 := modeNat8 ((P0 + a0) % 8) ((P1 + a1) % 8) 1 (1 - d0)
  -- Offset +2: s = f0 + f1 (if b_zero = 0) else f0 + 2 - f1 (so s - 2 = (f0 - 1) + (-1)^b_zero * (f1 - 1)!)
  let s0 := if b_zero == 0 then f00 + f01 else f00 + 2 - f01
  let s1 := if b_zero == 0 then f10 + f11 else f10 + 2 - f11
  let dM2 := (P0 % 2 + P1 % 2) % 2
  let C0 := (P0 / 2) % 2; let C1 := (P1 / 2) % 2; let M1 := P1 % 2
  if dM2 == 1 - d0 then
    (s0 == 1 || s0 == 3) && (s1 == 1 || s1 == 3) &&
    ((s0 == s1) == (((1 - d0) + C0 + C1 + M1) % 2 == 0))
  else
    (s0 == 2) && (s1 == 2)

private def check_bzero_all : Bool :=
  all1 fun d0 => all1 fun d1 => all1 fun q1 => all2 fun P0 => all2 fun P1 =>
    check_bzero_nat d0 d1 q1 P0 P1

private theorem check_bzero_all_true : check_bzero_all = true := rfl

theorem thm_bzero_local (d0 d1 v4 P0 P1 : Nat) (hd0 : d0 < 2) (hd1 : d1 < 2) :
    let d4 := d0 + 2 * d1
    let a0 := 1 + 2 * v4; let a1 := 1 + 2 * xor2 v4 d4
    let b_zero := 1 - (d0 + d1) % 2
    let s0 := modeVal8 (P0 % 8) (P1 % 8) 0 d0 +
              signBit b_zero * modeVal8 ((P0 + a0) % 8) ((P1 + a1) % 8) 0 d0
    let s1 := modeVal8 (P0 % 8) (P1 % 8) 1 (1 - d0) +
              signBit b_zero * modeVal8 ((P0 + a0) % 8) ((P1 + a1) % 8) 1 (1 - d0)
    let dM2 := (P0 % 2 + P1 % 2) % 2
    let fprev : Int :=
      if dM2 = 1 - d0 then signBit ((P0 / 2 % 2) + (P1 / 2 % 2) + P1 % 2) else 0
    s0 * s0 = (if dM2 = 1 - d0 then 1 else 0) ∧
    s1 * s1 = (if dM2 = 1 - d0 then 1 else 0) ∧
    s0 * s1 = signBit (1 - d0) * fprev := by
  dsimp only
  have hst := check_bzero_all_true; unfold check_bzero_all at hst
  have hst := all1_d hst hd0; have hst := all1_d hst hd1
  have hst := all1_d hst (Nat.mod_lt v4 (by decide))
  have hst := all2_d hst (Nat.mod_lt P0 (by decide)); have hst := all2_d hst (Nat.mod_lt P1 (by decide))
  unfold check_bzero_nat at hst
  -- Reduce (P0, P1, v4) -> (P0%4, P1%4, v4%2)!
  have hred : ∀ sig tv,
      modeVal8 (P0 % 8) (P1 % 8) sig tv +
        signBit (1 - (d0 + d1) % 2) *
        modeVal8 ((P0 + (1 + 2 * v4)) % 8) ((P1 + (1 + 2 * xor2 v4 (d0 + 2 * d1))) % 8) sig tv =
      pm1 (P0 / 4 + P1 / 4) *
      (modeVal8 (P0 % 4 % 8) (P1 % 4 % 8) sig tv +
        signBit (1 - (d0 + d1) % 2) *
        modeVal8 ((P0 % 4 + (1 + 2 * (v4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * d1))) % 8) sig tv) := by
    intro sig tv
    have h0 := modeVal8_mod4_shift P0 P1 0 0 sig tv
    have h1 := modeVal8_uv_mod2 P0 P1 1 0 0 v4 (d0 + 2 * d1) (d0 + 2 * d1) sig tv
    have h1s := modeVal8_mod4_shift P0 P1 (1 + 2 * (v4 % 2)) (1 + 2 * xor2 (v4 % 2) (d0 + 2 * d1)) sig tv
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h0 h1 h1s
    rw [h0, h1, h1s]; grind
  rw [hred 0 d0, hred 1 (1 - d0)]
  have hpm2 : pm1 (P0 / 4 + P1 / 4) * pm1 (P0 / 4 + P1 / 4) = 1 := signBit_sq _
  have h1 : ∀ a : Int, (pm1 (P0 / 4 + P1 / 4) * a) * (pm1 (P0 / 4 + P1 / 4) * a) = a * a := fun a => by
    have : (pm1 (P0 / 4 + P1 / 4) * a) * (pm1 (P0 / 4 + P1 / 4) * a) =
        (pm1 (P0 / 4 + P1 / 4) * pm1 (P0 / 4 + P1 / 4)) * (a * a) := by grind
    rw [this, hpm2, Int.one_mul]
  have h2 : ∀ a b : Int, (pm1 (P0 / 4 + P1 / 4) * a) * (pm1 (P0 / 4 + P1 / 4) * b) = a * b := fun a b => by
    have : (pm1 (P0 / 4 + P1 / 4) * a) * (pm1 (P0 / 4 + P1 / 4) * b) =
        (pm1 (P0 / 4 + P1 / 4) * pm1 (P0 / 4 + P1 / 4)) * (a * b) := by grind
    rw [this, hpm2, Int.one_mul]
  rw [h1, h1, h2]
  simp only [modeVal8_eq_nat]
  have hm0 : P0 % 4 % 2 = P0 % 2 := by omega
  have hm1 : P1 % 4 % 2 = P1 % 2 := by omega
  have hc0 : P0 % 4 / 2 % 2 = P0 / 2 % 2 := by omega
  have hc1 : P1 % 4 / 2 % 2 = P1 / 2 % 2 := by omega
  rw [hm0, hm1, hc0, hc1] at hst
  -- Relate `((f0 : Int) - 1) + signBit b_zero * ((f1 : Int) - 1)` to `(s : Int) - 2`!
  have hs_off : ∀ f0 f1 : Nat, f0 ≤ 2 → f1 ≤ 2 →
      ((f0 : Int) - 1) + signBit (1 - (d0 + d1) % 2) * ((f1 : Int) - 1) =
      ((if (1 - (d0 + d1) % 2 == 0) = true then f0 + f1 else f0 + 2 - f1 : Nat) : Int) - 2 := by
    intro f0 f1 hf0 hf1
    rcases (by omega : (d0 + d1) % 2 = 0 ∨ (d0 + d1) % 2 = 1) with he | he <;> rw [he]
    · simp only [show (1 - 0 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show signBit (1 - 0) = -1 by decide]; omega
    · simp only [show (1 - 1 == 0) = true by decide, ↓reduceIte,
        show signBit (1 - 1) = 1 by decide]; omega
  rw [hs_off _ _ (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _),
      hs_off _ _ (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _)]
  exact bzero_finish _ _ d0 ((P0 % 2 + P1 % 2) % 2) (P0 / 2 % 2) (P1 / 2 % 2) (P1 % 2) hst

/-- Pure-Nat 4-stage butterfly checker for the 8 `ax2 = ay2` Walsh outputs of `special16Proj`:
    runs 512 states in pure `Nat` (~0.03s kernel `rfl`!) and verifies exact `|W| % 8 = 4` vs `W = 0`! -/
private def check16FWHT_diag (want : Nat)
    (e0000 e0001 e0010 e0011 e0100 e0101 e0110 e0111
     e1000 e1001 e1010 e1011 e1100 e1101 e1110 e1111 : Nat) : Bool :=
  let a0000 := e0000 + e0001; let a0001 := e0000 + 2 - e0001
  let a0010 := e0010 + e0011; let a0011 := e0010 + 2 - e0011
  let a0100 := e0100 + e0101; let a0101 := e0100 + 2 - e0101
  let a0110 := e0110 + e0111; let a0111 := e0110 + 2 - e0111
  let a1000 := e1000 + e1001; let a1001 := e1000 + 2 - e1001
  let a1010 := e1010 + e1011; let a1011 := e1010 + 2 - e1011
  let a1100 := e1100 + e1101; let a1101 := e1100 + 2 - e1101
  let a1110 := e1110 + e1111; let a1111 := e1110 + 2 - e1111
  let b0000 := a0000 + a0010; let b0010 := a0000 + 4 - a0010
  let b0001 := a0001 + a0011; let b0011 := a0001 + 4 - a0011
  let b0100 := a0100 + a0110; let b0110 := a0100 + 4 - a0110
  let b0101 := a0101 + a0111; let b0111 := a0101 + 4 - a0111
  let b1000 := a1000 + a1010; let b1010 := a1000 + 4 - a1010
  let b1001 := a1001 + a1011; let b1011 := a1001 + 4 - a1011
  let b1100 := a1100 + a1110; let b1110 := a1100 + 4 - a1110
  let b1101 := a1101 + a1111; let b1111 := a1101 + 4 - a1111
  let c0000 := b0000 + b0100; let c0100 := b0000 + 8 - b0100
  let c0001 := b0001 + b0101; let c0101 := b0001 + 8 - b0101
  let c0010 := b0010 + b0110; let c0110 := b0010 + 8 - b0110
  let c0011 := b0011 + b0111; let c0111 := b0011 + 8 - b0111
  let c1000 := b1000 + b1100; let c1100 := b1000 + 8 - b1100
  let c1001 := b1001 + b1101; let c1101 := b1001 + 8 - b1101
  let c1010 := b1010 + b1110; let c1110 := b1010 + 8 - b1110
  let c1011 := b1011 + b1111; let c1111 := b1011 + 8 - b1111
  -- Check the 8 `ax2 = ay2` outputs:
  --   ax2=ay2=0: c00** + c10** (where ** = ax3 ay3)
  --   ax2=ay2=1: c01** + 16 - c11** (where ** = ax3 ay3)
  let ok_ev (w : Nat) : Bool := if want == 0 then w % 8 == 4 else w == 16
  let ok_od (w : Nat) : Bool := if want == 1 then w % 8 == 4 else w == 16
  ok_ev (c0000 + c1000) && ok_ev (c0011 + c1011) &&
  ok_od (c0001 + c1001) && ok_od (c0010 + c1010) &&
  ok_ev (c0100 + 16 - c1100) && ok_ev (c0111 + 16 - c1111) &&
  ok_od (c0101 + 16 - c1101) && ok_od (c0110 + 16 - c1110)

private def check_L2b_diag_red (isH2m1 sigma u4 v4 P4 : Nat) : Bool :=
  let t_sec := (isH2m1 + sigma) % 2
  let a := 1 + 2 * v4; let b := 1 + 2 * u4
  let ev (x2 y2 x3 y3 : Nat) : Nat :=
    let X := x3 + 2 * x2; let Y := y3 + 2 * y2
    let V0 := (P4 + X * a + Y * b) % 16
    let V1 := if isH2m1 == 0 then
                (P4 + ((1 - x3) + 2 * x2) * a + ((1 - y3) + 2 * y2) * b) % 16
              else
                (P4 + 128 - a - b - X * a - Y * b) % 16
    modeNat8 (V0 / 2) (V1 / 2) sigma t_sec
  let want := if isH2m1 == 1 then 0 else sigma
  check16FWHT_diag want
    (ev 0 0 0 0) (ev 0 0 0 1) (ev 0 0 1 0) (ev 0 0 1 1)
    (ev 0 1 0 0) (ev 0 1 0 1) (ev 0 1 1 0) (ev 0 1 1 1)
    (ev 1 0 0 0) (ev 1 0 0 1) (ev 1 0 1 0) (ev 1 0 1 1)
    (ev 1 1 0 0) (ev 1 1 0 1) (ev 1 1 1 0) (ev 1 1 1 1)

private def check_L2b_diag_all : Bool :=
  all1 fun isH2m1 => all1 fun sigma => all2 fun u4 => all2 fun v4 => all3 fun P4 =>
    check_L2b_diag_red isH2m1 sigma u4 v4 P4

private theorem check_L2b_diag_all_true : check_L2b_diag_all = true := rfl

private theorem check16FWHT_diag_sound (want : Nat) (hwant : want < 2)
    {e0000 e0001 e0010 e0011 e0100 e0101 e0110 e0111
     e1000 e1001 e1010 e1011 e1100 e1101 e1110 e1111 : Nat}
    (h0000 : e0000 ≤ 2) (h0001 : e0001 ≤ 2) (h0010 : e0010 ≤ 2) (h0011 : e0011 ≤ 2)
    (h0100 : e0100 ≤ 2) (h0101 : e0101 ≤ 2) (h0110 : e0110 ≤ 2) (h0111 : e0111 ≤ 2)
    (h1000 : e1000 ≤ 2) (h1001 : e1001 ≤ 2) (h1010 : e1010 ≤ 2) (h1011 : e1011 ≤ 2)
    (h1100 : e1100 ≤ 2) (h1101 : e1101 ≤ 2) (h1110 : e1110 ≤ 2) (h1111 : e1111 ≤ 2)
    (h : check16FWHT_diag want e0000 e0001 e0010 e0011 e0100 e0101 e0110 e0111
      e1000 e1001 e1010 e1011 e1100 e1101 e1110 e1111 = true)
    (bH ax3 ay3 : Nat) (hbH : bH < 2) (hax3 : ax3 < 2) (hay3 : ay3 < 2) :
    let W := sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
      pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) *
      match x2, y2, x3, y3 with
      | 0, 0, 0, 0 => (e0000 : Int) - 1 | 0, 0, 0, 1 => (e0001 : Int) - 1
      | 0, 0, 1, 0 => (e0010 : Int) - 1 | 0, 0, 1, 1 => (e0011 : Int) - 1
      | 0, 1, 0, 0 => (e0100 : Int) - 1 | 0, 1, 0, 1 => (e0101 : Int) - 1
      | 0, 1, 1, 0 => (e0110 : Int) - 1 | 0, 1, 1, 1 => (e0111 : Int) - 1
      | 1, 0, 0, 0 => (e1000 : Int) - 1 | 1, 0, 0, 1 => (e1001 : Int) - 1
      | 1, 0, 1, 0 => (e1010 : Int) - 1 | 1, 0, 1, 1 => (e1011 : Int) - 1
      | 1, 1, 0, 0 => (e1100 : Int) - 1 | 1, 1, 0, 1 => (e1101 : Int) - 1
      | 1, 1, 1, 0 => (e1110 : Int) - 1 | _, _, _, _ => (e1111 : Int) - 1))))
    if (ax3 + ay3) % 2 = want then W.natAbs % 8 = 4 else W = 0 := by
  unfold check16FWHT_diag at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h00, h11⟩, h01⟩, h10⟩, h00b⟩, h11b⟩, h01b⟩, h10b⟩
  let a0000 := e0000 + e0001; let a0001 := e0000 + 2 - e0001
  let a0010 := e0010 + e0011; let a0011 := e0010 + 2 - e0011
  let a0100 := e0100 + e0101; let a0101 := e0100 + 2 - e0101
  let a0110 := e0110 + e0111; let a0111 := e0110 + 2 - e0111
  let a1000 := e1000 + e1001; let a1001 := e1000 + 2 - e1001
  let a1010 := e1010 + e1011; let a1011 := e1010 + 2 - e1011
  let a1100 := e1100 + e1101; let a1101 := e1100 + 2 - e1101
  let a1110 := e1110 + e1111; let a1111 := e1110 + 2 - e1111
  have la0000 : a0000 ≤ 4 := bf_le_add_d (m := 1) h0000 h0001
  have la0001 : a0001 ≤ 4 := bf_le_sub_d (m := 1) h0000 h0001
  have la0010 : a0010 ≤ 4 := bf_le_add_d (m := 1) h0010 h0011
  have la0011 : a0011 ≤ 4 := bf_le_sub_d (m := 1) h0010 h0011
  have la0100 : a0100 ≤ 4 := bf_le_add_d (m := 1) h0100 h0101
  have la0101 : a0101 ≤ 4 := bf_le_sub_d (m := 1) h0100 h0101
  have la0110 : a0110 ≤ 4 := bf_le_add_d (m := 1) h0110 h0111
  have la0111 : a0111 ≤ 4 := bf_le_sub_d (m := 1) h0110 h0111
  have la1000 : a1000 ≤ 4 := bf_le_add_d (m := 1) h1000 h1001
  have la1001 : a1001 ≤ 4 := bf_le_sub_d (m := 1) h1000 h1001
  have la1010 : a1010 ≤ 4 := bf_le_add_d (m := 1) h1010 h1011
  have la1011 : a1011 ≤ 4 := bf_le_sub_d (m := 1) h1010 h1011
  have la1100 : a1100 ≤ 4 := bf_le_add_d (m := 1) h1100 h1101
  have la1101 : a1101 ≤ 4 := bf_le_sub_d (m := 1) h1100 h1101
  have la1110 : a1110 ≤ 4 := bf_le_add_d (m := 1) h1110 h1111
  have la1111 : a1111 ≤ 4 := bf_le_sub_d (m := 1) h1110 h1111
  let b0000 := a0000 + a0010; let b0010 := a0000 + 4 - a0010
  let b0001 := a0001 + a0011; let b0011 := a0001 + 4 - a0011
  let b0100 := a0100 + a0110; let b0110 := a0100 + 4 - a0110
  let b0101 := a0101 + a0111; let b0111 := a0101 + 4 - a0111
  let b1000 := a1000 + a1010; let b1010 := a1000 + 4 - a1010
  let b1001 := a1001 + a1011; let b1011 := a1001 + 4 - a1011
  let b1100 := a1100 + a1110; let b1110 := a1100 + 4 - a1110
  let b1101 := a1101 + a1111; let b1111 := a1101 + 4 - a1111
  have lb0000 : b0000 ≤ 8 := bf_le_add_d (m := 2) la0000 la0010
  have lb0010 : b0010 ≤ 8 := bf_le_sub_d (m := 2) la0000 la0010
  have lb0001 : b0001 ≤ 8 := bf_le_add_d (m := 2) la0001 la0011
  have lb0011 : b0011 ≤ 8 := bf_le_sub_d (m := 2) la0001 la0011
  have lb0100 : b0100 ≤ 8 := bf_le_add_d (m := 2) la0100 la0110
  have lb0110 : b0110 ≤ 8 := bf_le_sub_d (m := 2) la0100 la0110
  have lb0101 : b0101 ≤ 8 := bf_le_add_d (m := 2) la0101 la0111
  have lb0111 : b0111 ≤ 8 := bf_le_sub_d (m := 2) la0101 la0111
  have lb1000 : b1000 ≤ 8 := bf_le_add_d (m := 2) la1000 la1010
  have lb1010 : b1010 ≤ 8 := bf_le_sub_d (m := 2) la1000 la1010
  have lb1001 : b1001 ≤ 8 := bf_le_add_d (m := 2) la1001 la1011
  have lb1011 : b1011 ≤ 8 := bf_le_sub_d (m := 2) la1001 la1011
  have lb1100 : b1100 ≤ 8 := bf_le_add_d (m := 2) la1100 la1110
  have lb1110 : b1110 ≤ 8 := bf_le_sub_d (m := 2) la1100 la1110
  have lb1101 : b1101 ≤ 8 := bf_le_add_d (m := 2) la1101 la1111
  have lb1111 : b1111 ≤ 8 := bf_le_sub_d (m := 2) la1101 la1111
  let c0000 := b0000 + b0100; let c0100 := b0000 + 8 - b0100
  let c0001 := b0001 + b0101; let c0101 := b0001 + 8 - b0101
  let c0010 := b0010 + b0110; let c0110 := b0010 + 8 - b0110
  let c0011 := b0011 + b0111; let c0111 := b0011 + 8 - b0111
  let c1000 := b1000 + b1100; let c1100 := b1000 + 8 - b1100
  let c1001 := b1001 + b1101; let c1101 := b1001 + 8 - b1101
  let c1010 := b1010 + b1110; let c1110 := b1010 + 8 - b1110
  let c1011 := b1011 + b1111; let c1111 := b1011 + 8 - b1111
  have lc1100 : c1100 ≤ 16 := bf_le_sub_d (m := 4) lb1000 lb1100
  have lc1101 : c1101 ≤ 16 := bf_le_sub_d (m := 4) lb1001 lb1101
  have lc1110 : c1110 ≤ 16 := bf_le_sub_d (m := 4) lb1010 lb1110
  have lc1111 : c1111 ≤ 16 := bf_le_sub_d (m := 4) lb1011 lb1111
  have ea0000 : (a0000 : Int) - 2 = ((e0000 : Int) - 1) + ((e0001 : Int) - 1) := bf_int_add_d _ _ 1
  have ea0001 : (a0001 : Int) - 2 = ((e0000 : Int) - 1) - ((e0001 : Int) - 1) := bf_int_sub_d (m := 1) h0001
  have ea0010 : (a0010 : Int) - 2 = ((e0010 : Int) - 1) + ((e0011 : Int) - 1) := bf_int_add_d _ _ 1
  have ea0011 : (a0011 : Int) - 2 = ((e0010 : Int) - 1) - ((e0011 : Int) - 1) := bf_int_sub_d (m := 1) h0011
  have ea0100 : (a0100 : Int) - 2 = ((e0100 : Int) - 1) + ((e0101 : Int) - 1) := bf_int_add_d _ _ 1
  have ea0101 : (a0101 : Int) - 2 = ((e0100 : Int) - 1) - ((e0101 : Int) - 1) := bf_int_sub_d (m := 1) h0101
  have ea0110 : (a0110 : Int) - 2 = ((e0110 : Int) - 1) + ((e0111 : Int) - 1) := bf_int_add_d _ _ 1
  have ea0111 : (a0111 : Int) - 2 = ((e0110 : Int) - 1) - ((e0111 : Int) - 1) := bf_int_sub_d (m := 1) h0111
  have ea1000 : (a1000 : Int) - 2 = ((e1000 : Int) - 1) + ((e1001 : Int) - 1) := bf_int_add_d _ _ 1
  have ea1001 : (a1001 : Int) - 2 = ((e1000 : Int) - 1) - ((e1001 : Int) - 1) := bf_int_sub_d (m := 1) h1001
  have ea1010 : (a1010 : Int) - 2 = ((e1010 : Int) - 1) + ((e1011 : Int) - 1) := bf_int_add_d _ _ 1
  have ea1011 : (a1011 : Int) - 2 = ((e1010 : Int) - 1) - ((e1011 : Int) - 1) := bf_int_sub_d (m := 1) h1011
  have ea1100 : (a1100 : Int) - 2 = ((e1100 : Int) - 1) + ((e1101 : Int) - 1) := bf_int_add_d _ _ 1
  have ea1101 : (a1101 : Int) - 2 = ((e1100 : Int) - 1) - ((e1101 : Int) - 1) := bf_int_sub_d (m := 1) h1101
  have ea1110 : (a1110 : Int) - 2 = ((e1110 : Int) - 1) + ((e1111 : Int) - 1) := bf_int_add_d _ _ 1
  have ea1111 : (a1111 : Int) - 2 = ((e1110 : Int) - 1) - ((e1111 : Int) - 1) := bf_int_sub_d (m := 1) h1111
  have eb0000 : (b0000 : Int) - 4 = ((a0000 : Int) - 2) + ((a0010 : Int) - 2) := bf_int_add_d _ _ 2
  have eb0010 : (b0010 : Int) - 4 = ((a0000 : Int) - 2) - ((a0010 : Int) - 2) := bf_int_sub_d (m := 2) la0010
  have eb0001 : (b0001 : Int) - 4 = ((a0001 : Int) - 2) + ((a0011 : Int) - 2) := bf_int_add_d _ _ 2
  have eb0011 : (b0011 : Int) - 4 = ((a0001 : Int) - 2) - ((a0011 : Int) - 2) := bf_int_sub_d (m := 2) la0011
  have eb0100 : (b0100 : Int) - 4 = ((a0100 : Int) - 2) + ((a0110 : Int) - 2) := bf_int_add_d _ _ 2
  have eb0110 : (b0110 : Int) - 4 = ((a0100 : Int) - 2) - ((a0110 : Int) - 2) := bf_int_sub_d (m := 2) la0110
  have eb0101 : (b0101 : Int) - 4 = ((a0101 : Int) - 2) + ((a0111 : Int) - 2) := bf_int_add_d _ _ 2
  have eb0111 : (b0111 : Int) - 4 = ((a0101 : Int) - 2) - ((a0111 : Int) - 2) := bf_int_sub_d (m := 2) la0111
  have eb1000 : (b1000 : Int) - 4 = ((a1000 : Int) - 2) + ((a1010 : Int) - 2) := bf_int_add_d _ _ 2
  have eb1010 : (b1010 : Int) - 4 = ((a1000 : Int) - 2) - ((a1010 : Int) - 2) := bf_int_sub_d (m := 2) la1010
  have eb1001 : (b1001 : Int) - 4 = ((a1001 : Int) - 2) + ((a1011 : Int) - 2) := bf_int_add_d _ _ 2
  have eb1011 : (b1011 : Int) - 4 = ((a1001 : Int) - 2) - ((a1011 : Int) - 2) := bf_int_sub_d (m := 2) la1011
  have eb1100 : (b1100 : Int) - 4 = ((a1100 : Int) - 2) + ((a1110 : Int) - 2) := bf_int_add_d _ _ 2
  have eb1110 : (b1110 : Int) - 4 = ((a1100 : Int) - 2) - ((a1110 : Int) - 2) := bf_int_sub_d (m := 2) la1110
  have eb1101 : (b1101 : Int) - 4 = ((a1101 : Int) - 2) + ((a1111 : Int) - 2) := bf_int_add_d _ _ 2
  have eb1111 : (b1111 : Int) - 4 = ((a1101 : Int) - 2) - ((a1111 : Int) - 2) := bf_int_sub_d (m := 2) la1111
  have ec0000 : (c0000 : Int) - 8 = ((b0000 : Int) - 4) + ((b0100 : Int) - 4) := bf_int_add_d _ _ 4
  have ec0100 : (c0100 : Int) - 8 = ((b0000 : Int) - 4) - ((b0100 : Int) - 4) := bf_int_sub_d (m := 4) lb0100
  have ec0001 : (c0001 : Int) - 8 = ((b0001 : Int) - 4) + ((b0101 : Int) - 4) := bf_int_add_d _ _ 4
  have ec0101 : (c0101 : Int) - 8 = ((b0001 : Int) - 4) - ((b0101 : Int) - 4) := bf_int_sub_d (m := 4) lb0101
  have ec0010 : (c0010 : Int) - 8 = ((b0010 : Int) - 4) + ((b0110 : Int) - 4) := bf_int_add_d _ _ 4
  have ec0110 : (c0110 : Int) - 8 = ((b0010 : Int) - 4) - ((b0110 : Int) - 4) := bf_int_sub_d (m := 4) lb0110
  have ec0011 : (c0011 : Int) - 8 = ((b0011 : Int) - 4) + ((b0111 : Int) - 4) := bf_int_add_d _ _ 4
  have ec0111 : (c0111 : Int) - 8 = ((b0011 : Int) - 4) - ((b0111 : Int) - 4) := bf_int_sub_d (m := 4) lb0111
  have ec1000 : (c1000 : Int) - 8 = ((b1000 : Int) - 4) + ((b1100 : Int) - 4) := bf_int_add_d _ _ 4
  have ec1100 : (c1100 : Int) - 8 = ((b1000 : Int) - 4) - ((b1100 : Int) - 4) := bf_int_sub_d (m := 4) lb1100
  have ec1001 : (c1001 : Int) - 8 = ((b1001 : Int) - 4) + ((b1101 : Int) - 4) := bf_int_add_d _ _ 4
  have ec1101 : (c1101 : Int) - 8 = ((b1001 : Int) - 4) - ((b1101 : Int) - 4) := bf_int_sub_d (m := 4) lb1101
  have ec1010 : (c1010 : Int) - 8 = ((b1010 : Int) - 4) + ((b1110 : Int) - 4) := bf_int_add_d _ _ 4
  have ec1110 : (c1110 : Int) - 8 = ((b1010 : Int) - 4) - ((b1110 : Int) - 4) := bf_int_sub_d (m := 4) lb1110
  have ec1011 : (c1011 : Int) - 8 = ((b1011 : Int) - 4) + ((b1111 : Int) - 4) := bf_int_add_d _ _ 4
  have ec1111 : (c1111 : Int) - 8 = ((b1011 : Int) - 4) - ((b1111 : Int) - 4) := bf_int_sub_d (m := 4) lb1111
  have ew00  : ((c0000 + c1000 : Nat) : Int) - 16 = ((c0000 : Int) - 8) + ((c1000 : Int) - 8) := bf_int_add_d _ _ 8
  have ew01  : ((c0001 + c1001 : Nat) : Int) - 16 = ((c0001 : Int) - 8) + ((c1001 : Int) - 8) := bf_int_add_d _ _ 8
  have ew10  : ((c0010 + c1010 : Nat) : Int) - 16 = ((c0010 : Int) - 8) + ((c1010 : Int) - 8) := bf_int_add_d _ _ 8
  have ew11  : ((c0011 + c1011 : Nat) : Int) - 16 = ((c0011 : Int) - 8) + ((c1011 : Int) - 8) := bf_int_add_d _ _ 8
  have ew00b : ((c0100 + 16 - c1100 : Nat) : Int) - 16 = ((c0100 : Int) - 8) - ((c1100 : Int) - 8) := bf_int_sub_d (m := 8) lc1100
  have ew01b : ((c0101 + 16 - c1101 : Nat) : Int) - 16 = ((c0101 : Int) - 8) - ((c1101 : Int) - 8) := bf_int_sub_d (m := 8) lc1101
  have ew10b : ((c0110 + 16 - c1110 : Nat) : Int) - 16 = ((c0110 : Int) - 8) - ((c1110 : Int) - 8) := bf_int_sub_d (m := 8) lc1110
  have ew11b : ((c0111 + 16 - c1111 : Nat) : Int) - 16 = ((c0111 : Int) - 8) - ((c1111 : Int) - 8) := bf_int_sub_d (m := 8) lc1111
  rw [ec0000, ec1000, eb0000, eb0100, eb1000, eb1100, ea0000, ea0010, ea0100, ea0110, ea1000, ea1010, ea1100, ea1110] at ew00
  rw [ec0001, ec1001, eb0001, eb0101, eb1001, eb1101, ea0001, ea0011, ea0101, ea0111, ea1001, ea1011, ea1101, ea1111] at ew01
  rw [ec0010, ec1010, eb0010, eb0110, eb1010, eb1110, ea0000, ea0010, ea0100, ea0110, ea1000, ea1010, ea1100, ea1110] at ew10
  rw [ec0011, ec1011, eb0011, eb0111, eb1011, eb1111, ea0001, ea0011, ea0101, ea0111, ea1001, ea1011, ea1101, ea1111] at ew11
  rw [ec0100, ec1100, eb0000, eb0100, eb1000, eb1100, ea0000, ea0010, ea0100, ea0110, ea1000, ea1010, ea1100, ea1110] at ew00b
  rw [ec0101, ec1101, eb0001, eb0101, eb1001, eb1101, ea0001, ea0011, ea0101, ea0111, ea1001, ea1011, ea1101, ea1111] at ew01b
  rw [ec0110, ec1110, eb0010, eb0110, eb1010, eb1110, ea0000, ea0010, ea0100, ea0110, ea1000, ea1010, ea1100, ea1110] at ew10b
  rw [ec0111, ec1111, eb0011, eb0111, eb1011, eb1111, ea0001, ea0011, ea0101, ea0111, ea1001, ea1011, ea1101, ea1111] at ew11b
  have hfwht := fwht16_butterfly_eq_d
    ((e0000 : Int) - 1) ((e0001 : Int) - 1) ((e0010 : Int) - 1) ((e0011 : Int) - 1)
    ((e0100 : Int) - 1) ((e0101 : Int) - 1) ((e0110 : Int) - 1) ((e0111 : Int) - 1)
    ((e1000 : Int) - 1) ((e1001 : Int) - 1) ((e1010 : Int) - 1) ((e1011 : Int) - 1)
    ((e1100 : Int) - 1) ((e1101 : Int) - 1) ((e1110 : Int) - 1) ((e1111 : Int) - 1)
    bH bH ax3 ay3 hbH hbH hax3 hay3
  rcases lt2_cases_d hbH with rfl | rfl <;>
  rcases lt2_cases_d hax3 with rfl | rfl <;>
  rcases lt2_cases_d hay3 with rfl | rfl
  · exact ok16_ev_d hwant (hfwht.trans ew00.symm) h00
  · exact ok16_od_d hwant (hfwht.trans ew01.symm) h01
  · exact ok16_od_d hwant (hfwht.trans ew10.symm) h10
  · exact ok16_ev_d hwant (hfwht.trans ew11.symm) h11
  · exact ok16_ev_d hwant (hfwht.trans ew00b.symm) h00b
  · exact ok16_od_d hwant (hfwht.trans ew01b.symm) h01b
  · exact ok16_od_d hwant (hfwht.trans ew10b.symm) h10b
  · exact ok16_ev_d hwant (hfwht.trans ew11b.symm) h11b

theorem thm_F_L2b_diag_special_exact (isH2m1 sigma u8 v8 P4 bH ax3 ay3 : Nat)
    (hd : isH2m1 < 2) (hsig : sigma < 2) (hu8 : u8 < 8) (hv8 : v8 < 8)
    (hbH : bH < 2) (hax3 : ax3 < 2) (hay3 : ay3 < 2) :
    let W := special16Proj isH2m1 sigma u8 v8 P4 bH bH ax3 ay3
    if (ax3 + ay3) % 2 = (if isH2m1 = 1 then 0 else sigma) then W.natAbs % 8 = 4 else W = 0 := by
  dsimp only
  have hred : special16Proj isH2m1 sigma u8 v8 P4 bH bH ax3 ay3 =
      pm1 (u8 / 4 + v8 / 4) * special16Proj isH2m1 sigma (u8 % 4) (v8 % 4) (P4 % 8) bH bH ax3 ay3 := by
    unfold special16Proj
    rw [← sumInt_mul_left]; apply sumInt_congr; intro x2 hx2
    rw [← sumInt_mul_left]; apply sumInt_congr; intro y2 hy2
    rw [← sumInt_mul_left]; apply sumInt_congr; intro x3 hx3
    rw [← sumInt_mul_left]; apply sumInt_congr; intro y3 hy3
    rw [special16Pt_reduce isH2m1 sigma u8 v8 P4 x2 y2 x3 y3 hu8 hv8 hx2 hy2 hx3 hy3]
    exact Int.mul_left_comm _ _ _
  rw [hred]
  suffices hs : if (ax3 + ay3) % 2 = (if isH2m1 = 1 then 0 else sigma) then
      (special16Proj isH2m1 sigma (u8 % 4) (v8 % 4) (P4 % 8) bH bH ax3 ay3).natAbs % 8 = 4
      else special16Proj isH2m1 sigma (u8 % 4) (v8 % 4) (P4 % 8) bH bH ax3 ay3 = 0 by
    rcases signBit_cases (u8 / 4 + v8 / 4) with hp | hp
    · change pm1 (u8 / 4 + v8 / 4) = 1 at hp; rw [hp]
      by_cases hcond : (ax3 + ay3) % 2 = (if isH2m1 = 1 then 0 else sigma) <;>
        simp only [hcond, ↓reduceIte] at hs ⊢ <;> simpa using hs
    · change pm1 (u8 / 4 + v8 / 4) = -1 at hp; rw [hp]
      by_cases hcond : (ax3 + ay3) % 2 = (if isH2m1 = 1 then 0 else sigma) <;>
        simp only [hcond, ↓reduceIte] at hs ⊢ <;> simpa using hs
  have hst := check_L2b_diag_all_true; unfold check_L2b_diag_all at hst
  have hst := all1_d hst hd; have hst := all1_d hst hsig
  have hst := all2_d hst (Nat.mod_lt u8 (by decide)); have hst := all2_d hst (Nat.mod_lt v8 (by decide))
  have hst := all3_d hst (Nat.mod_lt P4 (by decide))
  unfold check_L2b_diag_red at hst
  have hwant_eq : (if (isH2m1 == 1) = true then 0 else sigma) = if isH2m1 = 1 then 0 else sigma := by
    by_cases h : isH2m1 = 1 <;> simp [h]
  rw [hwant_eq] at hst
  have hs := check16FWHT_diag_sound (if isH2m1 = 1 then 0 else sigma) (by split <;> omega)
    (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _)
    (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _)
    (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _)
    (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _) (modeNat8_le_d _ _ _ _)
    hst bH ax3 ay3 hbH hax3 hay3
  have heq : special16Proj isH2m1 sigma (u8 % 4) (v8 % 4) (P4 % 8) bH bH ax3 ay3 =
      sumInt 2 (fun x2 => sumInt 2 (fun y2 => sumInt 2 (fun x3 => sumInt 2 (fun y3 =>
        pm1 (bH * x2 + bH * y2 + ax3 * x3 + ay3 * y3) *
        match x2, y2, x3, y3 with
        | 0, 0, 0, 0 => (modeNat8 ((P4 % 8 + (0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 0) * (1 + 2 * (v8 % 4)) - (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 0, 0, 1 => (modeNat8 ((P4 % 8 + (0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 0) * (1 + 2 * (v8 % 4)) - (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 0, 1, 0 => (modeNat8 ((P4 % 8 + (1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 0) * (1 + 2 * (v8 % 4)) - (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 0, 1, 1 => (modeNat8 ((P4 % 8 + (1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 0) * (1 + 2 * (v8 % 4)) - (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 1, 0, 0 => (modeNat8 ((P4 % 8 + (0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 0) * (1 + 2 * (v8 % 4)) - (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 1, 0, 1 => (modeNat8 ((P4 % 8 + (0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 0) * (1 + 2 * (v8 % 4)) - (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 1, 1, 0 => (modeNat8 ((P4 % 8 + (1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 0) * (1 + 2 * (v8 % 4)) - (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 0, 1, 1, 1 => (modeNat8 ((P4 % 8 + (1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 0) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 0) * (1 + 2 * (v8 % 4)) - (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 0, 0, 0 => (modeNat8 ((P4 % 8 + (0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 1) * (1 + 2 * (v8 % 4)) - (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 0, 0, 1 => (modeNat8 ((P4 % 8 + (0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 1) * (1 + 2 * (v8 % 4)) - (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 0, 1, 0 => (modeNat8 ((P4 % 8 + (1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 1) * (1 + 2 * (v8 % 4)) - (0 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 0, 1, 1 => (modeNat8 ((P4 % 8 + (1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 1) * (1 + 2 * (v8 % 4)) - (1 + 2 * 0) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 1, 0, 0 => (modeNat8 ((P4 % 8 + (0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 1) * (1 + 2 * (v8 % 4)) - (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 1, 0, 1 => (modeNat8 ((P4 % 8 + (0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 0 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (0 + 2 * 1) * (1 + 2 * (v8 % 4)) - (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | 1, 1, 1, 0 => (modeNat8 ((P4 % 8 + (1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 1) * (1 + 2 * (v8 % 4)) - (0 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1
        | _, _, _, _ => (modeNat8 ((P4 % 8 + (1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 / 2) ((if isH2m1 == 0 then (P4 % 8 + (1 - 1 + 2 * 1) * (1 + 2 * (v8 % 4)) + (1 - 1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16 else (P4 % 8 + 128 - (1 + 2 * (v8 % 4)) - (1 + 2 * (u8 % 4)) - (1 + 2 * 1) * (1 + 2 * (v8 % 4)) - (1 + 2 * 1) * (1 + 2 * (u8 % 4))) % 16) / 2) sigma ((isH2m1 + sigma) % 2) : Int) - 1)))) := by
    unfold special16Proj
    apply sumInt_congr; intro x2 hx2; apply sumInt_congr; intro y2 hy2
    apply sumInt_congr; intro x3 hx3; apply sumInt_congr; intro y3 hy3
    congr 1
    rcases (by omega : x2 = 0 ∨ x2 = 1) with rfl | rfl <;>
    rcases (by omega : y2 = 0 ∨ y2 = 1) with rfl | rfl <;>
    rcases (by omega : x3 = 0 ∨ x3 = 1) with rfl | rfl <;>
    rcases (by omega : y3 = 0 ∨ y3 = 1) with rfl | rfl <;>
    (unfold special16Pt modeVal16; rw [modeVal8_eq_nat]; by_cases h0' : isH2m1 = 0 <;> simp [h0'])
  rw [heq]; exact hs

-- ============================================================================
-- SECTION 2: REUSABLE DIAGONAL SECONDARY HELPERS, `bH` SPLIT, & `V_5` STRUCTURE
-- ============================================================================

/-- Exact `(H, H)` invariance of diagonal secondary mode `Fmode k d d sig tv` (`k ≥ 6`, `d < H`). -/
theorem Fmode_diag_sec_HH (k d sig u v : Nat) (hk : k ≥ 6)
    (hd : d < 2 ^ (k - 3)) (hsig : sig < 2) (hu : u < 2 ^ (k - 2)) (hv : v < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    Fmode k d d sig tv (u ^^^ H) (v ^^^ H) = Fmode k d d sig tv u v := by
  dsimp only
  have h := Fmode_f3_sec_HH k d d sig u v hk hd hd rfl hsig hu hv
  dsimp only at h
  have htv : (d % 2 + sig) % 2 = if sig = 0 then d % 2 else 1 - d % 2 := by
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hpar : (d / 2 % 2 + d / 2 % 2) % 2 = 0 := by omega
  rw [htv, ← signBit_mod2 (d / 2 % 2 + d / 2 % 2), hpar] at h
  simpa [signBit] using h

/-- Exact `dom = 1 - d % 2` on interior diagonal `1 ≤ d ≤ H - 2` (`k ≥ 6`):
    every secondary mode is divisible by `32`! -/
theorem diag_sec_dvd32 (k d sig bu bv : Nat) (hk : k ≥ 6)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2)
    (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    (32 : Int) ∣ Wmode k d d sig tv bu bv := by
  dsimp only
  let H := 2 ^ (k - 3); let R := 2 ^ (k - 2); let d0 := d % 2
  let tv := if sig = 0 then d0 else 1 - d0
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have ih := indHyp_all k hk
  have hnc : ¬ ((d = 0 ∨ d = R - 1) ∧ (d = 0 ∨ d = R - 1)) := by omega
  rcases ih.2.1 d d (by omega) (by omega) hnc with ⟨dom, hdom_lt, hdom⟩
  have h00 := ih.2.2.1 d hd1 hd2
  have hd_00 := hdom 0 d0 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hS00 : isSurvG8 k d d 0 d0 0 0 := by
    unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
    rw [← signBit_mod2 (d0 + d % 2), show (d0 + d % 2) % 2 = 0 by omega]; decide
  have hdom_ne : d0 ≠ dom := by
    intro heq
    have hcond : (0 + d0) % 2 = dom ∧ isSurvG8 k d d 0 d0 0 0 := ⟨by omega, hS00⟩
    simp only [hcond, ↓reduceIte] at hd_00
    rcases h00 with ⟨q, hq⟩
    change Wmode k d d 0 d0 0 0 = 32 * q at hq
    rw [hq] at hd_00
    apply hd_00
    have hdiv : (32 * q) / 16 = 2 * q := by
      rw [show (32 : Int) * q = (2 * q) * 16 by omega, Int.mul_ediv_cancel _ (by decide)]
    rw [hdiv]; omega
  have htv_lt : tv < 2 := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hst : (sig + tv) % 2 = d0 := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have h := hdom sig tv bu bv hsig htv_lt hbu hbv
  by_cases hS : isSurvG8 k d d sig tv bu bv
  · simp only [hst, hdom_ne, false_and, ↓reduceIte, hS] at h; exact h
  · simp only [hS, and_false, ↓reduceIte] at h; rw [h]; exact ⟨0, by omega⟩

/-- Half-space folded secondary diagonal function on `[0, H)^2` (`H = 2^(k - 3)`):
    `Sdiag k d sig bH u0 v0 = F_sec(u0, v0) + (-1)^bH * F_sec(u0 + H, v0)`! -/
def Sdiag (k d sig bH u0 v0 : Nat) : Int :=
  let tv := if sig = 0 then d % 2 else 1 - d % 2
  let H := 2 ^ (k - 3)
  Fmode k d d sig tv u0 v0 + signBit bH * Fmode k d d sig tv (u0 + H) v0

/-- Reusable `G_8'` symmetries of `Sdiag k d sig bH` on `[0, H)^2` (`k ≥ 6`, `d < H`). -/
theorem Sdiag_symm (k d sig bH : Nat) (hk : k ≥ 6) (hd : d < 2 ^ (k - 3)) (hsig : sig < 2) :
    let H := 2 ^ (k - 3); let tv := if sig = 0 then d % 2 else 1 - d % 2
    (∀ u v, u < H → v < H → Sdiag k d sig bH (u ^^^ (H - 1)) v = signBit (sig + bH) * Sdiag k d sig bH u v) ∧
    (∀ u v, u < H → v < H → Sdiag k d sig bH u (v ^^^ (H - 1)) = signBit (sig + bH) * Sdiag k d sig bH u v) ∧
    (∀ u v, u < H → v < H → Sdiag k d sig bH (u ^^^ d) (v ^^^ d) = signBit (sig * tv) * Sdiag k d sig bH u v) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let d0 := d % 2
  let tv := if sig = 0 then d0 else 1 - d0
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hR2H : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hR1 : R - 1 = (H - 1) + H := by dsimp only [R, r, H, m]; omega
  have htv_lt : tv < 2 := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hst_R : signBit (tv + d0) = signBit sig := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · simp only [↓reduceIte]; rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv; unfold Sdiag; dsimp only [H, m, d0]
    have hx1 : u ^^^ (H - 1) = (u + H) ^^^ (R - 1) := by
      rw [hR1]; have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 1) (a2 := H - 1) (b2 := 1) hu (by omega)
      simp only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] at this; exact this.symm
    have hx2 : (u ^^^ (H - 1)) + H = u ^^^ (R - 1) := by
      rw [hR1]; have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 0) (a2 := H - 1) (b2 := 1) hu (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
    change Fmode k d d sig tv (u ^^^ (H - 1)) v + signBit bH * Fmode k d d sig tv ((u ^^^ (H - 1)) + H) v =
      signBit (sig + bH) * (Fmode k d d sig tv u v + signBit bH * Fmode k d d sig tv (u + H) v)
    rw [hx2, hx1,
        Fmode_symm_ubar k d d sig tv (u + H) v (by omega) (by rw [hR2H]; omega) (by dsimp only [H, m]; rw [hR2H]; omega) htv_lt,
        Fmode_symm_ubar k d d sig tv u v (by omega) (by rw [hR2H]; omega) (by rw [hR2H]; omega) htv_lt]
    rw [hst_R, signBit_add]
    exact sdiag_sign_rearr (signBit_sq bH)
  · intro u v hu hv; unfold Sdiag; dsimp only [H, m, d0]
    have hy1 : v ^^^ (H - 1) = (v + H) ^^^ (R - 1) := by
      rw [hR1]; have := xor_add_mul_pow (r := m) (a1 := v) (b1 := 1) (a2 := H - 1) (b2 := 1) hv (by omega)
      simp only [Nat.mul_one, Nat.xor_self, Nat.mul_zero, Nat.add_zero] at this; exact this.symm
    change Fmode k d d sig tv u (v ^^^ (H - 1)) + signBit bH * Fmode k d d sig tv (u + H) (v ^^^ (H - 1)) =
      signBit (sig + bH) * (Fmode k d d sig tv u v + signBit bH * Fmode k d d sig tv (u + H) v)
    rw [hy1,
        Fmode_symm_vbar k d d sig tv u (v + H) (by omega) (by rw [hR2H]; omega) (by dsimp only [H, m]; rw [hR2H]; omega) htv_lt,
        Fmode_symm_vbar k d d sig tv (u + H) (v + H) (by omega) (by rw [hR2H]; omega) (by dsimp only [H, m]; rw [hR2H]; omega) htv_lt]
    rw [hst_R, signBit_add]
    have hF1 : Fmode k d d sig tv u (v + H) = Fmode k d d sig tv (u + H) v := by
      have hx : u = (u + H) ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 1) (a2 := 0) (b2 := 1) hu hHpos
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.xor_self, Nat.mul_one] at this; exact this.symm
      have hy : v + H = v ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := v) (b1 := 0) (a2 := 0) (b2 := 1) hv hHpos
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      conv => lhs; rw [hx, hy]
      exact Fmode_diag_sec_HH k d sig (u + H) v hk hd hsig (by dsimp only [H, m]; rw [hR2H]; omega) (by rw [hR2H]; omega)
    have hF2 : Fmode k d d sig tv (u + H) (v + H) = Fmode k d d sig tv u v := by
      have hx : u + H = u ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) hu hHpos
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      have hy : v + H = v ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := v) (b1 := 0) (a2 := 0) (b2 := 1) hv hHpos
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      rw [hx, hy]; exact Fmode_diag_sec_HH k d sig u v hk hd hsig (by rw [hR2H]; omega) (by rw [hR2H]; omega)
    rw [hF1, hF2]
    exact sdiag_sign_rearr (signBit_sq bH)
  · intro u v hu hv; unfold Sdiag; dsimp only [H, m, d0]
    have hx : (u ^^^ d) + H = (u + H) ^^^ d := by
      have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 1) (a2 := d) (b2 := 0) hu hd
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this.symm
    change Fmode k d d sig tv (u ^^^ d) (v ^^^ d) + signBit bH * Fmode k d d sig tv ((u ^^^ d) + H) (v ^^^ d) =
      signBit (sig * tv) * (Fmode k d d sig tv u v + signBit bH * Fmode k d d sig tv (u + H) v)
    rw [hx,
        Fmode_symm_shift k d d sig tv u v htv_lt,
        Fmode_symm_shift k d d sig tv (u + H) v htv_lt,
        Int.mul_add, Int.mul_left_comm (signBit bH)]

/-- Exact `bH` split of `Wmode` on interior diagonal secondary modes (`k ≥ 6`, `d < H`). -/
theorem Wmode_diag_sec_split (k d sig bu bv : Nat) (hk : k ≥ 6)
    (hd : d < 2 ^ (k - 3)) (hsig : sig < 2) (hbu : bu < 2 ^ (k - 2)) (hbv : bv < 2 ^ (k - 2)) :
    let H := 2 ^ (k - 3)
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    Wmode k d d sig tv bu bv =
    if bu / H = bv / H then 2 * wht2D (k - 3) (Sdiag k d sig (bu / H)) (bu % H) (bv % H) else 0 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let tv := if sig = 0 then d % 2 else 1 - d % 2
  have hr : r = m + 1 := by omega
  have hR2H : 2 ^ (k - 2) = H * 2 := by rw [show k - 2 = m + 1 by omega, Nat.pow_succ]
  have hbu_lt : bu % H < H := Nat.mod_lt bu (Nat.two_pow_pos _)
  have hbv_lt : bv % H < H := Nat.mod_lt bv (Nat.two_pow_pos _)
  have hbu_d : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbu; omega)
  have hbv_d : bv / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbv; omega)
  unfold Wmode wht2D
  change sumInt R (fun u => sumInt R (fun v => Fmode k d d sig tv u v * chi r bu u * chi r bv v)) = _
  rw [show R = H * 2 from hR2H, sumInt2D_mul_split]
  have hterm : ∀ u0 v0, u0 < H → v0 < H →
      sumInt 2 (fun x2 => sumInt 2 (fun y2 =>
        Fmode k d d sig tv (u0 + H * x2) (v0 + H * y2) * chi r bu (u0 + H * x2) * chi r bv (v0 + H * y2))) =
      (if bu / H = bv / H then 2 * Sdiag k d sig (bu / H) u0 v0 else 0) *
      chi m (bu % H) u0 * chi m (bv % H) v0 := by
    intro u0 v0 hu0 hv0
    simp only [sumInt, Int.zero_add]
    have hchi_u : ∀ x2, x2 < 2 → chi r bu (u0 + H * x2) = chi m (bu % H) u0 * signBit (bu / H * x2) := by
      intro x2 hx2
      have hbu_eq : bu = bu % H + H * (bu / H) := by have := Nat.div_add_mod bu H; omega
      conv => lhs; rw [hbu_eq]
      have := chi_add_split m 1 (bu % H) (bu / H) u0 x2 hbu_lt hu0
      rw [← hr] at this; rw [this]; congr 1
      rw [chi_bit0 1 (bu / H) x2 (by decide) hbu_d, Nat.mod_eq_of_lt hx2]
    have hchi_v : ∀ y2, y2 < 2 → chi r bv (v0 + H * y2) = chi m (bv % H) v0 * signBit (bv / H * y2) := by
      intro y2 hy2
      have hbv_eq : bv = bv % H + H * (bv / H) := by have := Nat.div_add_mod bv H; omega
      conv => lhs; rw [hbv_eq]
      have := chi_add_split m 1 (bv % H) (bv / H) v0 y2 hbv_lt hv0
      rw [← hr] at this; rw [this]; congr 1
      rw [chi_bit0 1 (bv / H) y2 (by decide) hbv_d, Nat.mod_eq_of_lt hy2]
    rw [hchi_u 0 (by decide), hchi_u 1 (by decide), hchi_v 0 (by decide), hchi_v 1 (by decide)]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    have hF11 : Fmode k d d sig tv (u0 + H) (v0 + H) = Fmode k d d sig tv u0 v0 := by
      have hx : u0 + H = u0 ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 0) (a2 := 0) (b2 := 1) hu0 (Nat.two_pow_pos _)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      have hy : v0 + H = v0 ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := 0) (a2 := 0) (b2 := 1) hv0 (Nat.two_pow_pos _)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      rw [hx, hy]; exact Fmode_diag_sec_HH k d sig u0 v0 hk hd hsig (by rw [hR2H]; omega) (by rw [hR2H]; omega)
    have hF01 : Fmode k d d sig tv u0 (v0 + H) = Fmode k d d sig tv (u0 + H) v0 := by
      have hx : u0 = (u0 + H) ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := 1) (a2 := 0) (b2 := 1) hu0 (Nat.two_pow_pos _)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.xor_self, Nat.mul_one] at this; exact this.symm
      have hy : v0 + H = v0 ^^^ H := by
        have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := 0) (a2 := 0) (b2 := 1) hv0 (Nat.two_pow_pos _)
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor, Nat.mul_one] at this; exact this.symm
      conv => lhs; rw [hx, hy]
      exact Fmode_diag_sec_HH k d sig (u0 + H) v0 hk hd hsig (by rw [hR2H]; omega) (by rw [hR2H]; omega)
    rw [hF11, hF01]
    unfold Sdiag; dsimp only [m, H, tv]
    have h4t := wmode_sec_4term (Fmode k d d sig tv u0 v0) (Fmode k d d sig tv (u0 + H) v0)
      (chi m (bu % H) u0) (chi m (bv % H) v0) (bu / H) (bv / H) hbu_d hbv_d
    simp only [show signBit 0 = 1 by decide] at h4t ⊢
    exact h4t
  rw [sumInt_congr (fun u0 hu0 => sumInt_congr (fun v0 hv0 => hterm u0 v0 hu0 hv0))]
  by_cases heq : bu / H = bv / H
  · have heq' : bu / 2 ^ (k - 3) = bv / 2 ^ (k - 3) := heq
    simp only [heq', ↓reduceIte]; rw [← sumInt_mul_left]
    apply sumInt_congr; intro u0 _; rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 _
    simp only [heq, ↓reduceIte, Int.mul_assoc]; rfl
  · have heq' : bu / 2 ^ (k - 3) ≠ bv / 2 ^ (k - 3) := heq
    simp only [heq', ↓reduceIte]
    have hzero : ∀ u0, u0 < H →
        sumInt H (fun v0 => (if bu / H = bv / H then 2 * Sdiag k d sig (bu / H) u0 v0 else 0) *
          chi m (bu % H) u0 * chi m (bv % H) v0) = 0 := by
      intro u0 _
      have h0 : ∀ v0, v0 < H →
          (if bu / H = bv / H then 2 * Sdiag k d sig (bu / H) u0 v0 else 0) *
            chi m (bu % H) u0 * chi m (bv % H) v0 = 0 := by
        intro v0 _; simp only [heq, ↓reduceIte, Int.zero_mul]
      rw [sumInt_congr h0, sumInt_const]; exact Int.mul_zero _
    rw [sumInt_congr hzero, sumInt_const]; exact Int.mul_zero _

private theorem dC_4term_helper (dbH d0 m2 c0 c1 : Nat)
    (hdbH : dbH < 2) (hd0 : d0 < 2) (hm2 : m2 < 2) (hc0 : c0 < 2) (hc1 : c1 < 2)
    (hrel : (c0 + c1) % 2 = (m2 + d0) % 2) (cu cv : Int) :
    signBit c0 * cu * cv + signBit c1 * (cu * signBit dbH) * cv +
      (signBit c1 * cu * (cv * signBit dbH) + signBit c0 * (cu * signBit dbH) * (cv * signBit dbH)) =
    4 * ((if m2 = (if dbH = 0 then d0 else 1 - d0) then signBit c0 else 0) * cu * cv) := by
  rcases lt2_cases_d hdbH with rfl | rfl <;> rcases lt2_cases_d hd0 with rfl | rfl <;>
  rcases lt2_cases_d hm2 with rfl | rfl <;> rcases lt2_cases_d hc0 with rfl | rfl <;>
  rcases lt2_cases_d hc1 with rfl | rfl <;> (try omega) <;>
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
      show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
      Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.zero_mul, Int.mul_zero] <;> omega

/-- Exact `G_16` support-difference WHT formula on diagonal shifts `d < H`:
    `wht2D r (fun u v => signBit (dC u v)) (dbu0 + H * dbH) (dbv0 + H * dbH) = 4 * Wmode (k - 1) d d 0 t_eff dbu0 dbv0`! -/
theorem wht2D_signBit_dC_diag (k d dbH dbu0 dbv0 : Nat) (hk : k ≥ 6)
    (hd : d < 2 ^ (k - 3)) (hdbH : dbH < 2) (hdbu : dbu0 < 2 ^ (k - 3)) (hdbv : dbv0 < 2 ^ (k - 3)) :
    let r := k - 2; let H := 2 ^ (k - 3); let d0 := d % 2
    let t_eff := if dbH = 0 then d0 else 1 - d0
    wht2D r (fun u v => signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)))
      (dbu0 + H * dbH) (dbv0 + H * dbH) =
    4 * Wmode (k - 1) d d 0 t_eff dbu0 dbv0 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let d0 := d % 2
  have hr : r = m + 1 := by omega
  have hR2H : R = H * 2 := by show 2 ^ r = 2 ^ m * 2; rw [hr, Nat.pow_succ]
  have hkm : k - 1 - 2 = m := by omega
  have hk2 : k - 1 - 1 = k - 2 := by omega
  have hdC_local : ∀ u0 v0, u0 < H → v0 < H →
      let dC00 := (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2
      let dC10 := (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2
      let dC01 := (multBit (k - 1) u0 (v0 + H) + multBit (k - 1) (u0 ^^^ d) ((v0 + H) ^^^ d)) % 2
      let dC11 := (multBit (k - 1) (u0 + H) (v0 + H) + multBit (k - 1) ((u0 + H) ^^^ d) ((v0 + H) ^^^ d)) % 2
      let dM2 := (multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2
      dC11 = dC00 ∧ dC01 = dC10 ∧ (dC00 + dC10) % 2 = (dM2 + d0) % 2 := by
    intro u0 v0 hu0 hv0; dsimp only
    have hd4 : d0 + 2 * (d / 2 % 2) = d % 4 := by dsimp only [d0]; omega
    have hxor_u : ∀ x2, x2 < 2 → (u0 + H * x2) ^^^ d = (u0 ^^^ d) + H * x2 := by
      intro x2 _
      have := xor_add_mul_pow (r := m) (a1 := u0) (b1 := x2) (a2 := d) (b2 := 0) hu0 hd
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
    have hxor_v : ∀ y2, y2 < 2 → (v0 + H * y2) ^^^ d = (v0 ^^^ d) + H * y2 := by
      intro y2 _
      have := xor_add_mul_pow (r := m) (a1 := v0) (b1 := y2) (a2 := d) (b2 := 0) hv0 hd
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
    have hPsh : ∀ x2 y2, x2 < 2 → y2 < 2 →
        multBit (k - 1) (u0 + H * x2) (v0 + H * y2) =
          (P_val k u0 v0 % 8 + x2 * (1 + 2 * (v0 % 4)) + y2 * (1 + 2 * (u0 % 4))) % 8 / 2 % 2 ∧
        multBit (k - 1) ((u0 + H * x2) ^^^ d) ((v0 + H * y2) ^^^ d) =
          (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + x2 * (1 + 2 * xor2 (v0 % 4) (d % 4)) +
            y2 * (1 + 2 * xor2 (u0 % 4) (d % 4))) % 8 / 2 % 2 := by
      intro x2 y2 hx2 hy2
      rw [hxor_u x2 hx2, hxor_v y2 hy2]
      have h1 := P_val_shift_H k u0 v0 x2 y2 (by omega)
      have h2 := P_val_shift_H k (u0 ^^^ d) (v0 ^^^ d) x2 y2 (by omega)
      dsimp only at h1 h2; rw [xor_mod4_eq_xor2, xor_mod4_eq_xor2] at h2
      have hb1 := P_val_div2_mod2 k (u0 + H * x2) (v0 + H * y2) (by omega)
      have hb2 := P_val_div2_mod2 k ((u0 ^^^ d) + H * x2) ((v0 ^^^ d) + H * y2) (by omega)
      exact ⟨by rw [← hb1]; have : P_val k (u0 + H * x2) (v0 + H * y2) / 2 % 2 =
                  P_val k (u0 + H * x2) (v0 + H * y2) % 8 / 2 % 2 := by omega
                rw [this, h1],
             by rw [← hb2]; have : P_val k ((u0 ^^^ d) + H * x2) ((v0 ^^^ d) + H * y2) / 2 % 2 =
                  P_val k ((u0 ^^^ d) + H * x2) ((v0 ^^^ d) + H * y2) % 8 / 2 % 2 := by omega
                rw [this, h2]⟩
    have h00 := hPsh 0 0 (by decide) (by decide); have h10 := hPsh 1 0 (by decide) (by decide)
    have h01 := hPsh 0 1 (by decide) (by decide); have h11 := hPsh 1 1 (by decide) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mod_mod] at h00 h10 h01 h11
    have hM0 := P_val_mod2 k u0 v0; have hM1 := P_val_mod2 k (u0 ^^^ d) (v0 ^^^ d)
    have hE00 := thm_E1_local d0 (d / 2 % 2) (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8) 0 0 0
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by decide) (by decide)
    have hE10 := thm_E1_local d0 (d / 2 % 2) (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8) 1 0 0
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by decide) (by decide)
    dsimp only at hE00 hE10
    rw [hd4] at hE00 hE10
    have hC11_eq : (multBit (k - 1) (u0 + H) (v0 + H) + multBit (k - 1) ((u0 + H) ^^^ d) ((v0 + H) ^^^ d)) % 2 =
        (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 := by
      have ha1 := congrArg Int.natAbs hE00.2.1
      rw [modeVal8_natAbs_d, modeVal8_natAbs_d] at ha1; rw [h11.1, h11.2, h00.1, h00.2]
      simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_mod, ↓reduceIte] at ha1
      exact mod2_eq_of_ite10 (Nat.mod_lt d (by decide)) ha1
    have hC01_eq : (multBit (k - 1) u0 (v0 + H) + multBit (k - 1) (u0 ^^^ d) ((v0 + H) ^^^ d)) % 2 =
        (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2 := by
      have ha1 := congrArg Int.natAbs hE10.2.1
      rw [modeVal8_natAbs_d, modeVal8_natAbs_d] at ha1; rw [h01.1, h01.2, h10.1, h10.2]
      simp only [Nat.sub_self, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, ↓reduceIte] at ha1
      exact mod2_eq_of_ite10 (Nat.mod_lt d (by decide)) ha1
    have hxor_dC : ((multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 +
        (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2) % 2 =
        ((multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2 + d0) % 2 := by
      have h1 := hE00.1; rw [h00.1, h00.2, h10.1, h10.2, ← hM0, ← hM1]
      simp only [Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_mod] at h1
      exact mod2_add_mod8 h1
    exact ⟨hC11_eq, hC01_eq, hxor_dC⟩
  unfold Wmode; rw [hkm]; unfold wht2D; rw [← sumInt_mul_left]
  change sumInt R (fun u => sumInt R (fun v =>
    signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) *
    chi r (dbu0 + H * dbH) u * chi r (dbv0 + H * dbH) v)) = _
  rw [hR2H, sumInt2D_mul_split]
  apply sumInt_congr; intro u0 hu0
  rw [← sumInt_mul_left]
  apply sumInt_congr; intro v0 hv0
  simp only [sumInt, Int.zero_add]
  have hchi_u : ∀ x2, x2 < 2 → chi r (dbu0 + H * dbH) (u0 + H * x2) = chi m dbu0 u0 * signBit (dbH * x2) := by
    intro x2 hx2
    have := chi_add_split m 1 dbu0 dbH u0 x2 hdbu hu0
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 dbH x2 (by decide) hdbH, Nat.mod_eq_of_lt hx2]
  have hchi_v : ∀ y2, y2 < 2 → chi r (dbv0 + H * dbH) (v0 + H * y2) = chi m dbv0 v0 * signBit (dbH * y2) := by
    intro y2 hy2
    have := chi_add_split m 1 dbv0 dbH v0 y2 hdbv hv0
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 dbH y2 (by decide) hdbH, Nat.mod_eq_of_lt hy2]
  rw [hchi_u 0 (by decide), hchi_u 1 (by decide), hchi_v 0 (by decide), hchi_v 1 (by decide)]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show signBit 0 = 1 by decide, Int.mul_one]
  have hloc := hdC_local u0 v0 hu0 hv0; dsimp only at hloc
  rw [← signBit_mod2 (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)),
      ← signBit_mod2 (multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)),
      ← signBit_mod2 (multBit (k - 1) u0 (v0 + H) + multBit (k - 1) (u0 ^^^ d) ((v0 + H) ^^^ d)),
      ← signBit_mod2 (multBit (k - 1) (u0 + H) (v0 + H) + multBit (k - 1) ((u0 + H) ^^^ d) ((v0 + H) ^^^ d)),
      hloc.1, hloc.2.1]
  unfold Fmode; rw [hk2]; dsimp only
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [← signBit_mod2 (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d))]
  have h4 := dC_4term_helper dbH d0
    ((multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2)
    ((multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2)
    ((multBit (k - 1) (u0 + H) v0 + multBit (k - 1) ((u0 + H) ^^^ d) (v0 ^^^ d)) % 2)
    hdbH (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hloc.2.2
    (chi m dbu0 u0) (chi m dbv0 v0)
  rw [← h4]; exact add4_rearr _ _ _ _

/-- **UNIVERSAL `V_5` PARITY DIFFERENCE FORMULA (`ALL k ≥ 7`, `1 ≤ d ≤ H - 2`, `sig < 2`)**:
    Same `bH` => identical `(Wmode / 32) % 2`; opposite `bH` => opposite `(Wmode / 32) % 2`! -/
theorem diag_sec_v5_parity_diff (k d sig bu1 bv1 bu2 bv2 : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2)
    (hbu1 : bu1 < 2 ^ (k - 2)) (hbv1 : bv1 < 2 ^ (k - 2))
    (hbu2 : bu2 < 2 ^ (k - 2)) (hbv2 : bv2 < 2 ^ (k - 2))
    (hS1 : isSurvG8 k d d sig (if sig = 0 then d % 2 else 1 - d % 2) bu1 bv1)
    (hS2 : isSurvG8 k d d sig (if sig = 0 then d % 2 else 1 - d % 2) bu2 bv2)
    (hbH1 : bu1 / 2 ^ (k - 3) = bv1 / 2 ^ (k - 3))
    (hbH2 : bu2 / 2 ^ (k - 3) = bv2 / 2 ^ (k - 3)) :
    let tv := if sig = 0 then d % 2 else 1 - d % 2
    ((Wmode k d d sig tv bu1 bv1 / 32) + (Wmode k d d sig tv bu2 bv2 / 32)) % 2 =
    if bu1 / 2 ^ (k - 3) = bu2 / 2 ^ (k - 3) then 0 else 1 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 := d % 2; let tv := if sig = 0 then d0 else 1 - d0
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hH_eq] at hd2 hbH1 hbH2
  rw [hR_eq] at hbu1 hbv1 hbu2 hbv2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hdH : d < H := by omega
  have htv_lt : tv < 2 := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;>
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hK_eq : (R : Int) * (R : Int) = 4 * K := by
    dsimp only [R, r, K]; push_cast; rw [← Int.pow_add]
    have h4 : (4 : Int) = 2 ^ 2 := rfl; rw [h4, ← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  let f : Nat → Int := pack2D r (Fmode k d d sig tv)
  let s1 := R - 1; let s2 := R * (R - 1); let s3 := d + R * d; let s4 := H + R * H
  have h2r_eq : 2 ^ (2 * r) = R * R := by rw [Nat.two_mul, Nat.pow_add]
  have hs1 : s1 < 2 ^ (2 * r) := by rw [h2r_eq]; exact Nat.lt_of_lt_of_le (by omega : R - 1 < R) (Nat.le_mul_of_pos_right R (by omega))
  have hs2 : s2 < 2 ^ (2 * r) := by rw [h2r_eq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hs3 : s3 < 2 ^ (2 * r) := by rw [h2r_eq]; exact add_mul_lt_sq (by omega) (by omega)
  have hs4 : s4 < 2 ^ (2 * r) := by rw [h2r_eq]; exact add_mul_lt_sq (by omega) (by omega)
  have hind : ∀ c1 c2 c3 c4 : Nat, c1 < 2 → c2 < 2 → c3 < 2 → c4 < 2 →
      (c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4) = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c1 c2 c3 c4 hc1 hc2 hc3 hc4 h0
    have hlo : (c1 * (R - 1) ^^^ c3 * d ^^^ c4 * H) = 0 := by
      have hm := congrArg (· % R) h0
      have hx : ∀ x y : Nat, (x ^^^ y) % R = (x % R) ^^^ (y % R) := xor_mod_two_pow_d r
      rw [hx, hx, hx] at hm
      have h1m : (c1 * s1) % R = c1 * (R - 1) := Nat.mod_eq_of_lt (by rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;> omega)
      have h2m : (c2 * s2) % R = 0 := by
        rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s2, Nat.mul_mod_right]
      have h3m : (c3 * s3) % R = c3 * d := by
        rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s3]; exact add_mul_pow_mod (by omega)
      have h4m : (c4 * s4) % R = c4 * H := by
        rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s4]; exact add_mul_pow_mod (by omega)
      rw [h1m, h2m, h3m, h4m, Nat.xor_zero, Nat.zero_mod] at hm; exact hm
    have hhi : (c2 * (R - 1) ^^^ c3 * d ^^^ c4 * H) = 0 := by
      have hd_ := congrArg (· / R) h0
      have hx : ∀ x y : Nat, (x ^^^ y) / R = (x / R) ^^^ (y / R) := xor_div_two_pow_d r
      rw [hx, hx, hx] at hd_
      have h1d : (c1 * s1) / R = 0 := Nat.div_eq_of_lt (by rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;> omega)
      have h2d : (c2 * s2) / R = c2 * (R - 1) := by
        rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s2]; exact Nat.mul_div_right _ (Nat.two_pow_pos _)
      have h3d : (c3 * s3) / R = c3 * d := by
        rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s3]; exact add_mul_pow_div (by omega)
      have h4d : (c4 * s4) / R = c4 * H := by
        rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl
        · simp
        · simp only [Nat.one_mul, s4]; exact add_mul_pow_div (by omega)
      rw [h1d, h2d, h3d, h4d, Nat.zero_xor, Nat.zero_div] at hd_; exact hd_
    have hRH : (R - 1) ^^^ H = H - 1 := by
      have hR1 : R - 1 = (H - 1) + H * 1 := by omega
      rw [hR1]; have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 1) (a2 := 0) (b2 := 1) (by omega) (Nat.two_pow_pos m)
      simp only [Nat.zero_add, Nat.mul_one, Nat.xor_zero, Nat.xor_self, Nat.mul_zero, Nat.add_zero] at this ⊢; exact this
    have hdH_ne : d ^^^ H ≠ 0 := by
      intro h; have := (xor_eq_zero_iff d H).mp h; omega
    have hR1d_ne : (R - 1) ^^^ d ≠ 0 := by
      intro h; have := (xor_eq_zero_iff (R - 1) d).mp h; omega
    have hH1d_ne : (H - 1) ^^^ d ≠ 0 := by
      intro h; have := (xor_eq_zero_iff (H - 1) d).mp h; omega
    rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;>
    rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl <;>
    rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;>
    rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_xor, Nat.xor_zero] at hlo hhi
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · omega
    · omega
    · exact absurd hlo hdH_ne
    · omega
    · rw [hRH] at hhi; omega
    · exact absurd hhi hR1d_ne
    · rw [xor_right_comm_d, hRH] at hhi; exact absurd hhi hH1d_ne
    · omega
    · rw [hRH] at hlo; omega
    · exact absurd hlo hR1d_ne
    · rw [xor_right_comm_d, hRH] at hlo; exact absurd hlo hH1d_ne
    · omega
    · rw [hRH] at hlo; omega
    · exact absurd hlo hR1d_ne
    · rw [xor_right_comm_d, hRH] at hlo; exact absurd hlo hH1d_ne
  rcases wht_four_symm_transversal (2 * r) s1 s2 s3 s4 (by omega) hs1 hs2 hs3 hs4 hind with ⟨emb, hemb, hspec⟩
  let e1 := signBit (tv + d0); let e2 := signBit (tv + d0); let e3 := signBit (sig * tv)
  have hf_sym : (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s1) = e1 * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s2) = e2 * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s3) = e3 * f x) ∧
      (∀ x, x < 2 ^ (2 * r) → f (x ^^^ s4) = 1 * f x) := by
    have hmod_xor : ∀ x a b, x < 2 ^ (2 * r) → a < R → b < R →
        (x ^^^ (a + R * b)) % R = (x % R) ^^^ a ∧ (x ^^^ (a + R * b)) / R = (x / R) ^^^ b := by
      intro x a b hx ha hb
      have hx_eq : x = x % R + R * (x / R) := by have := Nat.div_add_mod x R; omega
      have hxm : x % R < R := Nat.mod_lt x (Nat.two_pow_pos _)
      have hxr := xor_add_mul_pow (r := r) (b1 := x / R) (b2 := b) hxm ha
      rw [← hx_eq] at hxr; rw [hxr]
      exact ⟨add_mul_pow_mod (xor_lt_two_pow hxm ha), add_mul_pow_div (xor_lt_two_pow hxm ha)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; unfold f pack2D
      have h := hmod_xor x (R - 1) 0 hx (by omega) (Nat.two_pow_pos _)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] at h
      rw [h.1, h.2]; exact Fmode_symm_ubar k d d sig tv _ _ (by omega) (by omega) (Nat.mod_lt x (Nat.two_pow_pos _)) htv_lt
    · intro x hx; unfold f pack2D
      have h := hmod_xor x 0 (R - 1) hx (Nat.two_pow_pos _) (by omega)
      simp only [Nat.zero_add, Nat.xor_zero] at h
      rw [h.1, h.2]; exact Fmode_symm_vbar k d d sig tv _ _ (by omega) (by omega)
        (by rw [h2r_eq] at hx; exact Nat.div_lt_of_lt_mul (by omega)) htv_lt
    · intro x hx; unfold f pack2D
      have h := hmod_xor x d d hx (by omega) (by omega)
      rw [h.1, h.2]; exact Fmode_symm_shift k d d sig tv _ _ htv_lt
    · intro x hx; unfold f pack2D
      have h := hmod_xor x H H hx (by omega) (by omega)
      rw [h.1, h.2, Int.one_mul]
      exact Fmode_diag_sec_HH k d sig (x % R) (x / R) (by omega) hdH hsig
        (Nat.mod_lt x (Nat.two_pow_pos _)) (by rw [h2r_eq] at hx; exact Nat.div_lt_of_lt_mul (by omega))
  let b1 := bu1 + R * bv1; let b2 := bu2 + R * bv2
  let g : Nat → Int := fun x => f x * chi (2 * r) b1 x
  let h : Nat → Int := fun x => f x * chi (2 * r) b2 x
  have hchi_b_s : ∀ bu bv, bu < R → bv < R →
      isSurvG8 k d d sig tv bu bv → bu / H = bv / H →
      chi (2 * r) (bu + R * bv) s1 = e1 ∧ chi (2 * r) (bu + R * bv) s2 = e2 ∧
      chi (2 * r) (bu + R * bv) s3 = e3 ∧ chi (2 * r) (bu + R * bv) s4 = 1 := by
    intro bu bv hbu hbv hS hbH
    unfold isSurvG8 at hS; dsimp only at hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := chi_pack2D r (R - 1) 0 bu bv (by omega) hbu
      simp only [Nat.mul_zero, Nat.add_zero, chi_zero_right, Int.mul_one] at this; rw [this]; exact hS.1
    · have := chi_pack2D r 0 (R - 1) bu bv (Nat.two_pow_pos _) hbu
      simp only [Nat.zero_add, chi_zero_right, Int.one_mul] at this; rw [this]; exact hS.2.1
    · rw [chi_pack2D r d d bu bv (by omega) hbu]; exact hS.2.2
    · rw [chi_pack2D r H H bu bv (by omega) hbu]
      have hH_chi : ∀ u, u < R → chi r u H = signBit (u / H) := by
        intro u hu
        have hu_eq : u = u % H + H * (u / H) := by have := Nat.div_add_mod u H; omega
        have hH_split : H = 0 + H * 1 := by omega
        calc chi r u H
            = chi r (u % H + H * (u / H)) (0 + H * 1) := by rw [← hu_eq, ← hH_split]
          _ = chi m (u % H) 0 * chi 1 (u / H) 1 := by
              have := chi_add_split m 1 (u % H) (u / H) 0 1 (Nat.mod_lt u (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
              rw [← hr] at this; exact this
          _ = signBit (u / H) := by
              rw [chi_zero_right, Int.one_mul,
                  chi_bit0 1 (u / H) 1 (by decide) (Nat.div_lt_of_lt_mul (by rw [hR2H] at hu; omega)),
                  Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
      rw [hH_chi bu hbu, hH_chi bv hbv, hbH]; exact signBit_sq _
  have hinv_fn : ∀ (u : Nat → Int) (bu bv : Nat), bu < R → bv < R →
      isSurvG8 k d d sig tv bu bv → bu / H = bv / H →
      (∀ x, u x = f x * chi (2 * r) (bu + R * bv) x) →
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s1) = 1 * u x) ∧
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s2) = 1 * u x) ∧
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s3) = 1 * u x) ∧
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s4) = 1 * u x) := by
    intro u bu bv hbu hbv hS hbH hu_eq
    have hbs := hchi_b_s bu bv hbu hbv hS hbH
    have he1_sq : e1 * e1 = 1 := signBit_sq _
    have he2_sq : e2 * e2 = 1 := signBit_sq _
    have he3_sq : e3 * e3 = 1 := signBit_sq _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hu_eq, hu_eq, hf_sym.1 x hx, chi_xor_right, hbs.1]; exact mul_sign_inv_rev he1_sq
    · intro x hx; rw [hu_eq, hu_eq, hf_sym.2.1 x hx, chi_xor_right, hbs.2.1]; exact mul_sign_inv_rev he2_sq
    · intro x hx; rw [hu_eq, hu_eq, hf_sym.2.2.1 x hx, chi_xor_right, hbs.2.2.1]; exact mul_sign_inv_rev he3_sq
    · intro x hx; rw [hu_eq, hu_eq, hf_sym.2.2.2 x hx, chi_xor_right, hbs.2.2.2]; exact mul_sign_inv_rev (rfl : (1 : Int) * 1 = 1)
  have hg_inv := hinv_fn g bu1 bv1 hbu1 hbv1 hS1 hbH1 (fun _ => rfl)
  have hh_inv := hinv_fn h bu2 bv2 hbu2 hbv2 hS2 hbH2 (fun _ => rfl)
  have hsum_16 : ∀ u : Nat → Int,
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s1) = 1 * u x) →
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s2) = 1 * u x) →
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s3) = 1 * u x) →
      (∀ x, x < 2 ^ (2 * r) → u (x ^^^ s4) = 1 * u x) →
      sumInt (2 ^ (2 * r)) u = 16 * sumInt (2 ^ (2 * r - 4)) (fun y => u (emb y)) := by
    intro u hu1 hu2 hu3 hu4
    have h1 := (hspec 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun x => u x + 1)
      (fun x hx => by rw [hu1 x hx]; omega) (fun x hx => by rw [hu2 x hx]; omega)
      (fun x hx => by rw [hu3 x hx]; omega) (fun x hx => by rw [hu4 x hx]; omega)).1
    have h2 := (hspec 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun x => u x - 1)
      (fun x hx => by rw [hu1 x hx]; omega) (fun x hx => by rw [hu2 x hx]; omega)
      (fun x hx => by rw [hu3 x hx]; omega) (fun x hx => by rw [hu4 x hx]; omega)).1
    have hsub : sumInt (2 ^ (2 * r)) (fun x => (u x + 1) * (u x + 1)) -
        sumInt (2 ^ (2 * r)) (fun x => (u x - 1) * (u x - 1)) =
        16 * sumInt (2 ^ (2 * r - 4)) (fun y => (u (emb y) + 1) * (u (emb y) + 1)) -
        16 * sumInt (2 ^ (2 * r - 4)) (fun y => (u (emb y) - 1) * (u (emb y) - 1)) := by rw [h1, h2]
    rw [← sumInt_sub, ← Int.mul_sub, ← sumInt_sub] at hsub
    have hpt : ∀ z : Int, (z + 1) * (z + 1) - (z - 1) * (z - 1) = 4 * z := sq_diff_4_d
    rw [sumInt_congr (fun x _ => hpt (u x)), sumInt_congr (fun y _ => hpt (u (emb y))),
        sumInt_mul_left, sumInt_mul_left] at hsub; omega
  have hW1_eq : Wmode k d d sig tv bu1 bv1 = 16 * sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y)) := by
    rw [← hsum_16 g hg_inv.1 hg_inv.2.1 hg_inv.2.2.1 hg_inv.2.2.2]
    unfold Wmode; rw [wht2D_eq_wht r _ bu1 bv1 hbu1]; unfold wht; apply sumInt_congr; intro x _; rfl
  have hW2_eq : Wmode k d d sig tv bu2 bv2 = 16 * sumInt (2 ^ (2 * r - 4)) (fun y => h (emb y)) := by
    rw [← hsum_16 h hh_inv.1 hh_inv.2.1 hh_inv.2.2.1 hh_inv.2.2.2]
    unfold Wmode; rw [wht2D_eq_wht r _ bu2 bv2 hbu2]; unfold wht; apply sumInt_congr; intro x _; rfl
  have hsupp_eq : sumInt (2 ^ (2 * r)) (fun x => g x * g x) =
      16 * sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y) * g (emb y)) :=
    hsum_16 (fun x => g x * g x)
      (fun x hx => by rw [hg_inv.1 x hx]; exact mul_one_sq)
      (fun x hx => by rw [hg_inv.2.1 x hx]; exact mul_one_sq)
      (fun x hx => by rw [hg_inv.2.2.1 x hx]; exact mul_one_sq)
      (fun x hx => by rw [hg_inv.2.2.2 x hx]; exact mul_one_sq)
  have hprod_eq : sumInt (2 ^ (2 * r)) (fun x => g x * h x) =
      16 * sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y) * h (emb y)) :=
    hsum_16 (fun x => g x * h x)
      (fun x hx => by rw [hg_inv.1 x hx, hh_inv.1 x hx]; exact mul_one_prod)
      (fun x hx => by rw [hg_inv.2.1 x hx, hh_inv.2.1 x hx]; exact mul_one_prod)
      (fun x hx => by rw [hg_inv.2.2.1 x hx, hh_inv.2.2.1 x hx]; exact mul_one_prod)
      (fun x hx => by rw [hg_inv.2.2.2 x hx, hh_inv.2.2.2 x hx]; exact mul_one_prod)
  have h4_diff : (4 : Int) ∣
      ((sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y)) + sumInt (2 ^ (2 * r - 4)) (fun y => h (emb y))) -
       (sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y) * g (emb y)) + sumInt (2 ^ (2 * r - 4)) (fun y => g (emb y) * h (emb y)))) := by
    rw [← sumInt_add, ← sumInt_add, ← sumInt_sub]
    apply sumInt_dvd; intro y _
    have hf_val : f (emb y) = 0 ∨ f (emb y) = 1 ∨ f (emb y) = -1 := by
      unfold f pack2D Fmode; dsimp only; split
      · rcases signBit_cases _ with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
      · exact Or.inl rfl
    have hc1 : chi (2 * r) b1 (emb y) = 1 ∨ chi (2 * r) b1 (emb y) = -1 := signBit_cases _
    have hc2 : chi (2 * r) b2 (emb y) = 1 ∨ chi (2 * r) b2 (emb y) = -1 := signBit_cases _
    dsimp only [g, h]
    rcases hf_val with hfv | hfv | hfv <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
      rw [hfv, h1, h2] <;> decide
  let dbu := bu1 ^^^ bu2; let dbv := bv1 ^^^ bv2
  have hdbu_lt : dbu < R := xor_lt_two_pow hbu1 hbu2
  have hdbv_lt : dbv < R := xor_lt_two_pow hbv1 hbv2
  have hdbH_eq : dbu / H = dbv / H := by
    have hdiv_xor : ∀ a b : Nat, (a ^^^ b) / H = (a / H) ^^^ (b / H) := xor_div_two_pow_d m
    dsimp only [dbu, dbv]; rw [hdiv_xor, hdiv_xor, hbH1, hbH2]
  let dbH := dbu / H; let dbu0 := dbu % H; let dbv0 := dbv % H
  have hdbH_lt : dbH < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hdbu_lt; omega)
  have hdbu0_lt : dbu0 < H := Nat.mod_lt dbu (Nat.two_pow_pos _)
  have hdbv0_lt : dbv0 < H := Nat.mod_lt dbv (Nat.two_pow_pos _)
  have hdbu_split : dbu = dbu0 + H * dbH := by dsimp only [dbu0, dbH]; have := Nat.div_add_mod dbu H; omega
  have hdbv_split : dbv = dbv0 + H * dbH := by
    have h1 : dbv = dbv0 + H * (dbv / H) := by dsimp only [dbv0]; have := Nat.div_add_mod dbv H; omega
    rw [← hdbH_eq] at h1; exact h1
  have h2_supp : 2 * sumInt (2 ^ (2 * r)) (fun x => g x * g x) = 4 * K + signBit tv * I_val k d d := by
    have hgg : sumInt (2 ^ (2 * r)) (fun x => g x * g x) =
        sumInt R (fun u => sumInt R (fun v => Fmode k d d sig tv u v * Fmode k d d sig tv u v)) := by
      have h1 : ∀ x, g x * g x = pack2D r (fun u v => Fmode k d d sig tv u v * Fmode k d d sig tv u v) x := by
        intro x; dsimp only [g, f, pack2D]
        rw [mul_four_rearr]; have hc : chi (2 * r) b1 x * chi (2 * r) b1 x = 1 := signBit_sq _
        rw [hc, Int.mul_one]
      rw [sumInt_congr (fun x _ => h1 x)]
      have hw := wht2D_eq_wht r (fun u v => Fmode k d d sig tv u v * Fmode k d d sig tv u v) 0 0 (Nat.two_pow_pos _)
      simp only [Nat.mul_zero, Nat.add_zero] at hw
      unfold wht2D wht at hw; simp only [chi_zero_left, Int.mul_one] at hw; exact hw.symm
    rw [hgg, Fmode_supp_eq k d d sig tv htv_lt, hK_eq]
  let t_eff := if dbH = 0 then d0 else 1 - d0
  have h2_gh : 2 * sumInt (2 ^ (2 * r)) (fun x => g x * h x) =
      (if dbu = 0 ∧ dbv = 0 then 4 * K else 0) + signBit tv * (4 * Wmode (k - 1) d d 0 t_eff dbu0 dbv0) := by
    have hgh_wht : sumInt (2 ^ (2 * r)) (fun x => g x * h x) =
        wht2D r (fun u v => Fmode k d d sig tv u v * Fmode k d d sig tv u v) dbu dbv := by
      have hb_xor : b1 ^^^ b2 = dbu + R * dbv := xor_add_mul_pow hbu1 hbu2
      rw [wht2D_eq_wht r _ dbu dbv hdbu_lt, ← hb_xor]
      unfold wht; apply sumInt_congr; intro x _; dsimp only [g, h, f, pack2D]
      rw [mul_four_rearr, ← chi_xor_left]
    rw [hgh_wht]
    have h2F2 : ∀ u v, 2 * (Fmode k d d sig tv u v * Fmode k d d sig tv u v) =
        1 + signBit tv * signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) := by
      intro u v; unfold Fmode; dsimp only
      have hpar := Nat.mod_two_eq_zero_or_one (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d))
      rw [← signBit_mod2 (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d))]
      rcases (by omega : tv = 0 ∨ tv = 1) with htv | htv <;> rcases hpar with hp | hp <;>
        rw [htv, hp] <;> simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
          show signBit 0 = 1 by decide, show signBit 1 = -1 by decide, signBit_sq] <;> decide
    unfold wht2D; rw [← sumInt_mul_left]
    have hrew : sumInt R (fun u => 2 * sumInt R (fun v =>
        Fmode k d d sig tv u v * Fmode k d d sig tv u v * chi r dbu u * chi r dbv v)) =
        sumInt R (fun u => sumInt R (fun v =>
          chi r dbu u * chi r dbv v +
          signBit tv * (signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) * chi r dbu u * chi r dbv v))) := by
      apply sumInt_congr; intro u _; rw [← sumInt_mul_left]; apply sumInt_congr; intro v _
      have hmul : 2 * (Fmode k d d sig tv u v * Fmode k d d sig tv u v * chi r dbu u * chi r dbv v) =
          (2 * (Fmode k d d sig tv u v * Fmode k d d sig tv u v)) * chi r dbu u * chi r dbv v := by
        simp only [Int.mul_assoc]
      rw [hmul, h2F2 u v, Int.add_mul, Int.add_mul, Int.one_mul]; simp only [Int.mul_assoc]
    rw [hrew, sumInt_congr (fun u _ => sumInt_add R _ _), sumInt_add]
    have hconst : sumInt R (fun u => sumInt R (fun v => chi r dbu u * chi r dbv v)) =
        if dbu = 0 ∧ dbv = 0 then 4 * K else 0 := by
      have hfact : sumInt R (fun u => sumInt R (fun v => chi r dbu u * chi r dbv v)) =
          sumInt R (fun u => chi r u dbu) * sumInt R (fun v => chi r v dbv) := by
        rw [← sumInt_mul_right]; apply sumInt_congr; intro u _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro v _; rw [chi_comm r dbu u, chi_comm r dbv v]
      rw [hfact, sumInt_chi_orthog r dbu hdbu_lt, sumInt_chi_orthog r dbv hdbv_lt]
      by_cases hu0 : dbu = 0 <;> by_cases hv0 : dbv = 0 <;> simp only [hu0, hv0, and_self, and_false, false_and, ↓reduceIte]
      · simpa [R, r] using hK_eq
      · simp
      · simp
      · simp
    have hsign : sumInt R (fun u => sumInt R (fun v =>
        signBit tv * (signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)) * chi r dbu u * chi r dbv v))) =
        signBit tv * (4 * Wmode (k - 1) d d 0 t_eff dbu0 dbv0) := by
      rw [sumInt_congr (fun u _ => sumInt_mul_left R _ _), sumInt_mul_left]
      congr 1
      change wht2D r (fun u v => signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d))) dbu dbv = _
      rw [hdbu_split, hdbv_split]
      exact wht2D_signBit_dC_diag k d dbH dbu0 dbv0 (by omega) hdH hdbH_lt hdbu0_lt hdbv0_lt
    rw [hconst, hsign]
  have hI_eq : I_val k d d = 4 * Wmode (k - 1) d d 0 d0 0 0 := by
    have h := I_val_eq_Wmode_prev k d d (by omega) hdH hdH; simp only [↓reduceIte] at h; exact h
  have hS_prev_0 : isSurvG8 (k - 1) d d 0 d0 0 0 := by
    unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
    rw [← signBit_mod2 (d0 + d % 2), show (d0 + d % 2) % 2 = 0 by omega]; decide
  have hS_prev_db : isSurvG8 (k - 1) d d 0 t_eff dbu0 dbv0 := by
    have hkm : k - 1 - 2 = m := by omega
    have hR1_split : R - 1 = (H - 1) + H * 1 := by omega
    have hchi_R1 : ∀ u, u < R → chi r u (R - 1) = chi m (u % H) (H - 1) * signBit (u / H) := by
      intro u hu
      have hu_eq : u = u % H + H * (u / H) := by have := Nat.div_add_mod u H; omega
      conv => lhs; rw [hu_eq, hR1_split]
      have := chi_add_split m 1 (u % H) (u / H) (H - 1) 1 (Nat.mod_lt u (Nat.two_pow_pos _)) (by omega)
      rw [← hr] at this; rw [this]; congr 1
      rw [chi_bit0 1 (u / H) 1 (by decide) (Nat.div_lt_of_lt_mul (by rw [hR2H] at hu; omega)),
          Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
    have hchi_d_m : ∀ u, u < R → chi r u d = chi m (u % H) d := by
      intro u hu
      have hu_eq : u = u % H + H * (u / H) := by have := Nat.div_add_mod u H; omega
      have hd_eq : d = d + H * 0 := by omega
      conv => lhs; rw [hu_eq, hd_eq]
      have := chi_add_split m 1 (u % H) (u / H) d 0 (Nat.mod_lt u (Nat.two_pow_pos _)) hdH
      rw [← hr] at this; rw [this, chi_zero_right, Int.mul_one]
    unfold isSurvG8 at hS1 hS2 ⊢; dsimp only at hS1 hS2 ⊢; rw [hkm]
    have hc_bu : chi r dbu (R - 1) = 1 := by
      dsimp only [dbu]; rw [chi_xor_left, hS1.1, hS2.1]; exact signBit_sq _
    have hc_bv : chi r dbv (R - 1) = 1 := by
      dsimp only [dbv]; rw [chi_xor_left, hS1.2.1, hS2.2.1]; exact signBit_sq _
    have hc_dd : chi r dbu d * chi r dbv d = 1 := by
      dsimp only [dbu, dbv]; rw [chi_xor_left, chi_xor_left]
      have : (chi r bu1 d * chi r bu2 d) * (chi r bv1 d * chi r bv2 d) =
          (chi r bu1 d * chi r bv1 d) * (chi r bu2 d * chi r bv2 d) := mul_four_rearr _ _ _ _
      rw [this, hS1.2.2, hS2.2.2]; exact signBit_sq _
    rw [hchi_R1 dbu hdbu_lt] at hc_bu; rw [hchi_R1 dbv hdbv_lt] at hc_bv
    rw [hchi_d_m dbu hdbu_lt, hchi_d_m dbv hdbv_lt] at hc_dd
    rw [show dbv / H = dbH from hdbH_eq.symm] at hc_bv
    have hsgn_teff : signBit (t_eff + d0) = signBit dbH := by
      dsimp only [t_eff]
      rcases lt2_cases_d hdbH_lt with h0 | h1
      · rw [h0]; simp only [↓reduceIte]; rw [← signBit_mod2 (d0 + d0), show (d0 + d0) % 2 = 0 by omega]
      · rw [h1]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [← signBit_mod2 (1 - d0 + d0), show (1 - d0 + d0) % 2 = 1 by omega]
    rw [hsgn_teff]
    have hcu : chi m dbu0 (H - 1) = signBit dbH := mul_sign_eq_one_d hc_bu (signBit_cases dbH)
    have hcv : chi m dbv0 (H - 1) = signBit dbH := mul_sign_eq_one_d hc_bv (signBit_cases dbH)
    exact ⟨hcu, hcv, by simp only [Nat.zero_mul, show signBit 0 = 1 by decide]; exact hc_dd⟩
  have ih1 := indHyp_all (k - 1) (by omega)
  have hkm : k - 1 - 2 = m := by omega
  have hnc1 : ¬ ((d = 0 ∨ d = 2 ^ (k - 1 - 2) - 1) ∧ (d = 0 ∨ d = 2 ^ (k - 1 - 2) - 1)) := by
    rw [hkm]; rintro ⟨h1 | h1, _⟩ <;> omega
  rcases ih1.2.1 d d (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH) hnc1 with ⟨dom1, hdom1_lt, hdom1⟩
  rcases ih1.1 d d 0 d0 0 0 (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH)
    (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨q0, hq0⟩
  rcases ih1.1 d d 0 t_eff dbu0 dbv0 (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH)
    (by decide) (by dsimp only [t_eff]; split <;> omega) (by rw [hkm]; exact hdbu0_lt) (by rw [hkm]; exact hdbv0_lt) with ⟨qdb, hqdb⟩
  have hq_par : (q0 + qdb) % 2 = dbH := by
    have hd_w0 := hdom1 0 d0 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hd_wdb := hdom1 0 t_eff dbu0 dbv0 (by decide) (by dsimp only [t_eff]; split <;> omega)
      (by rw [hkm]; exact hdbu0_lt) (by rw [hkm]; exact hdbv0_lt)
    simp only [hS_prev_0, and_true] at hd_w0; simp only [hS_prev_db, and_true] at hd_wdb
    have h0_eq : (0 + d0) % 2 = d0 := by omega
    have hdb_eq : (0 + t_eff) % 2 = if dbH = 0 then d0 else 1 - d0 := by dsimp only [t_eff]; split <;> omega
    rw [h0_eq, hq0] at hd_w0; rw [hdb_eq, hqdb] at hd_wdb
    rcases lt2_cases_d hdbH_lt with hdb0 | hdb1
    · rw [hdb0] at hd_wdb ⊢; simp only [↓reduceIte] at hd_wdb
      by_cases hdm : d0 = dom1
      · simp only [hdm, ↓reduceIte] at hd_w0 hd_wdb; omega
      · simp only [hdm, ↓reduceIte] at hd_w0 hd_wdb
        rcases hd_w0 with ⟨u1, hu1⟩; rcases hd_wdb with ⟨u2, hu2⟩; omega
    · rw [hdb1] at hd_wdb ⊢; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hd_wdb
      by_cases hdm : d0 = dom1
      · have hne : ¬ (1 - d0 = dom1) := by omega
        simp only [hdm, ↓reduceIte] at hd_w0; simp only [hne, ↓reduceIte] at hd_wdb
        rcases hd_wdb with ⟨u2, hu2⟩; omega
      · have heq' : 1 - d0 = dom1 := by omega
        simp only [hdm, ↓reduceIte] at hd_w0; simp only [heq', ↓reduceIte] at hd_wdb
        rcases hd_w0 with ⟨u1, hu1⟩; omega
  have hdbH_iff : dbH = if bu1 / H = bu2 / H then 0 else 1 := by
    have hdiv_xor : (bu1 ^^^ bu2) / H = (bu1 / H) ^^^ (bu2 / H) := xor_div_two_pow_d m bu1 bu2
    dsimp only [dbH, dbu]; rw [hdiv_xor]
    have h1 : bu1 / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbu1; omega)
    have h2 : bu2 / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbu2; omega)
    rcases lt2_cases_d h1 with ha | ha <;> rcases lt2_cases_d h2 with hb | hb <;> rw [ha, hb] <;> decide
  rcases diag_sec_dvd32 k d sig bu1 bv1 (by omega) hd1 hd2 hsig hbu1 hbv1 with ⟨v1, hv1⟩
  rcases diag_sec_dvd32 k d sig bu2 bv2 (by omega) hd1 hd2 hsig hbu2 hbv2 with ⟨v2, hv2⟩
  rcases h4_diff with ⟨u4, hu4⟩
  rcases hK64 with ⟨qK, hqK⟩
  rw [hI_eq, hq0, hqK] at h2_supp
  rw [hqdb, hqK] at h2_gh
  rw [hv1] at hW1_eq ⊢; rw [hv2] at hW2_eq ⊢; rw [hdbH_iff] at hq_par
  rw [hH_eq]
  by_cases hbh : bu1 / H = bu2 / H
  · simp only [hbh, ↓reduceIte] at hq_par ⊢
    rcases signBit_cases tv with hstv | hstv <;> rw [hstv] at h2_supp h2_gh <;>
      by_cases hdz : dbu = 0 ∧ dbv = 0 <;> simp only [hdz, ↓reduceIte] at h2_gh <;> omega
  · simp only [hbh, ↓reduceIte] at hq_par ⊢
    rcases signBit_cases tv with hstv | hstv <;> rw [hstv] at h2_supp h2_gh <;>
      by_cases hdz : dbu = 0 ∧ dbv = 0 <;> simp only [hdz, ↓reduceIte] at h2_gh <;> omega

/-- Existence of a surviving frequency in `isSurvG8 k d d sig tv` with ANY chosen `bH ∈ {0, 1}`. -/
theorem exists_surv_diag_sec_bH (k d sig bH : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) (hsig : sig < 2) (hbH : bH < 2) :
    let H := 2 ^ (k - 3); let tv := if sig = 0 then d % 2 else 1 - d % 2
    ∃ bu0 bv0, bu0 < H ∧ bv0 < H ∧
      isSurvG8 k d d sig tv (bu0 + H * bH) (bv0 + H * bH) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let d0 := d % 2; let tv := if sig = 0 then d0 else 1 - d0
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  rw [hH_eq] at hd2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR1 : R - 1 = (H - 1) + H * 1 := by
    have : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
    omega
  have hchi_R1 : ∀ u0, u0 < H → chi r (u0 + H * bH) (R - 1) = chi m u0 (H - 1) * signBit bH := by
    intro u0 hu0; rw [hR1]
    have := chi_add_split m 1 u0 bH (H - 1) 1 hu0 (by omega)
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 bH 1 (by decide) hbH, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
  have hchi_d : ∀ u0, u0 < H → chi r (u0 + H * bH) d = chi m u0 d := by
    intro u0 hu0
    have hd_eq : d = d + H * 0 := by omega
    conv => lhs; rw [hd_eq]
    have := chi_add_split m 1 u0 bH d 0 hu0 (by omega)
    rw [← hr] at this; rw [this, chi_zero_right, Int.mul_one]
  have hj1 : ∃ j1, j1 < m ∧ bit j1 d = 1 := exists_set_bit (by omega) (by omega)
  have hj0 : ∃ j0, j0 < m ∧ bit j0 d = 0 := by
    have hne : d ^^^ (H - 1) ≠ 0 := by intro h; have := (xor_eq_zero_iff d (H - 1)).mp h; omega
    rcases exists_set_bit (xor_lt_two_pow (by omega : d < H) (by omega : H - 1 < H)) hne with ⟨j0, hj0_lt, hb⟩
    refine ⟨j0, hj0_lt, ?_⟩
    have hbit_H1 : bit j0 (H - 1) = 1 := bit_two_pow_sub_one_d hj0_lt
    have hx := bit_xor_d j0 d (H - 1); rw [hb, hbit_H1] at hx
    have hlt2 : bit j0 d < 2 := by unfold bit; omega
    omega
  rcases hj1 with ⟨j1, hj1_lt, hbj1⟩; rcases hj0 with ⟨j0, hj0_lt, hbj0⟩
  have hp1_lt : 2 ^ j1 < H := Nat.pow_lt_pow_right (by decide) hj1_lt
  have hp0_lt : 2 ^ j0 < H := Nat.pow_lt_pow_right (by decide) hj0_lt
  have hchi_p1_H : chi m (2 ^ j1) (H - 1) = -1 := by
    rw [chi_pow2 m j1 (H - 1) hj1_lt, bit_two_pow_sub_one_d hj1_lt]; decide
  have hchi_p0_H : chi m (2 ^ j0) (H - 1) = -1 := by
    rw [chi_pow2 m j0 (H - 1) hj0_lt, bit_two_pow_sub_one_d hj0_lt]; decide
  have hchi_p1_d : chi m (2 ^ j1) d = -1 := by rw [chi_pow2 m j1 d hj1_lt, hbj1]; decide
  have hchi_p0_d : chi m (2 ^ j0) d = 1 := by rw [chi_pow2 m j0 d hj0_lt, hbj0]; decide
  have hst_R : signBit (tv + d0) = signBit sig := by
    dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · simp only [↓reduceIte]; rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]
  by_cases hR : (sig + bH) % 2 = 0
  · by_cases hdd : (sig * tv) % 2 = 0
    · refine ⟨0, 0, Nat.two_pow_pos _, Nat.two_pow_pos _, ?_⟩
      unfold isSurvG8; dsimp only; rw [hchi_R1 0 (Nat.two_pow_pos _), hchi_d 0 (Nat.two_pow_pos _),
        chi_zero_left, chi_zero_left, hst_R, ← signBit_mod2 (sig * tv), hdd]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;> rcases (by omega : bH = 0 ∨ bH = 1) with rfl | rfl <;>
        (try omega) <;> decide
    · refine ⟨2 ^ j1 ^^^ 2 ^ j0, 0, xor_lt_two_pow hp1_lt hp0_lt, Nat.two_pow_pos _, ?_⟩
      unfold isSurvG8; dsimp only
      rw [hchi_R1 _ (xor_lt_two_pow hp1_lt hp0_lt), hchi_R1 0 (Nat.two_pow_pos _),
          hchi_d _ (xor_lt_two_pow hp1_lt hp0_lt), hchi_d 0 (Nat.two_pow_pos _),
          chi_xor_left, chi_xor_left, chi_zero_left, chi_zero_left,
          hchi_p1_H, hchi_p0_H, hchi_p1_d, hchi_p0_d, hst_R, ← signBit_mod2 (sig * tv),
          show (sig * tv) % 2 = 1 by omega]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;> rcases (by omega : bH = 0 ∨ bH = 1) with rfl | rfl <;>
        (try omega) <;> decide
  · by_cases hdd : (sig * tv) % 2 = 0
    · refine ⟨2 ^ j0, 2 ^ j0, hp0_lt, hp0_lt, ?_⟩
      unfold isSurvG8; dsimp only
      rw [hchi_R1 _ hp0_lt, hchi_d _ hp0_lt, hchi_p0_H, hchi_p0_d, hst_R, ← signBit_mod2 (sig * tv), hdd]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;> rcases (by omega : bH = 0 ∨ bH = 1) with rfl | rfl <;>
        (try omega) <;> decide
    · refine ⟨2 ^ j1, 2 ^ j0, hp1_lt, hp0_lt, ?_⟩
      unfold isSurvG8; dsimp only
      rw [hchi_R1 _ hp1_lt, hchi_R1 _ hp0_lt, hchi_d _ hp1_lt, hchi_d _ hp0_lt,
          hchi_p1_H, hchi_p0_H, hchi_p1_d, hchi_p0_d, hst_R, ← signBit_mod2 (sig * tv),
          show (sig * tv) % 2 = 1 by omega]
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl <;> rcases (by omega : bH = 0 ∨ bH = 1) with rfl | rfl <;>
        (try omega) <;> decide

/-- Pointwise product & square identity for `Sdiag` at `b_zero = 1 - (d0 + d1) % 2`. -/
private theorem Sdiag_bzero_pointwise (k d u v : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3)) (hu : u < 2 ^ (k - 3)) (_hv : v < 2 ^ (k - 3)) :
    let d0 := d % 2; let d1 := d / 2 % 2; let b_zero := 1 - (d0 + d1) % 2
    let dM2 := (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2
    Sdiag k d 0 b_zero u v * Sdiag k d 0 b_zero u v = (if dM2 = 1 - d0 then 1 else 0) ∧
    Sdiag k d 1 b_zero u v * Sdiag k d 1 b_zero u v = (if dM2 = 1 - d0 then 1 else 0) ∧
    Sdiag k d 0 b_zero u v * Sdiag k d 1 b_zero u v = signBit (1 - d0) * Fmode (k - 1) d d 1 (1 - d0) u v := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let d0 := d % 2; let d1 := d / 2 % 2; let b_zero := 1 - (d0 + d1) % 2
  have hd4 : d0 + 2 * d1 = d % 4 := by dsimp only [d0, d1]; omega
  have hxor_u : (u + H) ^^^ d = (u ^^^ d) + H := by
    have := xor_add_mul_pow (r := m) (a1 := u) (b1 := 1) (a2 := d) (b2 := 0) hu hdH
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.xor_zero] using this
  have hS_eq : ∀ sig, sig < 2 →
      Sdiag k d sig b_zero u v =
      modeVal8 (P_val k u v % 8) (P_val k (u ^^^ d) (v ^^^ d) % 8) sig (if sig = 0 then d0 else 1 - d0) +
      signBit b_zero * modeVal8 ((P_val k u v + (1 + 2 * (v % 4))) % 8)
        ((P_val k (u ^^^ d) (v ^^^ d) + (1 + 2 * xor2 (v % 4) (d % 4))) % 8) sig (if sig = 0 then d0 else 1 - d0) := by
    intro sig _
    unfold Sdiag; dsimp only [H, m, d0]
    rw [Fmode_eq_modeVal8 k d d sig _ u v (by omega),
        Fmode_eq_modeVal8 k d d sig _ (u + H) v (by omega), hxor_u]
    have h1 := P_val_shift_H k u v 1 0 (by omega)
    have h2 := P_val_shift_H k (u ^^^ d) (v ^^^ d) 1 0 (by omega)
    dsimp only at h1 h2; simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at h1 h2
    rw [xor_mod4_eq_xor2] at h2; rw [h1, h2]
    have hm1 : (P_val k u v % 8 + (1 + 2 * (v % 4))) % 8 = (P_val k u v + (1 + 2 * (v % 4))) % 8 := by omega
    have hm2 : (P_val k (u ^^^ d) (v ^^^ d) % 8 + (1 + 2 * xor2 (v % 4) (d % 4))) % 8 =
        (P_val k (u ^^^ d) (v ^^^ d) + (1 + 2 * xor2 (v % 4) (d % 4))) % 8 := by omega
    rw [hm1, hm2]
  rw [hS_eq 0 (by decide), hS_eq 1 (by decide)]
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hk11 : k - 1 - 1 = k - 2 := by omega
  have hkd2 : k ≥ 2 := by omega
  unfold Fmode; rw [hk11]; dsimp only
  simp only [Nat.one_mul]
  have hloc := thm_bzero_local d0 d1 (v % 4) (P_val k u v) (P_val k (u ^^^ d) (v ^^^ d))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  dsimp only at hloc
  rw [hd4, P_val_mod2 k u v, P_val_mod2 k (u ^^^ d) (v ^^^ d),
      P_val_div2_mod2 k u v hkd2, P_val_div2_mod2 k (u ^^^ d) (v ^^^ d) hkd2] at hloc
  exact hloc

/-- `32 ∣ ∑_{x < 2^(2m)} (Sdiag_0(x) * chi)^2` via `Fmode_supp_eq` and `I_val_prev_div64`. -/
private theorem Sdiag_bzero_sq_dvd32 (k d bu0 bv0 : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3)) :
    let m := k - 3; let H := 2 ^ m; let b_zero := 1 - (d % 2 + d / 2 % 2) % 2
    (32 : Int) ∣ sumInt (2 ^ (2 * m)) (fun x =>
      (pack2D m (Sdiag k d 0 b_zero) x * chi (2 * m) (bu0 + H * bv0) x) *
      (pack2D m (Sdiag k d 0 b_zero) x * chi (2 * m) (bu0 + H * bv0) x)) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 := d % 2; let b_zero := 1 - (d0 + d / 2 % 2) % 2
  have h2m : 2 ^ (2 * m) = H * H := by rw [Nat.two_mul, Nat.pow_add]
  have h1 : sumInt (2 ^ (2 * m)) (fun x =>
        (pack2D m (Sdiag k d 0 b_zero) x * chi (2 * m) (bu0 + H * bv0) x) *
        (pack2D m (Sdiag k d 0 b_zero) x * chi (2 * m) (bu0 + H * bv0) x)) =
      sumInt H (fun u => sumInt H (fun v => Fmode (k - 1) d d 1 (1 - d0) u v * Fmode (k - 1) d d 1 (1 - d0) u v)) := by
    have hw := wht2D_eq_wht m (fun u v => Fmode (k - 1) d d 1 (1 - d0) u v * Fmode (k - 1) d d 1 (1 - d0) u v) 0 0 (Nat.two_pow_pos _)
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    unfold wht2D wht at hw; simp only [chi_zero_left, Int.mul_one] at hw
    rw [hw]; apply sumInt_congr; intro x hx
    have hxm : x % H < H := Nat.mod_lt x (Nat.two_pow_pos _)
    have hxd : x / H < H := by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)
    dsimp only [pack2D]
    have hc : chi (2 * m) (bu0 + H * bv0) x * chi (2 * m) (bu0 + H * bv0) x = 1 := signBit_sq _
    have hpt := (Sdiag_bzero_pointwise k d (x % H) (x / H) hk hdH hxm hxd).1
    have hrew : (Sdiag k d 0 b_zero (x % H) (x / H) * chi (2 * m) (bu0 + H * bv0) x) *
        (Sdiag k d 0 b_zero (x % H) (x / H) * chi (2 * m) (bu0 + H * bv0) x) =
        Sdiag k d 0 b_zero (x % H) (x / H) * Sdiag k d 0 b_zero (x % H) (x / H) *
        (chi (2 * m) (bu0 + H * bv0) x * chi (2 * m) (bu0 + H * bv0) x) := mul_four_rearr _ _ _ _
    rw [hrew, hc, Int.mul_one, hpt]
    unfold Fmode; rw [show k - 1 - 1 = k - 2 by omega]; dsimp only
    split
    · exact (signBit_sq _).symm
    · decide
  rw [h1]
  have hsup := Fmode_supp_eq (k - 1) d d 1 (1 - d0) (by omega); dsimp only at hsup
  rw [show k - 1 - 2 = m by omega] at hsup
  have hH2 : ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) = K := by
    dsimp only [K]; push_cast; rw [← Int.pow_add]; congr 1; omega
  have hK64 : (64 : Int) ∣ K := by
    dsimp only [K]; have h64 : (64 : Int) = 2 ^ 6 := rfl
    rw [h64]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩; rw [← Int.pow_add]; congr 1; omega
  have hI_prev : (64 : Int) ∣ I_val (k - 1) d d := by
    apply I_val_prev_div64 k d d hk hdH hdH
    intro a b ha hb hab
    by_cases hk7 : k = 7
    · subst hk7; exact Wmode_k5_quad_base a b (by simpa using ha) (by simpa using hb) hab
    · have ih2 := indHyp_all (k - 2) (by omega)
      exact ih2.1 a b 0 (a % 2) 0 0 (by rw [show k - 2 - 2 = k - 4 by omega]; exact ha)
        (by rw [show k - 2 - 2 = k - 4 by omega]; exact hb) (by decide) (by omega)
        (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rcases hK64 with ⟨qK, hqK⟩; rcases hI_prev with ⟨qI, hqI⟩
  rw [hH2, hqK, hqI] at hsup
  dsimp only [H]
  rcases signBit_cases (1 - d0) with hs | hs <;> rw [hs] at hsup
  · simp only [Int.one_mul] at hsup; exact ⟨qK + qI, by omega⟩
  · simp only [Int.neg_mul, Int.one_mul] at hsup; exact ⟨qK - qI, by omega⟩

/-- XOR difference of surviving `sig=0` and `sig=1` frequencies at `b_zero` survives at `k - 1`. -/
private theorem isSurvG8_bzero_diff (k d bu0 bv0 bu1 bv1 : Nat) (hk : k ≥ 7)
    (hdH : d < 2 ^ (k - 3))
    (hbu0 : bu0 < 2 ^ (k - 3)) (hbv0 : bv0 < 2 ^ (k - 3))
    (hbu1 : bu1 < 2 ^ (k - 3)) (hbv1 : bv1 < 2 ^ (k - 3))
    (hS0 : isSurvG8 k d d 0 (d % 2) (bu0 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))
      (bv0 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2)))
    (hS1 : isSurvG8 k d d 1 (1 - d % 2) (bu1 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))
      (bv1 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))) :
    isSurvG8 (k - 1) d d 1 (1 - d % 2) (bu0 ^^^ bu1) (bv0 ^^^ bv1) := by
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let d0 := d % 2; let b_zero := 1 - (d0 + d / 2 % 2) % 2
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  rw [hH_eq] at hdH hbu0 hbv0 hbu1 hbv1
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hbz_lt : b_zero < 2 := by dsimp only [b_zero]; omega
  have hR1 : R - 1 = (H - 1) + H * 1 := by omega
  have hchi_R1 : ∀ u0, u0 < H → chi r (u0 + H * b_zero) (R - 1) = chi m u0 (H - 1) * signBit b_zero := by
    intro u0 hu0; rw [hR1]
    have := chi_add_split m 1 u0 b_zero (H - 1) 1 hu0 (by omega)
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 b_zero 1 (by decide) hbz_lt, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
  have hchi_d : ∀ u0, u0 < H → chi r (u0 + H * b_zero) d = chi m u0 d := by
    intro u0 hu0; have hd_eq : d = d + H * 0 := by omega
    conv => lhs; rw [hd_eq]
    have := chi_add_split m 1 u0 b_zero d 0 hu0 hdH
    rw [← hr] at this; rw [this, chi_zero_right, Int.mul_one]
  unfold isSurvG8 at hS0 hS1 ⊢; dsimp only at hS0 hS1 ⊢
  rw [show k - 1 - 2 = m by omega]
  rw [hchi_R1 bu0 hbu0, hchi_R1 bv0 hbv0, hchi_d bu0 hbu0, hchi_d bv0 hbv0] at hS0
  rw [hchi_R1 bu1 hbu1, hchi_R1 bv1 hbv1, hchi_d bu1 hbu1, hchi_d bv1 hbv1] at hS1
  have h10 : signBit (d % 2 + d % 2) = 1 := by rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]; rfl
  have h11 : signBit (1 - d % 2 + d % 2) = -1 := by rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]; rfl
  rw [h10] at hS0; rw [h11] at hS1 ⊢
  have hbz2 : signBit b_zero * signBit b_zero = 1 := signBit_sq _
  refine ⟨?_, ?_, ?_⟩
  · rw [chi_xor_left]
    have : (chi m bu0 (H - 1) * signBit b_zero) * (chi m bu1 (H - 1) * signBit b_zero) =
        (chi m bu0 (H - 1) * chi m bu1 (H - 1)) * (signBit b_zero * signBit b_zero) := mul_four_rearr _ _ _ _
    rw [hS0.1, hS1.1, hbz2, Int.mul_one, Int.one_mul] at this; exact this.symm
  · rw [chi_xor_left]
    have : (chi m bv0 (H - 1) * signBit b_zero) * (chi m bv1 (H - 1) * signBit b_zero) =
        (chi m bv0 (H - 1) * chi m bv1 (H - 1)) * (signBit b_zero * signBit b_zero) := mul_four_rearr _ _ _ _
    rw [hS0.2.1, hS1.2.1, hbz2, Int.mul_one, Int.one_mul] at this; exact this.symm
  · rw [chi_xor_left, chi_xor_left]
    have : (chi m bu0 d * chi m bu1 d) * (chi m bv0 d * chi m bv1 d) =
        (chi m bu0 d * chi m bv0 d) * (chi m bu1 d * chi m bv1 d) := mul_four_rearr _ _ _ _
    rw [this, hS0.2.2, hS1.2.2]; simp only [Nat.zero_mul, show signBit 0 = 1 by decide, Int.one_mul]

/-- Parity XOR between `sig=0` and `sig=1` at `b_zero = 1 - (d0 + d1) % 2`. -/
private theorem diag_sec_bzero_xor (k d bu0 bv0 bu1 bv1 : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2)
    (hbu0 : bu0 < 2 ^ (k - 3)) (hbv0 : bv0 < 2 ^ (k - 3))
    (hbu1 : bu1 < 2 ^ (k - 3)) (hbv1 : bv1 < 2 ^ (k - 3))
    (hS0 : isSurvG8 k d d 0 (d % 2) (bu0 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))
      (bv0 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2)))
    (hS1 : isSurvG8 k d d 1 (1 - d % 2) (bu1 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))
      (bv1 + 2 ^ (k - 3) * (1 - (d % 2 + d / 2 % 2) % 2))) :
    let H := 2 ^ (k - 3); let d0 := d % 2; let b_zero := 1 - (d0 + d / 2 % 2) % 2
    let p0 : Nat := if (Wmode k d d 0 d0 (bu0 + H * b_zero) (bv0 + H * b_zero) / 32) % 2 ≠ 0 then 1 else 0
    let p1 : Nat := if (Wmode k d d 1 (1 - d0) (bu1 + H * b_zero) (bv1 + H * b_zero) / 32) % 2 ≠ 0 then 1 else 0
    (p0 + p1) % 2 = ((I_val k d d / 64) % 2).toNat := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  let d0 := d % 2; let d1 := d / 2 % 2; let b_zero := 1 - (d0 + d1) % 2
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hH_eq] at hd2 hbu0 hbv0 hbu1 hbv1
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hdH : d < H := by omega
  have hbz_lt : b_zero < 2 := by dsimp only [b_zero]; omega
  have hbu0_R : bu0 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbu0 hbz_lt
  have hbv0_R : bv0 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbv0 hbz_lt
  have hbu1_R : bu1 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbu1 hbz_lt
  have hbv1_R : bv1 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbv1 hbz_lt
  have hW0_32 := diag_sec_dvd32 k d 0 (bu0 + H * b_zero) (bv0 + H * b_zero) (by omega) hd1 hd2 (by decide) hbu0_R hbv0_R
  have hW1_32 := diag_sec_dvd32 k d 1 (bu1 + H * b_zero) (bv1 + H * b_zero) (by omega) hd1 hd2 (by decide) hbu1_R hbv1_R
  dsimp only at hW0_32 hW1_32
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hW0_32 hW1_32
  have hW0_S : Wmode k d d 0 d0 (bu0 + H * b_zero) (bv0 + H * b_zero) =
      2 * wht2D m (Sdiag k d 0 b_zero) bu0 bv0 := by
    have h := Wmode_diag_sec_split k d 0 (bu0 + H * b_zero) (bv0 + H * b_zero) (by omega) hdH (by decide) hbu0_R hbv0_R
    dsimp only at h
    rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0, add_mul_pow_mod hbu0, add_mul_pow_mod hbv0] at h
    simpa using h
  have hW1_S : Wmode k d d 1 (1 - d0) (bu1 + H * b_zero) (bv1 + H * b_zero) =
      2 * wht2D m (Sdiag k d 1 b_zero) bu1 bv1 := by
    have h := Wmode_diag_sec_split k d 1 (bu1 + H * b_zero) (bv1 + H * b_zero) (by omega) hdH (by decide) hbu1_R hbv1_R
    dsimp only at h
    rw [hH_eq, add_mul_pow_div hbu1, add_mul_pow_div hbv1, add_mul_pow_mod hbu1, add_mul_pow_mod hbv1] at h
    simpa using h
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
  rcases wht_three_symm_transversal (2 * m) s1' s2' s3' (by omega) hs1' hs2' hs3' hne1' hne2' hne3' with ⟨emb', hemb', hspec'⟩
  have hsum_8 : ∀ u : Nat → Int,
      (∀ x, x < 2 ^ (2 * m) → u (x ^^^ s1') = 1 * u x) →
      (∀ x, x < 2 ^ (2 * m) → u (x ^^^ s2') = 1 * u x) →
      (∀ x, x < 2 ^ (2 * m) → u (x ^^^ s3') = 1 * u x) →
      sumInt (2 ^ (2 * m)) u = 8 * sumInt (2 ^ (2 * m - 3)) (fun y => u (emb' y)) := by
    intro u hu1 hu2 hu3
    have h1 := (hspec' 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun x => u x + 1)
      (fun x hx => by rw [hu1 x hx]; omega) (fun x hx => by rw [hu2 x hx]; omega)
      (fun x hx => by rw [hu3 x hx]; omega)).1
    have h2 := (hspec' 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun x => u x - 1)
      (fun x hx => by rw [hu1 x hx]; omega) (fun x hx => by rw [hu2 x hx]; omega)
      (fun x hx => by rw [hu3 x hx]; omega)).1
    have hsub : sumInt (2 ^ (2 * m)) (fun x => (u x + 1) * (u x + 1)) -
        sumInt (2 ^ (2 * m)) (fun x => (u x - 1) * (u x - 1)) =
        8 * sumInt (2 ^ (2 * m - 3)) (fun y => (u (emb' y) + 1) * (u (emb' y) + 1)) -
        8 * sumInt (2 ^ (2 * m - 3)) (fun y => (u (emb' y) - 1) * (u (emb' y) - 1)) := by rw [h1, h2]
    rw [← sumInt_sub, ← Int.mul_sub, ← sumInt_sub] at hsub
    have hpt : ∀ z : Int, (z + 1) * (z + 1) - (z - 1) * (z - 1) = 4 * z := sq_diff_4_d
    rw [sumInt_congr (fun x _ => hpt (u x)), sumInt_congr (fun y _ => hpt (u (emb' y))),
        sumInt_mul_left, sumInt_mul_left] at hsub; omega
  let u0_fn : Nat → Int := fun x => pack2D m (Sdiag k d 0 b_zero) x * chi (2 * m) (bu0 + H * bv0) x
  let u1_fn : Nat → Int := fun x => pack2D m (Sdiag k d 1 b_zero) x * chi (2 * m) (bu1 + H * bv1) x
  have hR1 : R - 1 = (H - 1) + H * 1 := by omega
  have hchi_R1 : ∀ u0, u0 < H → chi r (u0 + H * b_zero) (R - 1) = chi m u0 (H - 1) * signBit b_zero := by
    intro u0 hu0; rw [hR1]
    have := chi_add_split m 1 u0 b_zero (H - 1) 1 hu0 (by omega)
    rw [← hr] at this; rw [this]; congr 1
    rw [chi_bit0 1 b_zero 1 (by decide) hbz_lt, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.mul_one]
  have hchi_d : ∀ u0, u0 < H → chi r (u0 + H * b_zero) d = chi m u0 d := by
    intro u0 hu0; have hd_eq : d = d + H * 0 := by omega
    conv => lhs; rw [hd_eq]
    have := chi_add_split m 1 u0 b_zero d 0 hu0 hdH
    rw [← hr] at this; rw [this, chi_zero_right, Int.mul_one]
  have hinv_u : ∀ (uf : Nat → Int) (sig bu bv : Nat), sig < 2 → bu < H → bv < H →
      isSurvG8 k d d sig (if sig = 0 then d0 else 1 - d0) (bu + H * b_zero) (bv + H * b_zero) →
      (∀ x, uf x = pack2D m (Sdiag k d sig b_zero) x * chi (2 * m) (bu + H * bv) x) →
      (∀ x, x < 2 ^ (2 * m) → uf (x ^^^ s1') = 1 * uf x) ∧
      (∀ x, x < 2 ^ (2 * m) → uf (x ^^^ s2') = 1 * uf x) ∧
      (∀ x, x < 2 ^ (2 * m) → uf (x ^^^ s3') = 1 * uf x) := by
    intro uf sig bu bv hsig hbu hbv hS huf_eq
    let tv := if sig = 0 then d0 else 1 - d0
    have hsym := Sdiag_symm k d sig b_zero (by omega) hdH hsig
    unfold isSurvG8 at hS; dsimp only at hS
    rw [hchi_R1 bu hbu, hchi_R1 bv hbv, hchi_d bu hbu, hchi_d bv hbv] at hS
    have hst_R : signBit (tv + d0) = signBit sig := by
      dsimp only [tv, d0]; rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
      · simp only [↓reduceIte]; rw [← signBit_mod2 (d % 2 + d % 2), show (d % 2 + d % 2) % 2 = 0 by omega]
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [← signBit_mod2 (1 - d % 2 + d % 2), show (1 - d % 2 + d % 2) % 2 = 1 by omega]
    have hcb_u : chi m bu (H - 1) = signBit (sig + b_zero) := by
      rw [hst_R] at hS; rw [signBit_add]; exact mul_sign_eq_target_d hS.1 (signBit_cases b_zero)
    have hcb_v : chi m bv (H - 1) = signBit (sig + b_zero) := by
      rw [hst_R] at hS; rw [signBit_add]; exact mul_sign_eq_target_d hS.2.1 (signBit_cases b_zero)
    have hmod_xor : ∀ x a b, x < 2 ^ (2 * m) → a < H → b < H →
        (x ^^^ (a + H * b)) % H = (x % H) ^^^ a ∧ (x ^^^ (a + H * b)) / H = (x / H) ^^^ b := by
      intro x a b hx ha hb
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxm : x % H < H := Nat.mod_lt x (Nat.two_pow_pos _)
      have hxr := xor_add_mul_pow (r := m) (b1 := x / H) (b2 := b) hxm ha
      rw [← hx_eq] at hxr; rw [hxr]
      exact ⟨add_mul_pow_mod (xor_lt_two_pow hxm ha), add_mul_pow_div (xor_lt_two_pow hxm ha)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rw [huf_eq, huf_eq]; unfold pack2D
      have hm := hmod_xor x (H - 1) 0 hx (by omega) (Nat.two_pow_pos _)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] at hm
      rw [hm.1, hm.2, hsym.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos _)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega))]
      rw [chi_xor_right]
      have hc := chi_pack2D m (H - 1) 0 bu bv (by omega) hbu
      simp only [Nat.mul_zero, Nat.add_zero, chi_zero_right, Int.mul_one] at hc
      rw [hc, hcb_u]; exact mul_sign_inv_rev (signBit_sq (sig + b_zero))
    · intro x hx; rw [huf_eq, huf_eq]; unfold pack2D
      have hm := hmod_xor x 0 (H - 1) hx (Nat.two_pow_pos _) (by omega)
      simp only [Nat.zero_add, Nat.xor_zero] at hm
      rw [hm.1, hm.2, hsym.2.1 _ _ (Nat.mod_lt x (Nat.two_pow_pos _)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega))]
      rw [chi_xor_right]
      have hc := chi_pack2D m 0 (H - 1) bu bv (Nat.two_pow_pos _) hbu
      simp only [Nat.zero_add, chi_zero_right, Int.one_mul] at hc
      rw [hc, hcb_v]; exact mul_sign_inv_rev (signBit_sq (sig + b_zero))
    · intro x hx; rw [huf_eq, huf_eq]; unfold pack2D
      have hm := hmod_xor x d d hx hdH hdH
      rw [hm.1, hm.2, hsym.2.2 _ _ (Nat.mod_lt x (Nat.two_pow_pos _)) (by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega))]
      rw [chi_xor_right, chi_pack2D m d d bu bv hdH hbu, hS.2.2]
      exact mul_sign_inv_rev (signBit_sq (sig * tv))
  have hu0_inv := hinv_u u0_fn 0 bu0 bv0 (by decide) hbu0 hbv0 hS0 (fun _ => rfl)
  have hu1_inv := hinv_u u1_fn 1 bu1 bv1 (by decide) hbu1 hbv1 hS1 (fun _ => rfl)
  have h4_u : (4 : Int) ∣
      ((sumInt (2 ^ (2 * m - 3)) (fun y => u0_fn (emb' y)) + sumInt (2 ^ (2 * m - 3)) (fun y => u1_fn (emb' y))) -
       (sumInt (2 ^ (2 * m - 3)) (fun y => u0_fn (emb' y) * u0_fn (emb' y)) +
        sumInt (2 ^ (2 * m - 3)) (fun y => u0_fn (emb' y) * u1_fn (emb' y)))) := by
    rw [← sumInt_add, ← sumInt_add, ← sumInt_sub]
    apply sumInt_dvd; intro y hy
    have hx := hemb' y hy
    have hxm : emb' y % H < H := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hxd : emb' y / H < H := by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)
    have hpt := Sdiag_bzero_pointwise k d (emb' y % H) (emb' y / H) hk hdH hxm hxd
    dsimp only at hpt
    dsimp only [u0_fn, u1_fn, pack2D]
    have hc0 : chi (2 * m) (bu0 + H * bv0) (emb' y) = 1 ∨ chi (2 * m) (bu0 + H * bv0) (emb' y) = -1 := signBit_cases _
    have hc1 : chi (2 * m) (bu1 + H * bv1) (emb' y) = 1 ∨ chi (2 * m) (bu1 + H * bv1) (emb' y) = -1 := signBit_cases _
    have ha_val : Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) * Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) = 0 ∨
        Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) * Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) = 1 := by
      rw [hpt.1]; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hb_val : Sdiag k d 1 b_zero (emb' y % H) (emb' y / H) * Sdiag k d 1 b_zero (emb' y % H) (emb' y / H) =
        Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) * Sdiag k d 0 b_zero (emb' y % H) (emb' y / H) := by
      rw [hpt.1, hpt.2.1]
    exact int_4_dvd_ab ha_val hb_val hc0 hc1
  have hU0 := hsum_8 u0_fn hu0_inv.1 hu0_inv.2.1 hu0_inv.2.2
  have hU1 := hsum_8 u1_fn hu1_inv.1 hu1_inv.2.1 hu1_inv.2.2
  have hUsq := hsum_8 (fun x => u0_fn x * u0_fn x)
    (fun x hx => by rw [hu0_inv.1 x hx]; exact mul_one_sq)
    (fun x hx => by rw [hu0_inv.2.1 x hx]; exact mul_one_sq)
    (fun x hx => by rw [hu0_inv.2.2 x hx]; exact mul_one_sq)
  have hUpr := hsum_8 (fun x => u0_fn x * u1_fn x)
    (fun x hx => by rw [hu0_inv.1 x hx, hu1_inv.1 x hx]; exact mul_one_prod)
    (fun x hx => by rw [hu0_inv.2.1 x hx, hu1_inv.2.1 x hx]; exact mul_one_prod)
    (fun x hx => by rw [hu0_inv.2.2 x hx, hu1_inv.2.2 x hx]; exact mul_one_prod)
  have hU0_W : 2 * sumInt (2 ^ (2 * m)) u0_fn = Wmode k d d 0 d0 (bu0 + H * b_zero) (bv0 + H * b_zero) := by
    rw [hW0_S, wht2D_eq_wht m _ bu0 bv0 hbu0]; rfl
  have hU1_W : 2 * sumInt (2 ^ (2 * m)) u1_fn = Wmode k d d 1 (1 - d0) (bu1 + H * b_zero) (bv1 + H * b_zero) := by
    rw [hW1_S, wht2D_eq_wht m _ bu1 bv1 hbu1]; rfl
  have hUsq_32 : (32 : Int) ∣ sumInt (2 ^ (2 * m)) (fun x => u0_fn x * u0_fn x) :=
    Sdiag_bzero_sq_dvd32 k d bu0 bv0 hk hdH
  let du := bu0 ^^^ bu1; let dv := bv0 ^^^ bv1
  have hdu_lt : du < H := xor_lt_two_pow hbu0 hbu1
  have hdv_lt : dv < H := xor_lt_two_pow hbv0 hbv1
  have hUpr_W : sumInt (2 ^ (2 * m)) (fun x => u0_fn x * u1_fn x) =
      signBit (1 - d0) * Wmode (k - 1) d d 1 (1 - d0) du dv := by
    have hbx : (bu0 + H * bv0) ^^^ (bu1 + H * bv1) = du + H * dv := xor_add_mul_pow hbu0 hbu1
    unfold Wmode; rw [show k - 1 - 2 = m by omega, wht2D_eq_wht m _ du dv hdu_lt, ← hbx]
    unfold wht; rw [← sumInt_mul_left]; apply sumInt_congr; intro x hx
    have hxm : x % H < H := Nat.mod_lt x (Nat.two_pow_pos _)
    have hxd : x / H < H := by rw [h2m] at hx; exact Nat.div_lt_of_lt_mul (by omega)
    dsimp only [u0_fn, u1_fn, pack2D]
    have hmul : (Sdiag k d 0 b_zero (x % H) (x / H) * chi (2 * m) (bu0 + H * bv0) x) *
        (Sdiag k d 1 b_zero (x % H) (x / H) * chi (2 * m) (bu1 + H * bv1) x) =
        (Sdiag k d 0 b_zero (x % H) (x / H) * Sdiag k d 1 b_zero (x % H) (x / H)) *
        (chi (2 * m) (bu0 + H * bv0) x * chi (2 * m) (bu1 + H * bv1) x) := mul_four_rearr _ _ _ _
    have hpt2 := (Sdiag_bzero_pointwise k d (x % H) (x / H) hk hdH hxm hxd).2.2
    rw [hmul, hpt2, ← chi_xor_left, Int.mul_assoc]
  have hS_prev_du : isSurvG8 (k - 1) d d 1 (1 - d0) du dv :=
    isSurvG8_bzero_diff k d bu0 bv0 bu1 bv1 hk hdH hbu0 hbv0 hbu1 hbv1 hS0 hS1
  have hS_prev_0 : isSurvG8 (k - 1) d d 0 d0 0 0 := by
    unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul]
    rw [← signBit_mod2 (d0 + d % 2), show (d0 + d % 2) % 2 = 0 by omega]; decide
  have ih1 := indHyp_all (k - 1) (by omega)
  have hkm : k - 1 - 2 = m := by omega
  have hnc1 : ¬ ((d = 0 ∨ d = 2 ^ (k - 1 - 2) - 1) ∧ (d = 0 ∨ d = 2 ^ (k - 1 - 2) - 1)) := by
    rw [hkm]; rintro ⟨h1 | h1, _⟩ <;> omega
  rcases ih1.2.1 d d (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH) hnc1 with ⟨dom1, hdom1_lt, hdom1⟩
  rcases ih1.1 d d 1 (1 - d0) du dv (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH)
    (by decide) (by omega) (by rw [hkm]; exact hdu_lt) (by rw [hkm]; exact hdv_lt) with ⟨qdu, hqdu⟩
  rcases ih1.1 d d 0 d0 0 0 (by rw [hkm]; exact hdH) (by rw [hkm]; exact hdH)
    (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨q0, hq0⟩
  have hpar_eq : qdu % 2 = q0 % 2 := by
    have hd1_ := hdom1 1 (1 - d0) du dv (by decide) (by omega) (by rw [hkm]; exact hdu_lt) (by rw [hkm]; exact hdv_lt)
    have hd0_ := hdom1 0 d0 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    simp only [hS_prev_du, hS_prev_0, and_true, show (1 + (1 - d0)) % 2 = d0 by omega,
      show (0 + d0) % 2 = d0 by omega] at hd1_ hd0_
    rw [hqdu] at hd1_; rw [hq0] at hd0_
    by_cases hdm : d0 = dom1
    · simp only [hdm, ↓reduceIte] at hd1_ hd0_; omega
    · simp only [hdm, ↓reduceIte] at hd1_ hd0_
      rcases hd1_ with ⟨u1, hu1⟩; rcases hd0_ with ⟨u0, hu0⟩; omega
  have hI_eq : I_val k d d = 64 * q0 := by
    have h := I_val_eq_Wmode_prev k d d (by omega) hdH hdH; simp only [↓reduceIte] at h
    rw [h, hq0]; omega
  rcases h4_u with ⟨u4, hu4⟩
  rcases hUsq_32 with ⟨usq, husq⟩
  rcases hW0_32 with ⟨v0, hv0⟩; rcases hW1_32 with ⟨v1, hv1⟩
  rw [hUpr_W, hqdu] at hUpr; rw [hI_eq]
  rw [hv0] at hU0_W ⊢; rw [hv1] at hU1_W ⊢
  have hUpr_or : 16 * qdu = 8 * sumInt (2 ^ (2 * m - 3)) (fun y => u0_fn (emb' y) * u1_fn (emb' y)) ∨
      -(16 * qdu) = 8 * sumInt (2 ^ (2 * m - 3)) (fun y => u0_fn (emb' y) * u1_fn (emb' y)) := by
    rcases signBit_cases (1 - d0) with hs | hs <;> rw [hs] at hUpr
    · left; simp only [Int.one_mul] at hUpr; exact hUpr
    · right; simp only [Int.neg_mul, Int.one_mul] at hUpr; exact hUpr
  have hmod : (v0 + v1) % 2 = q0 % 2 :=
    bzero_mod_arith hU0 hU1 hUsq hUpr_or hu4 husq hU0_W hU1_W hpar_eq
  exact bzero_xor_finish hmod

/-- **UNIVERSAL `bH_odd(0) ^ bH_odd(1) = (I_val k d d / 64) % 2` THEOREM (`ALL k ≥ 7`, `1 ≤ d ≤ H - 2`)**. -/
theorem diag_sec_bH_odd_structure (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) :
    let H := 2 ^ (k - 3); let R := 2 ^ (k - 2); let d0 := d % 2
    ∃ bH0 bH1 : Nat, bH0 < 2 ∧ bH1 < 2 ∧
      (bH0 + bH1) % 2 = ((I_val k d d / 64) % 2).toNat ∧
      (∀ sig bu bv, sig < 2 → bu < R → bv < R →
        let tv := if sig = 0 then d0 else 1 - d0
        let bH_odd := if sig = 0 then bH0 else bH1
        if isSurvG8 k d d sig tv bu bv ∧ bu / H = bv / H then
          if bu / H = bH_odd then (Wmode k d d sig tv bu bv / 32) % 2 ≠ 0
          else (64 : Int) ∣ Wmode k d d sig tv bu bv
        else Wmode k d d sig tv bu bv = 0) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let r := k - 2; let R := 2 ^ r
  let d0 := d % 2; let d1 := d / 2 % 2; let b_zero := 1 - (d0 + d1) % 2
  have hr : r = m + 1 := by omega
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hR_eq : 2 ^ (k - 2) = R := rfl
  rw [hH_eq] at hd2
  have hHge16 : H ≥ 16 := by have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hR2H : R = 2 * H := by show 2 ^ r = 2 * 2 ^ m; rw [hr, Nat.pow_succ, Nat.mul_comm]
  have hdH : d < H := by omega
  have hbz_lt : b_zero < 2 := by dsimp only [b_zero]; omega
  rcases exists_surv_diag_sec_bH k d 0 b_zero hk hd1 hd2 (by decide) hbz_lt with ⟨bu0, bv0, hbu0, hbv0, hS0⟩
  rcases exists_surv_diag_sec_bH k d 1 b_zero hk hd1 hd2 (by decide) hbz_lt with ⟨bu1, bv1, hbu1, hbv1, hS1⟩
  change bu0 < H at hbu0; change bv0 < H at hbv0; change bu1 < H at hbu1; change bv1 < H at hbv1
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hS0 hS1
  have hbu0_R : bu0 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbu0 hbz_lt
  have hbv0_R : bv0 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbv0 hbz_lt
  have hbu1_R : bu1 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbu1 hbz_lt
  have hbv1_R : bv1 + H * b_zero < R := by rw [hR2H]; exact add_mul_lt_two_mul hbv1 hbz_lt
  let p0 : Nat := if (Wmode k d d 0 d0 (bu0 + H * b_zero) (bv0 + H * b_zero) / 32) % 2 ≠ 0 then 1 else 0
  let p1 : Nat := if (Wmode k d d 1 (1 - d0) (bu1 + H * b_zero) (bv1 + H * b_zero) / 32) % 2 ≠ 0 then 1 else 0
  let bH0 : Nat := if p0 = 1 then b_zero else 1 - b_zero
  let bH1 : Nat := if p1 = 1 then b_zero else 1 - b_zero
  have hp01_xor : (p0 + p1) % 2 = ((I_val k d d / 64) % 2).toNat :=
    diag_sec_bzero_xor k d bu0 bv0 bu1 bv1 hk hd1 hd2 hbu0 hbv0 hbu1 hbv1 hS0 hS1
  refine ⟨bH0, bH1, by dsimp only [bH0]; split <;> omega, by dsimp only [bH1]; split <;> omega, ?_, ?_⟩
  · rw [← hp01_xor]
    exact ite_bzero_xor (by dsimp only [p0]; split <;> decide) (by dsimp only [p1]; split <;> decide) hbz_lt
  · intro sig bu bv hsig hbu hbv
    rw [hR_eq] at hbu hbv
    rw [hH_eq]
    have hd_R : d < 2 ^ (k - 2) := by rw [hR_eq, hR2H]; omega
    rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
    · simp only [↓reduceIte]
      split
      · rename_i hcond
        have h32 := diag_sec_dvd32 k d 0 bu bv (by omega) hd1 hd2 (by decide) hbu hbv
        simp only [↓reduceIte] at h32
        have hdiff := diag_sec_v5_parity_diff k d 0 bu bv (bu0 + H * b_zero) (bv0 + H * b_zero) hk hd1 hd2 (by decide)
          hbu hbv hbu0_R hbv0_R hcond.1 hS0 hcond.2 (by rw [hH_eq, add_mul_pow_div hbu0, add_mul_pow_div hbv0])
        dsimp only at hdiff; simp only [↓reduceIte] at hdiff
        rw [hH_eq, add_mul_pow_div hbu0] at hdiff
        have hbu_d : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbu; omega)
        rcases h32 with ⟨v, hv⟩; rw [hv] at hdiff ⊢
        dsimp only [bH0, p0]
        exact bH_odd_branch hbu_d hbz_lt hdiff
      · rename_i hcond
        by_cases hS : isSurvG8 k d d 0 d0 bu bv
        · have hne : bu / H ≠ bv / H := fun heq => hcond ⟨hS, heq⟩
          have hs := Wmode_diag_sec_split k d 0 bu bv (by omega) hdH (by decide) hbu hbv
          dsimp only at hs; rw [hH_eq] at hs; simp only [hne, ↓reduceIte] at hs; exact hs
        · exact Wmode_eq_zero_of_not_isSurvG8 k d d 0 d0 bu bv (by omega) hd_R hd_R (by dsimp only [d0]; omega) hS
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      split
      · rename_i hcond
        have h32 := diag_sec_dvd32 k d 1 bu bv (by omega) hd1 hd2 (by decide) hbu hbv
        simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h32
        have hdiff := diag_sec_v5_parity_diff k d 1 bu bv (bu1 + H * b_zero) (bv1 + H * b_zero) hk hd1 hd2 (by decide)
          hbu hbv hbu1_R hbv1_R hcond.1 hS1 hcond.2 (by rw [hH_eq, add_mul_pow_div hbu1, add_mul_pow_div hbv1])
        dsimp only at hdiff; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hdiff
        rw [hH_eq, add_mul_pow_div hbu1] at hdiff
        have hbu_d : bu / H < 2 := Nat.div_lt_of_lt_mul (by rw [hR2H] at hbu; omega)
        rcases h32 with ⟨v, hv⟩; rw [hv] at hdiff ⊢
        dsimp only [bH1, p1]
        exact bH_odd_branch hbu_d hbz_lt hdiff
      · rename_i hcond
        by_cases hS : isSurvG8 k d d 1 (1 - d0) bu bv
        · have hne : bu / H ≠ bv / H := fun heq => hcond ⟨hS, heq⟩
          have hs := Wmode_diag_sec_split k d 1 bu bv (by omega) hdH (by decide) hbu hbv
          dsimp only at hs; rw [hH_eq] at hs; simp only [show (1 : Nat) ≠ 0 by decide, hne, ↓reduceIte] at hs; exact hs
        · exact Wmode_eq_zero_of_not_isSurvG8 k d d 1 (1 - d0) bu bv (by omega) hd_R hd_R (by dsimp only [d0]; omega) hS

end MultiplicationMagic
