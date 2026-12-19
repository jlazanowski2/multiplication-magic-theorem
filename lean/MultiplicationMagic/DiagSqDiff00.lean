/-
  DiagSqDiff00.lean — Theorem G Part A (`8K ∣ odd_sqdiff_00 k`, i.e., `C_k = 0`, ALL `k ≥ 7`)
  ============================================================================================
  100% Pure Lean 4 (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero axioms).

  Proves `odd_sqdiff_00_div_8K`:
      ∀ k ≥ 7, (8 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_00 k
  via:
    1. Exact 2D Wiener-Khinchin reduction (`odd_sqdiff_00_div_8K_iff_auto`):
       `(8 * K) ∣ odd_sqdiff_00 k ↔ 2^17 ∣ (∑_{ap, aq < R} (I_val k ap aq)^2 + 2^14)`.
    2. Exact `D_4` folding + off-diagonal cancellation (`offdiag_I_val_sq_div_2p17`) +
       diagonal reduction (`diag_I_val_sq_reduce_to_256`):
       reduces strictly to `256 ∣ ∑_{d = 0}^{Q2 - 2} I_val k d d`.
    3. Exact `4×4` block-shift decomposition:
       `∑_{d = 0}^{Q2 - 2} I_val k d d = ∑_{c < Q2} s2(c) - ∑_{x, y < Q2} K4(x, y)`.
    4. Exact complement symmetry `s2(c ^^^ (Q2 - 1)) = s2(c)` + `thm_G_4orbit_matrices`
       (`128 ∣ s2(c)` for ALL `1 ≤ c < Q2 / 2`).
    5. Exact `c = 0` evaluation (`b_sq_odd_all` + `r2_sum`) + `thm_G_K4_mid` (`K4` → `bk2Shift`)
       + `Phi_mod4_eq_one` (`Phi k % 4 = 1`) → `256 ∣ (2 * s2(0) - ∑ K4)`!
-/

import MultiplicationMagic.DiagonalEven

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 0: SMALL ZERO-CONTEXT ARITHMETIC & SUMMATION HELPERS
-- ============================================================================

private theorem sumInt_D4_fold (m : Nat) (f : Nat → Nat → Int)
    (hswap : ∀ a b, f b a = f a b)
    (hcomp_a : ∀ a b, a < 2 ^ (m + 1) → f (a ^^^ (2 ^ (m + 1) - 1)) b = f a b)
    (hcomp_b : ∀ a b, b < 2 ^ (m + 1) → f a (b ^^^ (2 ^ (m + 1) - 1)) = f a b) :
    sumInt (2 ^ (m + 1)) (fun a => sumInt (2 ^ (m + 1)) (fun b => f a b)) =
    4 * sumInt (2 ^ m) (fun d => f d d) +
    8 * sumInt (2 ^ m) (fun a => sumInt (2 ^ m) (fun b => if a < b then f a b else 0)) := by
  let H := 2 ^ m; let R := 2 ^ (m + 1)
  have hR2H : R = 2 * H := by show 2 ^ (m + 1) = 2 * 2 ^ m; rw [Nat.pow_succ, Nat.mul_comm]
  have hfold_half : ∀ g : Nat → Int, (∀ x, x < H → g (R - 1 - x) = g x) →
      sumInt R g = 2 * sumInt H g := by
    intro g hg
    rw [hR2H, sumInt_double]
    have hrev : sumInt H (fun i => g (H + i)) = sumInt H (fun i => g (H - 1 - i)) := by
      apply sumInt_congr; intro i hi
      have hsub : R - 1 - (H - 1 - i) = H + i := by omega
      rw [← hsub, hg (H - 1 - i) (by omega)]
    have hrev2 : sumInt H (fun i => g (H - 1 - i)) = sumInt H g :=
      (sumInt_bij' (fun i => H - 1 - i) (fun i => H - 1 - i)
        (fun i hi => by omega) (fun j hj => by omega)
        (fun j hj => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
    rw [sumInt_add, hrev, hrev2]; omega
  rw [hfold_half (fun a => sumInt R (fun b => f a b)) (fun a ha => by
    have haR : a < R := by omega
    rw [← xor_pow_sub_one_eq_sub haR]
    exact sumInt_congr (fun b _ => hcomp_a a b haR))]
  have hin : ∀ a, sumInt R (fun b => f a b) = 2 * sumInt H (fun b => f a b) := fun a =>
    hfold_half (fun b => f a b) (fun b hb => by
      have hbR : b < R := by omega
      rw [← xor_pow_sub_one_eq_sub hbR]
      exact hcomp_b a b hbR)
  rw [sumInt_congr (fun a _ => hin a), sumInt_mul_left]
  have htri : sumInt H (fun a => sumInt H (fun b => f a b)) =
      sumInt H (fun d => f d d) +
      2 * sumInt H (fun a => sumInt H (fun b => if a < b then f a b else 0)) := by
    have hdiag : sumInt H (fun d => f d d) =
        sumInt H (fun a => sumInt H (fun b => if a = b then f a b else 0)) := by
      apply sumInt_congr; intro a ha
      rw [← sumInt_single H a ha (f a a)]
      apply sumInt_congr; intro b _
      by_cases h : b = a
      · subst h; simp
      · have hne : a ≠ b := Ne.symm h; simp [h, hne]
    have hlow : sumInt H (fun a => sumInt H (fun b => if b < a then f a b else 0)) =
        sumInt H (fun a => sumInt H (fun b => if a < b then f a b else 0)) := by
      rw [sumInt_swap]; apply sumInt_congr; intro a _; apply sumInt_congr; intro b _; rw [hswap]
    have htot : sumInt H (fun a => sumInt H (fun b => f a b)) =
        sumInt H (fun a => sumInt H (fun b => if a = b then f a b else 0)) +
        sumInt H (fun a => sumInt H (fun b => if a < b then f a b else 0)) +
        sumInt H (fun a => sumInt H (fun b => if b < a then f a b else 0)) := by
      rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro a _
      rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro b _
      by_cases h1 : a = b
      · subst h1; simp
      · by_cases h2 : a < b
        · have h3 : ¬ (b < a) := by omega
          simp [h1, h2, h3]
        · have h3 : b < a := by omega
          simp [h1, h2, h3]
    rw [htot, ← hdiag, hlow]; omega
  rw [htri]; dsimp only [H]; omega

private theorem sumInt_nat_cast (n : Nat) (f : Nat → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumInt, sumNat, ih]; push_cast; rfl

private theorem sumInt_rev_q (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f :=
  (sumInt_bij' (fun i => n - 1 - i) (fun i => n - 1 - i)
    (fun i hi => by omega) (fun j hj => by omega)
    (fun j hj => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm

private theorem mul_65536_sqdiff (w : Int) :
    65536 * ((w ^ 2 - 1) ^ 2) = (16 * w) ^ 4 - 512 * ((16 * w) * (16 * w)) + 65536 := by grind

private theorem mul_4_pow17_reduce (K sq0 sumA pow5 u : Int)
    (_hKpos : 0 < K)
    (heq : 65536 * sq0 = 4 * K * (sumA - pow5 + 16384))
    (hp5 : (131072 : Int) ∣ pow5)
    (hsum : sumA + 16384 = 131072 * u) :
    (8 * K) ∣ sq0 := by
  rcases hp5 with ⟨v, hv⟩
  have h1 : 65536 * sq0 = 65536 * (8 * K * (u - v)) := by
    rw [heq, hv]; have hA : sumA - 131072 * v + 16384 = 131072 * (u - v) := by omega
    rw [hA]; grind
  exact ⟨u - v, by omega⟩

private theorem odd_sq_mod8 (q : Int) (hq : q % 2 = 1) : q ^ 2 % 8 = 1 := by
  have ht : q = 2 * (q / 2) + 1 := by omega
  let t := q / 2
  have hq' : q = 2 * t + 1 := ht
  have h1 : q ^ 2 = 4 * (t * (t + 1)) + 1 := by rw [hq']; grind
  have hev : (t * (t + 1)) % 2 = 0 := by
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1
    · have ht2 : t = 2 * (t / 2) := by omega
      rw [ht2, Int.mul_assoc]; omega
    · have ht2 : t + 1 = 2 * ((t + 1) / 2) := by omega
      rw [ht2, Int.mul_comm, Int.mul_assoc]; omega
  rw [h1]; omega

private theorem even_sq_mod8 (t : Int) : (2 * t) ^ 2 % 8 = (4 * t) % 8 := by
  have h1 : (2 * t) ^ 2 = 4 * (t * t) := by grind
  rw [h1]
  have h2 : (t * t - t) % 2 = 0 := by
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1'
    · have ht2 : t = 2 * (t / 2) := by omega
      have : t * t - t = 2 * ((t / 2) * (2 * (t / 2)) - t / 2) := by rw [ht2]; grind
      omega
    · have : t = 2 * (t / 2) + 1 := by omega
      have : t * t - t = 2 * (2 * (t / 2) * (t / 2) + (t / 2)) := by rw [this]; grind
      omega
  omega

private theorem sq_mod4_eq_mod2 (q : Int) : q ^ 2 % 4 = q % 2 := by
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
  · have : q = 2 * (q / 2) := by omega
    have : q ^ 2 = 4 * ((q / 2) * (q / 2)) := by rw [this]; grind
    omega
  · have : q = 2 * (q / 2) + 1 := by omega
    have : q ^ 2 = 4 * ((q / 2) * (q / 2) + (q / 2)) + 1 := by rw [this]; grind
    omega

private theorem int_sum_mod (m : Int) (n : Nat) (f : Nat → Int) :
    sumInt n f % m = sumInt n (fun i => f i % m) % m := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih]; symm; rw [Int.add_emod, Int.emod_emod]

private theorem xor_mod_two_pow_g (r x y : Nat) : (x ^^^ y) % 2 ^ r = (x % 2 ^ r) ^^^ (y % 2 ^ r) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < r
  · simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.testBit_xor]
  · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and, Nat.testBit_xor]; rfl

private theorem xor_right_comm_g (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

-- ============================================================================
-- SECTION 1: WIENER-KHINCHIN REDUCTION & OFF-DIAGONAL / DIAGONAL COLLAPSE
-- ============================================================================

/-- Exact equality: `auto2D (k - 2) (Fmode k 0 0 1 0) ap aq = I_val k ap aq`! -/
private theorem auto2D_00_10_eq_I_val (k ap aq : Nat) :
    auto2D (k - 2) (Fmode k 0 0 1 0) ap aq = I_val k ap aq := by
  unfold auto2D I_val
  apply sumInt_congr; intro u _; apply sumInt_congr; intro v _
  rw [Fmode_00_10_eq_signBit, Fmode_00_10_eq_signBit, ← signBit_add]

/-- **STEP 1 (Wiener-Khinchin Reduction, ALL `k ≥ 7`)**:
    `(8 * K) ∣ odd_sqdiff_00 k` follows directly from
    `(131072 : Int) ∣ (∑_{ap, aq < R} (I_val k ap aq)^2 + 16384)`! -/
private theorem odd_sqdiff_00_div_8K_of_I_val_sq (k : Nat) (hk : k ≥ 7)
    (hI : (131072 : Int) ∣ (sumInt (2 ^ (k - 2)) (fun ap => sumInt (2 ^ (k - 2)) (fun aq =>
      I_val k ap aq ^ 2)) + 16384)) :
    (8 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_00 k := by
  let r := k - 2; let R := 2 ^ r; let K : Int := (2 : Int) ^ (2 * k - 6)
  have hKpos : (0 : Int) < K := by
    have hcast : K = ((2 ^ (2 * k - 6) : Nat) : Int) := by dsimp only [K]; push_cast; rfl
    rw [hcast]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hR2_K : (2 : Int) ^ (2 * r) = 4 * K := by
    dsimp only [r, K]; have h4 : (4 : Int) = 2 ^ 2 := rfl
    rw [h4, ← Int.pow_add]; congr 1; omega
  have hR_int : ((R : Nat) : Int) * ((R : Nat) : Int) = 4 * K := by
    dsimp only [R]; push_cast; rw [← Int.pow_add, ← Nat.two_mul]; exact hR2_K
  have h00 := Wmode_00_structure k (by omega)
  dsimp only at h00
  -- Card(isSurvG8 k 0 0 1 0) = K!
  have hcnt : sumInt R (fun bu => sumInt R (fun bv =>
      if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) = K := by
    have hS_iff : ∀ bu bv, isSurvG8 k 0 0 1 0 bu bv ↔ chi r bu (R - 1) = 1 ∧ chi r bv (R - 1) = 1 := by
      intro bu bv; unfold isSurvG8; simp only [chi_zero_right, Int.mul_one, show (0 : Nat) % 2 = 0 by decide]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by decide⟩⟩
    have h4 : 4 * sumInt R (fun bu => sumInt R (fun bv =>
        if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) = (R : Int) * (R : Int) := by
      rw [← sumInt_mul_left]
      have hpt : ∀ bu bv, 4 * (if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0) =
          (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)) := by
        intro bu bv; simp only [hS_iff bu bv]
        rcases signBit_cases (dot2 r bu (R - 1)) with h1 | h1 <;>
        rcases signBit_cases (dot2 r bv (R - 1)) with h2 | h2 <;>
          change (4 * if signBit (dot2 r bu (R - 1)) = 1 ∧ signBit (dot2 r bv (R - 1)) = 1 then (1 : Int) else 0) =
            (1 + signBit (dot2 r bu (R - 1))) * (1 + signBit (dot2 r bv (R - 1))) <;>
          rw [h1, h2] <;> decide
      have hrew : sumInt R (fun bu => 4 * sumInt R (fun bv => if isSurvG8 k 0 0 1 0 bu bv then (1 : Int) else 0)) =
          sumInt R (fun bu => sumInt R (fun bv => (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)))) := by
        apply sumInt_congr; intro bu _; rw [← sumInt_mul_left]; exact sumInt_congr (fun bv _ => hpt bu bv)
      rw [hrew]
      have hfact : sumInt R (fun bu => sumInt R (fun bv => (1 + chi r bu (R - 1)) * (1 + chi r bv (R - 1)))) =
          sumInt R (fun bu => 1 + chi r bu (R - 1)) * sumInt R (fun bv => 1 + chi r bv (R - 1)) := by
        rw [← sumInt_mul_right]; apply sumInt_congr; intro bu _; rw [← sumInt_mul_left]
      rw [hfact, sumInt_add, sumInt_const, Int.mul_one,
          sumInt_chi_orthog r (R - 1) (by have := Nat.two_pow_pos r; omega)]
      have hne : R - 1 ≠ 0 := by have : 2 ^ 5 ≤ R := Nat.pow_le_pow_right (by decide) (by omega); omega
      simp [hne, R]
    rw [hR_int] at h4; omega
  -- 65536 * odd_sqdiff_00 k = ∑ W^4 - 512 * ∑ W^2 + 65536 * K!
  have h65 : 65536 * odd_sqdiff_00 k =
      sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv ^ 4)) -
      512 * sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv * Wmode k 0 0 1 0 bu bv)) +
      65536 * K := by
    rw [← hcnt]; unfold odd_sqdiff_00
    change 65536 * sumInt R (fun bu => sumInt R (fun bv =>
        if isSurvG8 k 0 0 1 0 bu bv then ((Wmode k 0 0 1 0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = _
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
    apply sumInt_congr; intro bu hbu
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
    apply sumInt_congr; intro bv hbv
    have hs := h00.1 bu bv hbu hbv
    by_cases hS : isSurvG8 k 0 0 1 0 bu bv
    · simp only [hS, ↓reduceIte, Int.mul_one]
      rcases Wmode_00_10_dvd16_all k bu bv (by omega) hbu hbv with ⟨w, hw⟩
      rw [hw, show 16 * w / 16 = w by omega]; exact mul_65536_sqdiff w
    · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; decide
  -- Apply 2D Wiener-Khinchin & 2D Parseval!
  have hWK : sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv ^ 4)) =
      4 * K * sumInt R (fun ap => sumInt R (fun aq => I_val k ap aq ^ 2)) := by
    unfold Wmode; rw [sum_wht2D_fourth_eq_auto2D_sq r (Fmode k 0 0 1 0), hR2_K]
    congr 1; apply sumInt_congr; intro ap _; apply sumInt_congr; intro aq _
    rw [auto2D_00_10_eq_I_val]
  have hP2 : sumInt R (fun bu => sumInt R (fun bv => Wmode k 0 0 1 0 bu bv * Wmode k 0 0 1 0 bu bv)) =
      4 * K * (4 * K) := by
    unfold Wmode; rw [sum_wht2D_sq r (Fmode k 0 0 1 0), hR2_K]
    congr 1
    have h1 : ∀ u v, Fmode k 0 0 1 0 u v * Fmode k 0 0 1 0 u v = 1 := fun u v => by
      rw [Fmode_00_10_eq_signBit]; exact signBit_sq _
    rw [sumInt_congr (fun u _ => sumInt_congr (fun v _ => h1 u v)),
        sumInt_congr (fun _ _ => sumInt_const R 1), sumInt_const, Int.mul_one, hR_int]
  have heq : 65536 * odd_sqdiff_00 k =
      4 * K * (sumInt R (fun ap => sumInt R (fun aq => I_val k ap aq ^ 2)) - (2048 * K) + 16384) := by
    rw [h65, hWK, hP2]; grind
  have hp5 : (131072 : Int) ∣ (2048 * K) := by
    dsimp only [K]; refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    have h2048 : (2048 : Int) = 2 ^ 11 := rfl
    have h131 : (131072 : Int) = 2 ^ 17 := rfl
    rw [h2048, h131, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  rcases hI with ⟨u, hu⟩
  exact mul_4_pow17_reduce K (odd_sqdiff_00 k) _ (2048 * K) u hKpos heq hp5 hu

/-- **STEP 2a (Off-Diagonal Cancellation, ALL `k ≥ 7`)**:
    `2^17 ∣ 8 * ∑_{0 ≤ ap < aq < H} (I_val k ap aq)^2`!
    Splits the upper triangle `[0, H)^2` into:
    - Lower triangle `0 ≤ ap < aq < Q2`: ALL `qI(ap, aq)` are EVEN (Family 3 secondary mode!).
    - Upper triangle `Q2 ≤ ap < aq < H`: ALL same-parity `qI(ap, aq)` are ODD; count `= (Q2/2)*(Q2/2 - 1) ≡ 0 (mod 4)`!
    - Rectangle `0 ≤ ap < Q2 ≤ aq < H`: fixed-point-free pairing `(ap, aq) ↔ (aq ^^^ (H-1), ap ^^^ (H-1))`
      has EXACTLY 1 odd and 1 even per pair; pair count `= Q2^2 / 4 ≡ 0 (mod 4)`! -/
private theorem offdiag_I_val_sq_div_2p17 (k : Nat) (hk : k ≥ 7) :
    let H := 2 ^ (k - 3)
    (131072 : Int) ∣
      (8 * sumInt H (fun ap => sumInt H (fun aq => if ap < aq then I_val k ap aq ^ 2 else 0))) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let q := k - 4; let Q2 := 2 ^ q
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ q; rw [show m = q + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hQ2_4 : 4 ∣ Q2 := ⟨2 ^ (k - 6), by
    show 2 ^ q = 4 * 2 ^ (k - 6); rw [show q = (k - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hkm : k - 1 - 2 = m := by omega
  have ih1 := indHyp_all (k - 1) (by omega)
  -- Every I_val k ap aq (ap, aq < H) is a multiple of 64!
  have hI64 : ∀ ap aq, ap < H → aq < H → (64 : Int) ∣ I_val k ap aq := by
    intro ap aq hap haq
    rw [I_val_eq_Wmode_prev k ap aq (by omega) hap haq]
    split
    · rcases ih1.1 ap aq 0 (ap % 2) 0 0 (by rw [hkm]; exact hap) (by rw [hkm]; exact haq)
        (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨u, hu⟩
      exact ⟨u, by rw [hu]; omega⟩
    · exact ⟨0, by omega⟩
  -- Factor out 8 * 4096 = 32768, leaving 4 ∣ ∑_{ap < aq < H} ((I_val k ap aq / 64) % 2)!
  let bit_odd (ap aq : Nat) : Int := (I_val k ap aq / 64) % 2
  have h32768 : 8 * sumInt H (fun ap => sumInt H (fun aq => if ap < aq then I_val k ap aq ^ 2 else 0)) =
      32768 * sumInt H (fun ap => sumInt H (fun aq => if ap < aq then (I_val k ap aq / 64) ^ 2 else 0)) := by
    rw [← sumInt_mul_left, ← sumInt_mul_left]; apply sumInt_congr; intro ap hap
    rw [← sumInt_mul_left, ← sumInt_mul_left]; apply sumInt_congr; intro aq haq
    by_cases hlt : ap < aq
    · simp only [hlt, ↓reduceIte]
      rcases hI64 ap aq hap haq with ⟨u, hu⟩
      rw [hu, show 64 * u / 64 = u by omega]; grind
    · simp only [hlt, ↓reduceIte]; decide
  rw [h32768]
  suffices h4 : (4 : Int) ∣ sumInt H (fun ap => sumInt H (fun aq => if ap < aq then bit_odd ap aq else 0)) by
    have hmod : sumInt H (fun ap => sumInt H (fun aq => if ap < aq then (I_val k ap aq / 64) ^ 2 else 0)) % 4 =
        sumInt H (fun ap => sumInt H (fun aq => if ap < aq then bit_odd ap aq else 0)) % 4 := by
      rw [int_sum_mod 4, int_sum_mod 4 H (fun ap => sumInt H (fun aq => if ap < aq then bit_odd ap aq else 0))]
      congr 1; apply sumInt_congr; intro ap _
      rw [int_sum_mod 4, int_sum_mod 4 H (fun aq => if ap < aq then bit_odd ap aq else 0)]
      congr 1; apply sumInt_congr; intro aq _
      by_cases hlt : ap < aq
      · simp only [hlt, ↓reduceIte]; dsimp only [bit_odd]
        rw [sq_mod4_eq_mod2]; omega
      · simp only [hlt, ↓reduceIte]
    rcases h4 with ⟨u4, hu4⟩
    have hdiv4 : sumInt H (fun ap => sumInt H (fun aq => if ap < aq then (I_val k ap aq / 64) ^ 2 else 0)) % 4 = 0 := by
      rw [hmod, hu4]; omega
    rcases Int.dvd_of_emod_eq_zero hdiv4 with ⟨w, hw⟩
    exact ⟨w, by rw [hw]; omega⟩
  -- Helper: Family-3 dom at k - 1 for non-corner same-parity (ap, aq) in [0, Q2)^2 is 1 - ap % 2!
  have hlo_zero : ∀ ap aq, ap < Q2 → aq < Q2 → ap < aq → bit_odd ap aq = 0 := by
    intro ap aq hap haq hlt
    dsimp only [bit_odd]
    rw [I_val_eq_Wmode_prev k ap aq (by omega) (by omega) (by omega)]
    by_cases hpar : ap % 2 = aq % 2
    · simp only [hpar, ↓reduceIte]
      have hQ1_odd : (Q2 - 1) % 2 = 1 := by rcases hQ2_4 with ⟨c, hc⟩; omega
      have hnc : ¬ ((ap = 0 ∨ ap = Q2 - 1) ∧ (aq = 0 ∨ aq = Q2 - 1)) := by omega
      have hf3 := (indHyp_and_moments_all (k - 1) (by omega)).1
      -- Actually prove 32 ∣ Wmode (k-1) ap aq 0 (ap%2) 0 0 via family3_step_core!
      -- Wait: even faster — use family3_step's dom = 1 - ap%2? We know dom from HasDom!
      -- Wait: for (ap, aq) < Q2 with ap % 2 = aq % 2 and non-corner, check f3 at k-1 directly:
      have hW32 : (32 : Int) ∣ Wmode (k - 1) ap aq 0 (ap % 2) 0 0 := by
        have hnc_m : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 1 - 2) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 1 - 2) - 1)) := by
          rw [hkm]; omega
        -- Recall MasterInduction proved HasDom (k-1) ap aq (1 - ap%2) for ALL Family-3 pairs!
        -- Wait: indHyp_all gives ∃ dom, HasDom, so we just show dom = 1 - ap%2 by calling family3_step?
        -- Even simpler: apply Wmode_f3_dom_eq_one_sub! Wait — check via family3_step directly!
        have hpar' : ap % 2 = aq % 2 := hpar
        by_cases hk7 : k = 7
        · subst hk7
          have ⟨hW0, hW1, hW2, hodd⟩ := Wmode_k5_f3_base ap aq hap haq hnc hpar'
          have hI64' : (64 : Int) ∣ I_val 6 ap aq := by
            rw [I_val_eq_Wmode_prev 6 ap aq (by decide) hap haq]; simp only [hpar', ↓reduceIte]
            rcases hW0 with ⟨u, hu⟩; exact ⟨u, by rw [← hpar', show 6 - 1 = 5 by rfl, hu]; omega⟩
          have hf := (family3_step 6 ap aq (by decide) hap haq hnc hpar' hI64' hW1 hW2 hodd).2.1.2
            0 (ap % 2) 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
          have hS0 : isSurvG8 6 ap aq 0 (ap % 2) 0 0 := by
            unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul, ← hpar']
            rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
          have hne_d : ¬ ((0 + ap % 2) % 2 = 1 - ap % 2) := by omega
          simp only [hS0, and_true, hne_d, ↓reduceIte] at hf; exact hf
        · have ih2 := indHyp_all (k - 2) (by omega)
          have hnc_q : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 1 - 3) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 1 - 3) - 1)) := by
            rw [show k - 1 - 3 = q by omega]; exact hnc
          have ⟨hI64', hW1, hW2, hodd⟩ := f3_prev_from_indHyp (k - 1) ap aq (by omega)
            (by rw [show k - 1 - 3 = q by omega]; exact hap) (by rw [show k - 1 - 3 = q by omega]; exact haq)
            hnc_q hpar' ih2
          have hf := (family3_step (k - 1) ap aq (by omega)
            (by rw [show k - 1 - 3 = q by omega]; exact hap) (by rw [show k - 1 - 3 = q by omega]; exact haq)
            hnc_q hpar' hI64' hW1 hW2 hodd).2.1.2
            0 (ap % 2) 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
          have hS0 : isSurvG8 (k - 1) ap aq 0 (ap % 2) 0 0 := by
            unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul, ← hpar']
            rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
          have hne_d : ¬ ((0 + ap % 2) % 2 = 1 - ap % 2) := by omega
          simp only [hS0, and_true, hne_d, ↓reduceIte] at hf; exact hf
      rcases hW32 with ⟨u, hu⟩; rw [← hpar, hu]; omega
    · simp only [hpar, ↓reduceIte]; decide
  -- Upper triangle Q2 ≤ ap < aq < H: bit_odd ap aq = if ap % 2 = aq % 2 then 1 else 0!
  have hhi_val : ∀ ap aq, Q2 ≤ ap → ap < aq → aq < H →
      bit_odd ap aq = if ap % 2 = aq % 2 then 1 else 0 := by
    intro ap aq hap hlt haq
    dsimp only [bit_odd]
    rw [I_val_eq_Wmode_prev k ap aq (by omega) (by omega) (by omega)]
    by_cases hpar : ap % 2 = aq % 2
    · simp only [hpar, ↓reduceIte]
      let a' := ap ^^^ (H - 1); let b' := aq ^^^ (H - 1)
      have ha'_eq : a' = H - 1 - ap := xor_pow_sub_one_eq_sub (by omega)
      have hb'_eq : b' = H - 1 - aq := xor_pow_sub_one_eq_sub (by omega)
      have ha'_lt : a' < Q2 := by omega
      have hb'_lt : b' < Q2 := by omega
      have hba : b' < a' := by omega
      have hpar' : b' % 2 = a' % 2 := by omega
      have hcomp := Wmode_comp_both (k - 1) a' b' 0 (ap % 2) 0 0 (by omega)
        (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide)
      dsimp only at hcomp; rw [hkm, xor_cancel_right, xor_cancel_right] at hcomp
      rw [← hpar, hcomp]
      have hQ1_odd : (Q2 - 1) % 2 = 1 := by rcases hQ2_4 with ⟨c, hc⟩; omega
      have hnc' : ¬ ((a' = 0 ∨ a' = Q2 - 1) ∧ (b' = 0 ∨ b' = Q2 - 1)) := by omega
      have hdom' : HasDom (k - 1) a' b' (1 - a' % 2) := by
        by_cases hk7 : k = 7
        · subst hk7
          have ⟨hW0, hW1, hW2, hodd⟩ := Wmode_k5_f3_base a' b' ha'_lt hb'_lt hnc' hpar'.symm
          have hI64' : (64 : Int) ∣ I_val 6 a' b' := by
            rw [I_val_eq_Wmode_prev 6 a' b' (by decide) ha'_lt hb'_lt]; simp only [hpar'.symm, ↓reduceIte]
            rcases hW0 with ⟨u, hu⟩; exact ⟨u, by rw [hpar', show 6 - 1 = 5 by rfl, hu]; omega⟩
          exact (family3_step 6 a' b' (by decide) ha'_lt hb'_lt hnc' hpar'.symm hI64' hW1 hW2 hodd).2.1
        · have ih2 := indHyp_all (k - 2) (by omega)
          have hnc_q : ¬ ((a' = 0 ∨ a' = 2 ^ (k - 1 - 3) - 1) ∧ (b' = 0 ∨ b' = 2 ^ (k - 1 - 3) - 1)) := by
            rw [show k - 1 - 3 = q by omega]; exact hnc'
          have ⟨hI64', hW1, hW2, hodd⟩ := f3_prev_from_indHyp (k - 1) a' b' (by omega)
            (by rw [show k - 1 - 3 = q by omega]; exact ha'_lt) (by rw [show k - 1 - 3 = q by omega]; exact hb'_lt)
            hnc_q hpar'.symm ih2
          exact (family3_step (k - 1) a' b' (by omega)
            (by rw [show k - 1 - 3 = q by omega]; exact ha'_lt) (by rw [show k - 1 - 3 = q by omega]; exact hb'_lt)
            hnc_q hpar'.symm hI64' hW1 hW2 hodd).2.1
      have hS11 : isSurvG8 (k - 1) a' b' 0 (ap % 2) 1 1 := by
        unfold isSurvG8; rw [hkm]; dsimp only
        rw [chi_one_left m (H - 1) (by omega), chi_one_left m a' (by omega), chi_one_left m b' (by omega)]
        have hH1_o : (H - 1) % 2 = 1 := by omega
        have hap_a' : (ap % 2 + a' % 2) % 2 = 1 := by omega
        have hap_b' : (ap % 2 + b' % 2) % 2 = 1 := by omega
        rw [hH1_o, ← signBit_mod2 (ap % 2 + b' % 2), ← signBit_mod2 (ap % 2 + a' % 2), hap_a', hap_b', hpar']
        exact ⟨rfl, rfl, by simpa [signBit] using signBit_sq (a' % 2)⟩
      have hd11 := hdom'.2 0 (ap % 2) 1 1 (by decide) (by omega) (by rw [hkm]; omega) (by rw [hkm]; omega)
      have hdom_m : (0 + ap % 2) % 2 = 1 - a' % 2 := by omega
      simp only [hdom_m, hS11, and_self, ↓reduceIte] at hd11
      rcases ih1.1 a' b' 0 (ap % 2) 1 1 (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide) (by omega)
        (by rw [hkm]; omega) (by rw [hkm]; omega) with ⟨u, hu⟩
      have h01 : 0 ^^^ 1 = 1 := rfl; rw [h01]; rw [hu] at hd11 ⊢
      rcases signBit_cases _ with hs | hs <;> rw [hs] <;> omega
    · simp only [hpar, ↓reduceIte]; decide
  -- Rectangle 0 ≤ ap < Q2 ≤ aq < H: pairing (ap, aq) ↔ (aq ^^^ (H-1), ap ^^^ (H-1)) has sum = 1 when same parity!
  have hrect_pair : ∀ ap aq, ap < Q2 → Q2 ≤ aq → aq < H →
      bit_odd ap aq + bit_odd (aq ^^^ (H - 1)) (ap ^^^ (H - 1)) =
      if ap % 2 = aq % 2 then 1 else 0 := by
    intro ap aq hap haq_lo haq_hi
    let a' := aq ^^^ (H - 1); let b' := ap ^^^ (H - 1)
    have ha'_eq : a' = H - 1 - aq := xor_pow_sub_one_eq_sub (by omega)
    have hb'_eq : b' = H - 1 - ap := xor_pow_sub_one_eq_sub (by omega)
    have hpar_eq : (a' % 2 = b' % 2) ↔ (ap % 2 = aq % 2) := by omega
    dsimp only [bit_odd]
    rw [I_val_eq_Wmode_prev k ap aq (by omega) (by omega) (by omega),
        I_val_eq_Wmode_prev k a' b' (by omega) (by omega) (by omega)]
    by_cases hpar : ap % 2 = aq % 2
    · have hpar' : a' % 2 = b' % 2 := hpar_eq.mpr hpar
      simp only [hpar, hpar', ↓reduceIte]
      have hcomp := Wmode_comp_both (k - 1) aq ap 0 (a' % 2) 0 0 (by omega)
        (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide)
      dsimp only at hcomp; rw [hkm, Wmode_swap (k - 1) ap aq 0 (a' % 2) (0 ^^^ 1) (0 ^^^ 1)] at hcomp
      rw [← hpar, ← hpar']
      dsimp only [a', b', H] at hcomp ⊢
      rw [hcomp]
      have h01 : 0 ^^^ 1 = 1 := rfl; rw [h01]
      have ha'_par : (aq ^^^ 2 ^ m - 1) % 2 = 1 - ap % 2 := by dsimp only [a', H] at ha'_eq; omega
      rw [ha'_par]
      have hnc : ¬ ((ap = 0 ∨ ap = 2 ^ (k - 1 - 2) - 1) ∧ (aq = 0 ∨ aq = 2 ^ (k - 1 - 2) - 1)) := by
        rw [hkm]; omega
      rcases ih1.2.1 ap aq (by rw [hkm]; omega) (by rw [hkm]; omega) hnc with ⟨dom, hdom_lt, hdom⟩
      have hS00 : isSurvG8 (k - 1) ap aq 0 (ap % 2) 0 0 := by
        unfold isSurvG8; simp only [chi_zero_left, Nat.zero_mul, ← hpar]
        rcases (by omega : ap % 2 = 0 ∨ ap % 2 = 1) with h | h <;> rw [h] <;> decide
      have hS11 : isSurvG8 (k - 1) ap aq 0 (1 - ap % 2) 1 1 := by
        unfold isSurvG8; rw [hkm]; dsimp only
        rw [chi_one_left m (H - 1) (by omega), chi_one_left m ap (by omega), chi_one_left m aq (by omega)]
        have hH1_o : (H - 1) % 2 = 1 := by omega
        have h1 : (1 - ap % 2 + aq % 2) % 2 = 1 := by omega
        have h2 : (1 - ap % 2 + ap % 2) % 2 = 1 := by omega
        rw [hH1_o, ← signBit_mod2 (1 - ap % 2 + aq % 2), ← signBit_mod2 (1 - ap % 2 + ap % 2), h1, h2, ← hpar]
        exact ⟨rfl, rfl, by simpa [signBit] using signBit_sq (ap % 2)⟩
      have hd0 := hdom 0 (ap % 2) 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hd1 := hdom 0 (1 - ap % 2) 1 1 (by decide) (by omega) (by rw [hkm]; omega) (by rw [hkm]; omega)
      rcases ih1.1 ap aq 0 (ap % 2) 0 0 (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide) (by omega)
        (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨u0, hu0⟩
      rcases ih1.1 ap aq 0 (1 - ap % 2) 1 1 (by rw [hkm]; omega) (by rw [hkm]; omega) (by decide) (by omega)
        (by rw [hkm]; omega) (by rw [hkm]; omega) with ⟨u1, hu1⟩
      rw [hu0] at hd0 ⊢; rw [hu1] at hd1 ⊢
      by_cases hdm : ap % 2 = dom
      · simp only [show (0 + ap % 2) % 2 = dom by omega, show ¬ ((0 + (1 - ap % 2)) % 2 = dom) by omega,
          hS00, hS11, and_self, false_and, ↓reduceIte] at hd0 hd1
        rcases hd1 with ⟨v1, hv1⟩
        rcases signBit_cases _ with hs | hs <;> rw [hs] <;> omega
      · simp only [show ¬ ((0 + ap % 2) % 2 = dom) by omega, show (0 + (1 - ap % 2)) % 2 = dom by omega,
          hS00, hS11, and_self, false_and, ↓reduceIte] at hd0 hd1
        rcases hd0 with ⟨v0, hv0⟩
        rcases signBit_cases _ with hs | hs <;> rw [hs] <;> omega
    · have hpar' : ¬ (a' % 2 = b' % 2) := fun hc => hpar (hpar_eq.mp hc)
      simp only [hpar, hpar', ↓reduceIte]; decide
  -- Split ∑_{ap < H} ∑_{aq < H} (if ap < aq then bit_odd ap aq else 0) into the 3 regions!
  rw [hH2Q, sumInt_double, sumInt_add]
  have hsplit_inner : ∀ ap, ap < 2 * Q2 →
      sumInt (2 * Q2) (fun aq => if ap < aq then bit_odd ap aq else 0) =
      sumInt Q2 (fun aq => if ap < aq then bit_odd ap aq else 0) +
      sumInt Q2 (fun aq => if ap < Q2 + aq then bit_odd ap (Q2 + aq) else 0) :=
    fun _ _ => by rw [sumInt_double, sumInt_add]
  rw [sumInt_congr (fun ap hap => hsplit_inner ap (by omega)),
      sumInt_congr (fun ap hap => hsplit_inner (Q2 + ap) (by omega)),
      sumInt_add, sumInt_add]
  -- Region 1 (ap < Q2, aq < Q2): 0!
  have hR1 : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap < aq then bit_odd ap aq else 0)) = 0 := by
    have h1 : ∀ ap, ap < Q2 → sumInt Q2 (fun aq => if ap < aq then bit_odd ap aq else 0) = 0 := fun ap hap => by
      have h0 : sumInt Q2 (fun aq => if ap < aq then bit_odd ap aq else 0) = sumInt Q2 (fun _ => (0 : Int)) :=
        sumInt_congr (fun aq haq => by
          by_cases hlt : ap < aq
          · simp [hlt, hlo_zero ap aq hap haq hlt]
          · simp [hlt])
      rw [h0, sumInt_const]; exact Int.mul_zero _
    rw [sumInt_congr h1, sumInt_const]; exact Int.mul_zero _
  -- Region 3 (Q2 + ap, aq < Q2): 0 (since Q2 + ap ≥ Q2 > aq)!
  have hR3 : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if Q2 + ap < aq then bit_odd (Q2 + ap) aq else 0)) = 0 := by
    have h1 : ∀ ap, ap < Q2 → sumInt Q2 (fun aq => if Q2 + ap < aq then bit_odd (Q2 + ap) aq else 0) = 0 := fun ap _ => by
      have h0 : sumInt Q2 (fun aq => if Q2 + ap < aq then bit_odd (Q2 + ap) aq else 0) = sumInt Q2 (fun _ => (0 : Int)) :=
        sumInt_congr (fun aq haq => by simp [show ¬ (Q2 + ap < aq) by omega])
      rw [h0, sumInt_const]; exact Int.mul_zero _
    rw [sumInt_congr h1, sumInt_const]; exact Int.mul_zero _
  -- Region 2 (ap < Q2, Q2 + aq): 2 * R2 = ∑_{ap < Q2} ∑_{aq < Q2} (if ap%2 = (Q2+aq)%2 then 1 else 0) = Q2^2 / 2!
  have hR2 : (4 : Int) ∣ sumInt Q2 (fun ap => sumInt Q2 (fun aq =>
      if ap < Q2 + aq then bit_odd ap (Q2 + aq) else 0)) := by
    let R2 := sumInt Q2 (fun ap => sumInt Q2 (fun aq => bit_odd ap (Q2 + aq)))
    have hR2_eq : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap < Q2 + aq then bit_odd ap (Q2 + aq) else 0)) = R2 :=
      sumInt_congr (fun ap hap => sumInt_congr (fun aq _ => by simp [show ap < Q2 + aq by omega]))
    have hR2_swap : R2 = sumInt Q2 (fun ap => sumInt Q2 (fun aq => bit_odd ((Q2 + aq) ^^^ (H - 1)) (ap ^^^ (H - 1)))) := by
      dsimp only [R2]
      rw [sumInt_swap, ← sumInt_rev_q Q2]
      apply sumInt_congr; intro ap hap
      rw [← sumInt_rev_q Q2]
      apply sumInt_congr; intro aq haq
      rw [xor_pow_sub_one_eq_sub (by omega : Q2 + aq < H), xor_pow_sub_one_eq_sub (by omega : ap < H),
          show H - 1 - (Q2 + aq) = Q2 - 1 - aq by omega, show H - 1 - ap = Q2 + (Q2 - 1 - ap) by omega]
    have h2R2 : 2 * R2 = sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap % 2 = (Q2 + aq) % 2 then (1 : Int) else 0)) := by
      have h1 : R2 + R2 = sumInt Q2 (fun ap => sumInt Q2 (fun aq =>
          bit_odd ap (Q2 + aq) + bit_odd ((Q2 + aq) ^^^ (H - 1)) (ap ^^^ (H - 1)))) := by
        conv => lhs; arg 2; rw [hR2_swap]
        dsimp only [R2]; rw [← sumInt_add]; apply sumInt_congr; intro ap _; rw [← sumInt_add]
      rw [show 2 * R2 = R2 + R2 by omega, h1]
      exact sumInt_congr (fun ap hap => sumInt_congr (fun aq haq => hrect_pair ap (Q2 + aq) hap (by omega) (by omega)))
    have hcnt_par : ∀ a, sumInt Q2 (fun aq => if a % 2 = (Q2 + aq) % 2 then (1 : Int) else 0) = (Q2 / 2 : Int) := by
      intro a
      rcases hQ2_4 with ⟨c, hc⟩
      have h2c : Q2 = 2 * (2 * c) := by omega
      have h2sum : ∀ n, sumInt (2 * n) (fun aq => if a % 2 = (Q2 + aq) % 2 then (1 : Int) else 0) = (n : Int) := by
        intro n; induction n with
        | zero => rfl
        | succ t ih =>
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, sumInt, sumInt, ih]
          have hQ2e : Q2 % 2 = 0 := by omega
          rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
            simp only [ha, show (Q2 + (2 * t + 1)) % 2 = 1 by omega, show (Q2 + 2 * t) % 2 = 0 by omega,
              show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] <;> omega
      conv => lhs; arg 1; rw [h2c]
      rw [h2sum (2 * c)]; omega
    rw [sumInt_congr (fun ap _ => hcnt_par ap), sumInt_const] at h2R2
    rcases hQ2_4 with ⟨c, hc⟩
    have hdiv : ((4 * c : Nat) : Int) / 2 = 2 * (c : Int) := by omega
    rw [hc, hdiv] at h2R2
    have hmul : ((4 * c : Nat) : Int) * (2 * (c : Int)) = 8 * ((c : Int) * (c : Int)) := by
      push_cast
      calc (4 : Int) * c * (2 * c) = 4 * 2 * (c * c) := by ac_rfl
        _ = 8 * (c * c) := rfl
    rw [hmul] at h2R2
    rw [hR2_eq]; exact ⟨(c : Int) * (c : Int), by omega⟩
  -- Region 4 (Q2 + ap < Q2 + aq): count same-parity pairs in [0, Q2) = (Q2/2)*(Q2/2 - 1), divisible by 4!
  have hR4 : (4 : Int) ∣ sumInt Q2 (fun ap => sumInt Q2 (fun aq =>
      if Q2 + ap < Q2 + aq then bit_odd (Q2 + ap) (Q2 + aq) else 0)) := by
    have heq : sumInt Q2 (fun ap => sumInt Q2 (fun aq =>
        if Q2 + ap < Q2 + aq then bit_odd (Q2 + ap) (Q2 + aq) else 0)) =
        sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap < aq ∧ ap % 2 = aq % 2 then (1 : Int) else 0)) := by
      apply sumInt_congr; intro ap hap; apply sumInt_congr; intro aq haq
      by_cases hlt : ap < aq
      · have hlt' : Q2 + ap < Q2 + aq := by omega
        simp only [hlt', hlt, true_and, ↓reduceIte]
        rw [hhi_val (Q2 + ap) (Q2 + aq) (by omega) hlt' (by omega)]
        rcases hQ2_4 with ⟨c, hc⟩
        by_cases hp : ap % 2 = aq % 2 <;> simp [hp, show ((Q2 + ap) % 2 = (Q2 + aq) % 2) ↔ (ap % 2 = aq % 2) by omega]
      · simp [hlt, show ¬ (Q2 + ap < Q2 + aq) by omega]
    rw [heq]
    -- Double-count: 2 * ∑_{ap < aq, same par} 1 + ∑_{ap = aq} 1 = ∑_{ap, aq, same par} 1 = Q2^2 / 2!
    let S4 := sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap < aq ∧ ap % 2 = aq % 2 then (1 : Int) else 0))
    have hlow4 : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if aq < ap ∧ ap % 2 = aq % 2 then (1 : Int) else 0)) = S4 := by
      dsimp only [S4]; rw [sumInt_swap]
      apply sumInt_congr; intro ap _; apply sumInt_congr; intro aq _
      by_cases h1 : ap < aq <;> by_cases h2 : ap % 2 = aq % 2 <;>
        simp [h1, h2, show (aq % 2 = ap % 2) ↔ (ap % 2 = aq % 2) by omega]
    have hdiag4 : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap = aq ∧ ap % 2 = aq % 2 then (1 : Int) else 0)) = (Q2 : Int) := by
      have h1 : ∀ ap, ap < Q2 → sumInt Q2 (fun aq => if ap = aq ∧ ap % 2 = aq % 2 then (1 : Int) else 0) = 1 := fun ap hap => by
        conv => rhs; rw [← sumInt_single Q2 ap hap 1]
        apply sumInt_congr; intro aq _
        by_cases h : aq = ap
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [sumInt_congr h1, sumInt_const]; omega
    have htot4 : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap % 2 = aq % 2 then (1 : Int) else 0)) = 2 * S4 + (Q2 : Int) := by
      have hsp : sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap % 2 = aq % 2 then (1 : Int) else 0)) =
          sumInt Q2 (fun ap => sumInt Q2 (fun aq => if ap = aq ∧ ap % 2 = aq % 2 then (1 : Int) else 0)) +
          S4 + sumInt Q2 (fun ap => sumInt Q2 (fun aq => if aq < ap ∧ ap % 2 = aq % 2 then (1 : Int) else 0)) := by
        dsimp only [S4]; rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro ap _
        rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro aq _
        by_cases hp : ap % 2 = aq % 2
        · by_cases h1 : ap = aq
          · subst h1; simp
          · by_cases h2 : ap < aq
            · simp [hp, h1, h2, show ¬ (aq < ap) by omega]
            · simp [hp, h1, h2, show aq < ap by omega]
        · simp [hp]
      rw [hsp, hdiag4, hlow4]; omega
    have hcnt4 : ∀ a, sumInt Q2 (fun aq => if a % 2 = aq % 2 then (1 : Int) else 0) = (Q2 / 2 : Int) := by
      intro a; rcases hQ2_4 with ⟨c, hc⟩
      have h2sum : ∀ n, sumInt (2 * n) (fun aq => if a % 2 = aq % 2 then (1 : Int) else 0) = (n : Int) := by
        intro n; induction n with
        | zero => rfl
        | succ t ih =>
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, sumInt, sumInt, ih]
          rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
            simp only [ha, show (2 * t + 1) % 2 = 1 by omega, show (2 * t) % 2 = 0 by omega,
              show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] <;> omega
      rw [show Q2 = 2 * (2 * c) by omega, h2sum (2 * c)]; omega
    rw [sumInt_congr (fun ap _ => hcnt4 ap), sumInt_const] at htot4
    rcases hQ2_4 with ⟨c, hc⟩
    have hc2 : 2 ∣ c := by
      have : Q2 = 8 * 2 ^ (k - 7) := by
        show 2 ^ q = 8 * 2 ^ (k - 7); rw [show q = (k - 7) + 3 by omega, Nat.pow_add, Nat.mul_comm]
      omega
    rcases hc2 with ⟨e, he⟩
    have hQ8e : Q2 = 8 * e := by omega
    rw [hQ8e] at htot4
    have hdiv : ((8 * e : Nat) : Int) / 2 = 4 * (e : Int) := by omega
    rw [hdiv] at htot4
    have hmul : ((8 * e : Nat) : Int) * (4 * (e : Int)) = 32 * ((e : Int) * (e : Int)) := by
      push_cast
      calc (8 : Int) * e * (4 * e) = 8 * 4 * (e * e) := by ac_rfl
        _ = 32 * (e * e) := rfl
    rw [hmul] at htot4
    change (4 : Int) ∣ S4
    exact ⟨4 * ((e : Int) * (e : Int)) - (e : Int), by push_cast at htot4; omega⟩
  rw [hR1, hR3, Int.zero_add, Int.zero_add]
  exact Int.dvd_add hR2 hR4

/-- **STEP 2b (Diagonal Reduction, ALL `k ≥ 7`)**:
    `2^17 ∣ (4 * ∑_{d < H} (I_val k d d)^2 + 2^14)` follows directly from
    `256 ∣ ∑_{d = 0}^{Q2 - 2} I_val k d d`! -/
private theorem diag_I_val_sq_of_sum_256 (k : Nat) (hk : k ≥ 7)
    (h256 : (256 : Int) ∣ sumInt (2 ^ (k - 4) - 1) (fun d => I_val k d d)) :
    let H := 2 ^ (k - 3)
    (131072 : Int) ∣ (4 * sumInt H (fun d => I_val k d d ^ 2) + 16384) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let q := k - 4; let Q2 := 2 ^ q
  have hH_eq : 2 ^ (k - 3) = H := rfl
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ q; rw [show m = q + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hQ2_8 : 8 ∣ Q2 := ⟨2 ^ (k - 7), by
    show 2 ^ q = 8 * 2 ^ (k - 7); rw [show q = (k - 7) + 3 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hQ2ge8 : Q2 ≥ 8 := by have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega); exact this
  have hkm : k - 1 - 2 = m := by omega
  have ih1 := indHyp_all (k - 1) (by omega)
  have hI64 : ∀ d, d < H → (64 : Int) ∣ I_val k d d := by
    intro d hd
    rw [I_val_eq_Wmode_prev k d d (by omega) hd hd]; simp only [↓reduceIte]
    rcases ih1.1 d d 0 (d % 2) 0 0 (by rw [hkm]; exact hd) (by rw [hkm]; exact hd)
      (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) with ⟨u, hu⟩
    exact ⟨u, by rw [hu]; omega⟩
  -- Exact boundary values: I_val k 0 0 = 2^(2k - 4) (256 ∣ I_val k 0 0), I_val k (H-1) (H-1) = 0, I_val k Q2 Q2 = 0!
  have hI0_256 : (256 : Int) ∣ I_val k 0 0 := by
    rw [I_val_eq_Wmode_prev k 0 0 (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    simp only [↓reduceIte, Nat.zero_mod]
    rw [Wmode_00_other_modes (k - 1) 0 0 0 0 (by omega) (by decide) (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    simp only [and_self, ↓reduceIte, hkm]
    refine ⟨(2 : Int) ^ (2 * k - 12), ?_⟩
    have h4 : (4 : Int) = 2 ^ 2 := rfl; have h256 : (256 : Int) = 2 ^ 8 := rfl
    rw [h4, h256, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have hIH1_0 : I_val k (H - 1) (H - 1) = 0 := by
    rw [I_val_eq_Wmode_prev k (H - 1) (H - 1) (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
    have hH1o : (H - 1) % 2 = 1 := by rcases hQ2_8 with ⟨c, hc⟩; omega
    rw [hH1o]
    have hcomp := Wmode_comp_both (k - 1) 0 0 0 1 0 0 (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (by decide)
    dsimp only at hcomp; rw [hkm, Nat.zero_xor] at hcomp; rw [hcomp]
    rw [show 0 ^^^ 1 = 1 by rfl, Wmode_00_other_modes (k - 1) 0 1 1 1 (by omega) (by decide) (by decide) (by omega)
      (by rw [hkm]; omega) (by rw [hkm]; omega)]
    simp
  have hIQ2_0 : I_val k Q2 Q2 = 0 := by
    rw [I_val_eq_Wmode_prev k Q2 Q2 (by omega) (by omega) (by omega)]; simp only [↓reduceIte]
    have hQ2e : Q2 % 2 = 0 := by rcases hQ2_8 with ⟨c, hc⟩; omega
    rw [hQ2e]
    have hW := (Wmode_HH_exact (k - 1) 0 0 (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    rw [show k - 1 - 3 = q by omega] at hW
    change 4 * Wmode (k - 1) (2 ^ q) (2 ^ q) 0 0 0 0 = 0
    rw [hW]; simp [show (0 : Nat) ≠ 3 by decide]
  -- Factor 4 * 4096 = 16384: suffices 8 ∣ (∑_{d < H} (I_val k d d / 64)^2 + 1)!
  have h16384 : 4 * sumInt H (fun d => I_val k d d ^ 2) + 16384 =
      16384 * (sumInt H (fun d => (I_val k d d / 64) ^ 2) + 1) := by
    rw [Int.mul_add, Int.mul_one]; congr 1
    rw [← sumInt_mul_left, ← sumInt_mul_left]; apply sumInt_congr; intro d hd
    rcases hI64 d hd with ⟨u, hu⟩; rw [hu, show 64 * u / 64 = u by omega]; grind
  rw [h16384]
  suffices h8 : (sumInt H (fun d => (I_val k d d / 64) ^ 2) + 1) % 8 = 0 by
    rcases Int.dvd_of_emod_eq_zero h8 with ⟨w, hw⟩; exact ⟨w, by rw [hw]; omega⟩
  -- Pointwise mod 8 evaluation of (I_val k d d / 64)^2!
  have hpt8 : ∀ d, d < H →
      (I_val k d d / 64) ^ 2 % 8 =
      if d ≤ Q2 - 2 then (4 * (I_val k d d / 128)) % 8
      else if d = Q2 ∨ d = H - 1 then 0 else 1 := by
    intro d hd
    by_cases h0 : d = 0
    · subst h0
      simp only [show 0 ≤ Q2 - 2 by omega, ↓reduceIte]
      rcases hI0_256 with ⟨u, hu⟩; rw [hu]
      have h1 : 256 * u / 64 = 2 * (2 * u) := by omega
      have h2 : 256 * u / 128 = 2 * u := by omega
      rw [h1, h2, even_sq_mod8]
    · by_cases hH1 : d = H - 1
      · subst hH1
        simp only [show ¬ (H - 1 ≤ Q2 - 2) by omega, or_true, ↓reduceIte, hIH1_0]; decide
      · have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ H - 2 := by omega
        have hpar := diag_I_val_div64_mod2 k d hk hd1 hd2
        dsimp only at hpar; rw [hQ_eq] at hpar
        by_cases hle : d ≤ Q2 - 2
        · simp only [hle, true_or, ↓reduceIte] at hpar ⊢
          rcases hI64 d hd with ⟨u, hu⟩; rw [hu, show 64 * u / 64 = u by omega] at hpar ⊢
          have hu2 : u = 2 * (u / 2) := by omega
          have hdiv128 : 64 * u / 128 = u / 2 := by omega
          rw [hdiv128]; conv => lhs; rw [hu2]
          exact even_sq_mod8 (u / 2)
        · by_cases hQ : d = Q2
          · subst hQ; simp only [show ¬ (Q2 ≤ Q2 - 2) by omega, true_or, ↓reduceIte, hIQ2_0]; decide
          · simp only [hle, hQ, hH1, or_self, ↓reduceIte] at hpar ⊢
            exact odd_sq_mod8 _ hpar
  rw [Int.add_emod, int_sum_mod 8, sumInt_congr hpt8]
  -- Split ∑_{d < H} into [0, Q2 - 1) + [Q2 - 1, H)!
  have hsplit_sum : sumInt H (fun d => if d ≤ Q2 - 2 then (4 * (I_val k d d / 128)) % 8
      else if d = Q2 ∨ d = H - 1 then 0 else 1) =
      sumInt (Q2 - 1) (fun d => (4 * (I_val k d d / 128)) % 8) + ((Q2 : Int) - 1) := by
    have hpart : ∀ n, n ≤ H →
        sumInt n (fun d => if d ≤ Q2 - 2 then (4 * (I_val k d d / 128)) % 8
          else if d = Q2 ∨ d = H - 1 then 0 else 1) =
        if n ≤ Q2 - 1 then sumInt n (fun d => (4 * (I_val k d d / 128)) % 8)
        else sumInt (Q2 - 1) (fun d => (4 * (I_val k d d / 128)) % 8) +
          (if n ≤ Q2 then (n : Int) - (Q2 - 1 : Nat)
           else if n ≤ H - 1 then (n : Int) - (Q2 : Nat) else (H : Int) - 1 - (Q2 : Nat)) := by
      intro n
      induction n with
      | zero => intro _; simp [sumInt]
      | succ t ih =>
        intro ht; simp only [sumInt]; rw [ih (by omega)]
        by_cases h1 : t ≤ Q2 - 2
        · simp only [h1, show t ≤ Q2 - 1 by omega, show t + 1 ≤ Q2 - 1 by omega, ↓reduceIte]
        · by_cases h2 : t = Q2 - 1
          · subst h2
            simp only [show ¬ (Q2 - 1 ≤ Q2 - 2) by omega, show Q2 - 1 ≤ Q2 - 1 by omega,
              show ¬ (Q2 - 1 + 1 ≤ Q2 - 1) by omega, show Q2 - 1 + 1 ≤ Q2 by omega,
              show ¬ (Q2 - 1 = Q2 ∨ Q2 - 1 = H - 1) by omega, ↓reduceIte]; omega
          · by_cases h3 : t = Q2
            · subst h3
              simp only [show ¬ (Q2 ≤ Q2 - 2) by omega, show ¬ (Q2 ≤ Q2 - 1) by omega,
                show ¬ (Q2 + 1 ≤ Q2 - 1) by omega, show Q2 ≤ Q2 by omega, show ¬ (Q2 + 1 ≤ Q2) by omega,
                show Q2 + 1 ≤ H - 1 by omega, true_or, ↓reduceIte]; omega
            · by_cases h4 : t = H - 1
              · subst h4
                simp only [show ¬ (H - 1 ≤ Q2 - 2) by omega, show ¬ (H - 1 ≤ Q2 - 1) by omega,
                  show ¬ (H - 1 + 1 ≤ Q2 - 1) by omega, show ¬ (H - 1 ≤ Q2) by omega,
                  show ¬ (H - 1 + 1 ≤ Q2) by omega, show H - 1 ≤ H - 1 by omega,
                  show ¬ (H - 1 + 1 ≤ H - 1) by omega, or_true, ↓reduceIte]; omega
              · simp only [show ¬ (t ≤ Q2 - 2) by omega, show ¬ (t ≤ Q2 - 1) by omega,
                  show ¬ (t + 1 ≤ Q2 - 1) by omega, show ¬ (t ≤ Q2) by omega,
                  show ¬ (t + 1 ≤ Q2) by omega, show t ≤ H - 1 by omega,
                  show t + 1 ≤ H - 1 by omega, show ¬ (t = Q2 ∨ t = H - 1) by omega, ↓reduceIte]; omega
    rw [hpart H (Nat.le_refl H)]
    simp only [show ¬ (H ≤ Q2 - 1) by omega, show ¬ (H ≤ Q2) by omega, show ¬ (H ≤ H - 1) by omega, ↓reduceIte]
    omega
  rw [hsplit_sum]
  -- Show 8 ∣ sumInt (Q2 - 1) (fun d => (4 * (I_val k d d / 128)) % 8) from h256!
  have h128_all : ∀ d, d < Q2 - 1 → (128 : Int) ∣ I_val k d d := by
    intro d hd
    by_cases h0 : d = 0
    · subst h0; rcases hI0_256 with ⟨u, hu⟩; exact ⟨2 * u, by omega⟩
    · have hpar := diag_I_val_div64_mod2 k d hk (by omega) (by omega)
      dsimp only at hpar; rw [hQ_eq] at hpar
      simp only [show d ≤ Q2 - 2 by omega, true_or, ↓reduceIte] at hpar
      rcases hI64 d (by omega) with ⟨u, hu⟩; rw [hu, show 64 * u / 64 = u by omega] at hpar
      exact ⟨u / 2, by omega⟩
  have hsum_div : 128 * sumInt (Q2 - 1) (fun d => I_val k d d / 128) = sumInt (Q2 - 1) (fun d => I_val k d d) := by
    rw [← sumInt_mul_left]; apply sumInt_congr; intro d hd
    rcases h128_all d hd with ⟨u, hu⟩; rw [hu]; omega
  rcases h256 with ⟨u256, hu256⟩
  have hsum_even : sumInt (Q2 - 1) (fun d => I_val k d d / 128) = 2 * u256 := by
    change sumInt (Q2 - 1) (fun d => I_val k d d) = 256 * u256 at hu256; omega
  have hmod_zero : sumInt (Q2 - 1) (fun d => (4 * (I_val k d d / 128)) % 8) % 8 = 0 := by
    rw [← int_sum_mod 8, sumInt_mul_left, hsum_even]; omega
  rcases hQ2_8 with ⟨c, hc⟩
  rw [Int.add_emod (sumInt (Q2 - 1) _), hmod_zero]; omega

-- ============================================================================
-- SECTION 2: `4×4` BLOCK SHIFT DECOMPOSITION, `c ↔ c^(Q2-1)` SYMMETRY, & 4-ORBITS
-- ============================================================================

/-- Shifted bit-`(k-1)` sign function `f_blk k x y su sv = signBit (multBit (k - 1) (x + Q2 * su) (y + Q2 * sv))`. -/
@[inline] private def f_blk (k x y su sv : Nat) : Int :=
  signBit (multBit (k - 1) (x + 2 ^ (k - 4) * su) (y + 2 ^ (k - 4) * sv))

/-- Row-XOR sum `S_blk k c su sv = ∑_{x < Q2} f_blk k x (x ^^^ c) su sv`. -/
private def S_blk (k c su sv : Nat) : Int :=
  sumInt (2 ^ (k - 4)) (fun x => f_blk k x (x ^^^ c) su sv)

/-- Squared `4×4` norm `s2_blk k c = ∑_{su < 4} ∑_{sv < 4} S_blk(k, c, su, sv)^2`. -/
private def s2_blk (k c : Nat) : Int :=
  sumInt 4 (fun su => sumInt 4 (fun sv => S_blk k c su sv ^ 2))

/-- Mid-layer kernel `K4_blk k x y = ∑_{su, sv < 4} f_blk(x, y, su, sv) * f_blk(Q2-1-x, Q2-1-y, su, sv)`. -/
private def K4_blk (k x y : Nat) : Int :=
  let Q2 := 2 ^ (k - 4)
  sumInt 4 (fun su => sumInt 4 (fun sv => f_blk k x y su sv * f_blk k (Q2 - 1 - x) (Q2 - 1 - y) su sv))

/-- Exact `P_mid` value `((1 + 2*x)*(1 + 2*y) / 2^(k-3)) % 8` for `k ≥ 7`. -/
@[inline] private def P_mid (k x y : Nat) : Nat :=
  ((1 + 2 * x) * (1 + 2 * y) / 2 ^ (k - 3)) % 8

/-- Exact local bit formula for `multBit (k - 1) (x + Q2*su) (y + Q2*sv)` (`k ≥ 7`)! -/
private theorem multBit_shift_Q2_local (k x y su sv : Nat) (hk : k ≥ 7) :
    multBit (k - 1) (x + 2 ^ (k - 4) * su) (y + 2 ^ (k - 4) * sv) =
    (((P_mid k x y + su * (1 + 2 * (y % 4)) + sv * (1 + 2 * (x % 4))) % 8) / 4) % 2 := by
  let Q2 := 2 ^ (k - 4); let S := 2 ^ (k - 3)
  have h2Q : 2 * Q2 = S := by
    show 2 * 2 ^ (k - 4) = 2 ^ (k - 3); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h8S : 8 * S = 2 ^ k := by
    show 8 * 2 ^ (k - 3) = 2 ^ k; conv => rhs; rw [show k = (k - 3) + 3 by omega, Nat.pow_add, Nat.mul_comm]
  have h4S : 4 * S = 2 ^ (k - 1) := by
    show 4 * 2 ^ (k - 3) = 2 ^ (k - 1); rw [show k - 1 = (k - 3) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hS_dvd : 8 * S ∣ S * S := by
    refine ⟨2 ^ (k - 6), ?_⟩
    show 2 ^ (k - 3) * 2 ^ (k - 3) = 8 * 2 ^ (k - 3) * 2 ^ (k - 6)
    have h1 : 2 ^ (k - 3) = 8 * 2 ^ (k - 6) := by
      rw [show k - 3 = (k - 6) + 3 by omega, Nat.pow_add, Nat.mul_comm]
    conv => lhs; arg 2; rw [h1]
    grind
  have hexp : (1 + 2 * (x + Q2 * su)) * (1 + 2 * (y + Q2 * sv)) =
      (1 + 2 * x) * (1 + 2 * y) + S * (su * (1 + 2 * y) + sv * (1 + 2 * x)) + S * S * (su * sv) := by
    have : 1 + 2 * (x + Q2 * su) = (1 + 2 * x) + S * su := by rw [← h2Q]; grind
    have : 1 + 2 * (y + Q2 * sv) = (1 + 2 * y) + S * sv := by rw [← h2Q]; grind
    grind
  unfold multBit; rw [← bit_mod_two_pow (p := k) (by omega), ← h8S]
  rw [show 2 * (x + 2 ^ (k - 4) * su) + 1 = 1 + 2 * (x + Q2 * su) by dsimp only [Q2]; omega,
      show 2 * (y + 2 ^ (k - 4) * sv) + 1 = 1 + 2 * (y + Q2 * sv) by dsimp only [Q2]; omega, hexp]
  rcases hS_dvd with ⟨tS, htS⟩
  have hqS : ((1 + 2 * x) * (1 + 2 * y) + S * (su * (1 + 2 * y) + sv * (1 + 2 * x)) + S * S * (su * sv)) / S % 8 =
      (P_mid k x y + su * (1 + 2 * (y % 4)) + sv * (1 + 2 * (x % 4))) % 8 := by
    have hSpos : 0 < S := Nat.two_pow_pos _
    have hadd : (1 + 2 * x) * (1 + 2 * y) + S * (su * (1 + 2 * y) + sv * (1 + 2 * x)) + S * S * (su * sv) =
        (1 + 2 * x) * (1 + 2 * y) + S * (su * (1 + 2 * y) + sv * (1 + 2 * x) + 8 * tS * (su * sv)) := by
      rw [htS]; grind
    rw [hadd, Nat.add_mul_div_left _ _ hSpos]
    have hx4 : (1 + 2 * x) % 8 = 1 + 2 * (x % 4) := by omega
    have hy4 : (1 + 2 * y) % 8 = 1 + 2 * (y % 4) := by omega
    have hx4' : (1 + 2 * (x % 4)) % 8 = 1 + 2 * (x % 4) := by omega
    have hy4' : (1 + 2 * (y % 4)) % 8 = 1 + 2 * (y % 4) := by omega
    unfold P_mid
    have h1 : (su * (1 + 2 * y)) % 8 = (su * (1 + 2 * (y % 4))) % 8 := by
      rw [Nat.mul_mod, hy4]; conv => rhs; rw [Nat.mul_mod, hy4']
    have h2 : (sv * (1 + 2 * x)) % 8 = (sv * (1 + 2 * (x % 4))) % 8 := by
      rw [Nat.mul_mod, hx4]; conv => rhs; rw [Nat.mul_mod, hx4']
    have h8mul : 8 * tS * (su * sv) = 8 * (tS * (su * sv)) := Nat.mul_assoc 8 tS (su * sv)
    rw [h8mul]; dsimp only [S]; omega
  have hbit_eq : ∀ Z, bit (k - 1) (Z % (8 * S)) = ((Z / S % 8) / 4) % 2 := by
    intro Z; unfold bit; rw [← h4S]
    have hSpos : 0 < S := Nat.two_pow_pos _
    have hZ : Z = (8 * S) * (Z / (8 * S)) + S * (Z / S % 8) + Z % S := by
      have h1 := Nat.div_add_mod Z S; have h2 := Nat.div_add_mod (Z / S) 8
      have h3 : Z / (8 * S) = (Z / S) / 8 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [h3]; grind
    have hlt : S * (Z / S % 8) + Z % S < 8 * S := by
      have h1 : Z / S % 8 + 1 ≤ 8 := Nat.mod_lt _ (by decide)
      have h2 := Nat.mul_le_mul_left S h1; rw [Nat.mul_add, Nat.mul_one] at h2
      have h3 : Z % S < S := Nat.mod_lt _ hSpos; omega
    have hmod : Z % (8 * S) = S * (Z / S % 8) + Z % S := by
      conv => lhs; rw [hZ, Nat.add_assoc]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod, show 4 * S = S * 4 by omega, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div hSpos, Nat.div_eq_of_lt (Nat.mod_lt _ hSpos), Nat.add_zero]
  rw [hbit_eq, hqS]

/-- Exact complement formula for `P_mid k (Q2 - 1 - x) (Q2 - 1 - y)` (`k ≥ 7`, `x, y < Q2`)! -/
private theorem P_mid_comp_both (k x y : Nat) (hk : k ≥ 7) (hx : x < 2 ^ (k - 4)) (hy : y < 2 ^ (k - 4)) :
    P_mid k (2 ^ (k - 4) - 1 - x) (2 ^ (k - 4) - 1 - y) =
    (P_mid k x y + 16 - (1 + 2 * (x % 4)) - (1 + 2 * (y % 4))) % 8 := by
  let Q2 := 2 ^ (k - 4); let S := 2 ^ (k - 3)
  have h2Q : 2 * Q2 = S := by
    show 2 * 2 ^ (k - 4) = 2 ^ (k - 3); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hSpos : 0 < S := Nat.two_pow_pos _
  have hS_dvd : 8 * S ∣ S * S := by
    refine ⟨2 ^ (k - 6), ?_⟩
    show 2 ^ (k - 3) * 2 ^ (k - 3) = 8 * 2 ^ (k - 3) * 2 ^ (k - 6)
    have h1 : 2 ^ (k - 3) = 8 * 2 ^ (k - 6) := by
      rw [show k - 3 = (k - 6) + 3 by omega, Nat.pow_add, Nat.mul_comm]
    conv => lhs; arg 2; rw [h1]
    grind
  have ha : 1 + 2 * (Q2 - 1 - x) = S - (1 + 2 * x) := by omega
  have hb : 1 + 2 * (Q2 - 1 - y) = S - (1 + 2 * y) := by omega
  have hle1 : 1 + 2 * x ≤ S := by omega
  have hle2 : 1 + 2 * y ≤ S := by omega
  have hident : (S - (1 + 2 * x)) * (S - (1 + 2 * y)) + S * ((1 + 2 * x) + (1 + 2 * y)) =
      S * S + (1 + 2 * x) * (1 + 2 * y) := by
    have h1 : S = (S - (1 + 2 * x)) + (1 + 2 * x) := (Nat.sub_add_cancel hle1).symm
    have h2 : S = (S - (1 + 2 * y)) + (1 + 2 * y) := (Nat.sub_add_cancel hle2).symm
    have he : S * S = ((S - (1 + 2 * x)) + (1 + 2 * x)) * ((S - (1 + 2 * y)) + (1 + 2 * y)) := by
      conv => lhs; arg 1; rw [h1]
      conv => lhs; arg 2; rw [h2]
    have h3 : S * (1 + 2 * x) = ((S - (1 + 2 * y)) + (1 + 2 * y)) * (1 + 2 * x) := by
      conv => lhs; arg 1; rw [h2]
    have h4 : S * (1 + 2 * y) = ((S - (1 + 2 * x)) + (1 + 2 * x)) * (1 + 2 * y) := by
      conv => lhs; arg 1; rw [h1]
    grind
  unfold P_mid; rw [ha, hb]
  rcases hS_dvd with ⟨tS, htS⟩
  have hdiv : ((S - (1 + 2 * x)) * (S - (1 + 2 * y))) / S + ((1 + 2 * x) + (1 + 2 * y)) =
      8 * tS + ((1 + 2 * x) * (1 + 2 * y)) / S := by
    have hL := Nat.add_mul_div_left ((S - (1 + 2 * x)) * (S - (1 + 2 * y))) ((1 + 2 * x) + (1 + 2 * y)) hSpos
    have hR := Nat.add_mul_div_left ((1 + 2 * x) * (1 + 2 * y)) (8 * tS) hSpos
    rw [Nat.add_comm ((1 + 2 * x) * (1 + 2 * y)), show S * (8 * tS) = S * S by rw [htS]; grind] at hR
    rw [← hL, hident, hR]; omega
  dsimp only [S] at hdiv ⊢; omega

/-- Exact single-side complement symmetry of `f_blk`:
    `f_blk k x (Q2 - 1 - y) su sv = f_blk k x y su (3 - sv)` (`k ≥ 7`, `x, y < Q2`, `su, sv < 4`)! -/
private theorem f_blk_comp_y (k x y su sv : Nat) (hk : k ≥ 7)
    (_hx : x < 2 ^ (k - 4)) (hy : y < 2 ^ (k - 4)) (_hsu : su < 4) (hsv : sv < 4) :
    f_blk k x (2 ^ (k - 4) - 1 - y) su sv = f_blk k x y su (3 - sv) := by
  let Q2 := 2 ^ (k - 4); let S := 2 ^ (k - 3)
  have h2Q : 2 * Q2 = S := by
    show 2 * 2 ^ (k - 4) = 2 ^ (k - 3); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h4S : 4 * S = 2 ^ (k - 1) := by
    show 4 * 2 ^ (k - 3) = 2 ^ (k - 1); rw [show k - 1 = (k - 3) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  let A := (1 + 2 * (x + Q2 * su)) * (1 + 2 * ((Q2 - 1 - y) + Q2 * sv))
  let B := (1 + 2 * (x + Q2 * su)) * (1 + 2 * (y + Q2 * (3 - sv)))
  have hAB : A + B = (1 + 2 * (x + Q2 * su)) * 2 ^ (k - 1) := by
    have h1 : (1 + 2 * ((Q2 - 1 - y) + Q2 * sv)) + (1 + 2 * (y + Q2 * (3 - sv))) = 4 * S := by
      have hsv_add : Q2 * sv + Q2 * (3 - sv) = 3 * Q2 := by
        rw [← Nat.mul_add, show sv + (3 - sv) = 3 by omega, Nat.mul_comm]
      rw [← h2Q]; omega
    dsimp only [A, B]; rw [← Nat.mul_add, h1, h4S]
  have hAB_mod : (A % 2 ^ k + B % 2 ^ k) % 2 ^ k = 2 ^ (k - 1) := by
    rw [← Nat.add_mod, hAB]
    have hodd : 1 + 2 * (x + Q2 * su) = 2 * (x + Q2 * su) + 1 := by omega
    rw [hodd, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (x + Q2 * su), Nat.mul_assoc, ← h2k,
        Nat.mul_comm (x + Q2 * su), Nat.mul_add_mod]
    have hlt : 2 ^ (k - 1) < 2 ^ k := by rw [h2k]; have := Nat.two_pow_pos (k - 1); omega
    exact Nat.mod_eq_of_lt hlt
  have hB_odd : B % 2 = 1 := by
    have h1 : (1 + 2 * (x + Q2 * su)) % 2 = 1 := by omega
    have h2 : (1 + 2 * (y + Q2 * (3 - sv))) % 2 = 1 := by omega
    dsimp only [B]; rw [Nat.mul_mod, h1, h2]
  have hB_mod_odd : (B % 2 ^ k) % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), h2k⟩
    rcases h2dvd with ⟨c, hc⟩; rw [hc, Nat.mod_mul_right_mod]; exact hB_odd
  have hA_lt : A % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hB_lt : B % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum_cases : A % 2 ^ k + B % 2 ^ k = 2 ^ (k - 1) ∨ A % 2 ^ k + B % 2 ^ k = 3 * 2 ^ (k - 1) := by
    by_cases hlt1 : A % 2 ^ k + B % 2 ^ k < 2 ^ k
    · left; rw [Nat.mod_eq_of_lt hlt1] at hAB_mod; exact hAB_mod
    · right
      have hsub : (A % 2 ^ k + B % 2 ^ k) % 2 ^ k = A % 2 ^ k + B % 2 ^ k - 2 ^ k := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hAB_mod; omega
  have hbit_eq : bit (k - 1) A = bit (k - 1) B := by
    rw [← bit_mod_two_pow (p := k) (by omega) (n := A), ← bit_mod_two_pow (p := k) (by omega) (n := B)]
    unfold bit
    have h2p : 2 ^ (k - 1) % 2 = 0 := by
      have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        conv => lhs; rw [show k - 1 = (k - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
    by_cases hBl : B % 2 ^ k < 2 ^ (k - 1)
    · have hAl : A % 2 ^ k < 2 ^ (k - 1) := by rcases hsum_cases with hsc | hsc <;> omega
      rw [Nat.div_eq_of_lt hAl, Nat.div_eq_of_lt hBl]
    · have hBgt : 2 ^ (k - 1) < B % 2 ^ k := by omega
      have hAgt : 2 ^ (k - 1) < A % 2 ^ k := by rcases hsum_cases with hsc | hsc <;> omega
      have hAd : (A % 2 ^ k) / 2 ^ (k - 1) = 1 := by
        have : A % 2 ^ k = (A % 2 ^ k - 2 ^ (k - 1)) + 2 ^ (k - 1) * 1 := by omega
        rw [this, add_mul_pow_div (by omega)]
      have hBd : (B % 2 ^ k) / 2 ^ (k - 1) = 1 := by
        have : B % 2 ^ k = (B % 2 ^ k - 2 ^ (k - 1)) + 2 ^ (k - 1) * 1 := by omega
        rw [this, add_mul_pow_div (by omega)]
      rw [hAd, hBd]
  unfold f_blk multBit
  rw [show 2 * (x + 2 ^ (k - 4) * su) + 1 = 1 + 2 * (x + Q2 * su) by dsimp only [Q2]; omega,
      show 2 * (2 ^ (k - 4) - 1 - y + 2 ^ (k - 4) * sv) + 1 = 1 + 2 * ((Q2 - 1 - y) + Q2 * sv) by dsimp only [Q2]; omega,
      show 2 * (y + 2 ^ (k - 4) * (3 - sv)) + 1 = 1 + 2 * (y + Q2 * (3 - sv)) by dsimp only [Q2]; omega]
  exact congrArg signBit hbit_eq

/-- Exact complement invariance of `s2_blk`: `s2_blk k (c ^^^ (Q2 - 1)) = s2_blk k c` (`k ≥ 7`, `c < Q2`)! -/
private theorem s2_blk_comp (k c : Nat) (hk : k ≥ 7) (hc : c < 2 ^ (k - 4)) :
    s2_blk k (c ^^^ (2 ^ (k - 4) - 1)) = s2_blk k c := by
  let q := k - 4; let Q2 := 2 ^ q
  unfold s2_blk
  apply sumInt_congr; intro su hsu
  rw [← sumInt_rev_q 4]
  apply sumInt_congr; intro sv hsv
  have hS : S_blk k (c ^^^ (Q2 - 1)) su (4 - 1 - sv) = S_blk k c su sv := by
    unfold S_blk; apply sumInt_congr; intro x hx
    have hxc : x ^^^ c < Q2 := xor_lt_two_pow hx hc
    have harg : x ^^^ (c ^^^ (Q2 - 1)) = Q2 - 1 - (x ^^^ c) := by
      rw [← Nat.xor_assoc, xor_pow_sub_one_eq_sub hxc]
    rw [harg, show 4 - 1 - sv = 3 - sv by omega]
    have := f_blk_comp_y k x (x ^^^ c) su (3 - sv) hk hx hxc hsu (by omega)
    rw [show 3 - (3 - sv) = sv by omega] at this; exact this
  rw [hS]

/-- Exact `4×4` block-shift decomposition:
    `∑_{d = 0}^{Q2 - 2} I_val k d d = ∑_{c < Q2} s2_blk k c - ∑_{x, y < Q2} K4_blk k x y`! -/
private theorem sum_I_val_diag_eq_s2_sub_K4 (k : Nat) (hk : k ≥ 7) :
    let Q2 := 2 ^ (k - 4)
    sumInt (Q2 - 1) (fun d => I_val k d d) =
    sumInt Q2 (fun c => s2_blk k c) - sumInt Q2 (fun x => sumInt Q2 (fun y => K4_blk k x y)) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let r := k - 2; let R := 2 ^ r
  have hR4Q : R = Q2 * 4 := by
    show 2 ^ r = 2 ^ q * 4; rw [show r = q + 2 by omega, Nat.pow_add]
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos q
  have hI_split : ∀ d, d < Q2 →
      I_val k d d = sumInt 4 (fun su => sumInt 4 (fun sv =>
        sumInt Q2 (fun x => sumInt Q2 (fun y => f_blk k x y su sv * f_blk k (x ^^^ d) (y ^^^ d) su sv)))) := by
    intro d hd
    unfold I_val
    change sumInt R (fun u => sumInt R (fun v => signBit (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d)))) = _
    rw [hR4Q, sumInt_mul_split]
    have hin : ∀ su, sumInt Q2 (fun x => sumInt (Q2 * 4) (fun v =>
        signBit (multBit (k - 1) (x + Q2 * su) v + multBit (k - 1) ((x + Q2 * su) ^^^ d) (v ^^^ d)))) =
        sumInt 4 (fun sv => sumInt Q2 (fun x => sumInt Q2 (fun y =>
          f_blk k x y su sv * f_blk k (x ^^^ d) (y ^^^ d) su sv))) := by
      intro su
      rw [sumInt_congr (fun x _ => sumInt_mul_split Q2 4 _), sumInt_swap]
      apply sumInt_congr; intro sv _
      apply sumInt_congr; intro x hx; apply sumInt_congr; intro y hy
      have hxd : (x + Q2 * su) ^^^ d = (x ^^^ d) + Q2 * su := by
        have := xor_add_mul_pow (r := q) (a1 := x) (b1 := su) (a2 := d) (b2 := 0) hx hd
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
      have hyd : (y + Q2 * sv) ^^^ d = (y ^^^ d) + Q2 * sv := by
        have := xor_add_mul_pow (r := q) (a1 := y) (b1 := sv) (a2 := d) (b2 := 0) hy hd
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.xor_zero] using this
      rw [hxd, hyd, signBit_add]; rfl
    exact sumInt_congr (fun su _ => hin su)
  -- Sum over d < Q2 equals ∑_{c < Q2} s2_blk k c!
  have hsum_all : sumInt Q2 (fun d => I_val k d d) = sumInt Q2 (fun c => s2_blk k c) := by
    rw [sumInt_congr hI_split, sumInt_swap]
    have hsu_swap : ∀ su, sumInt Q2 (fun d => sumInt 4 (fun sv =>
        sumInt Q2 (fun x => sumInt Q2 (fun y => f_blk k x y su sv * f_blk k (x ^^^ d) (y ^^^ d) su sv)))) =
        sumInt 4 (fun sv => sumInt Q2 (fun c => S_blk k c su sv ^ 2)) := by
      intro su; rw [sumInt_swap]; apply sumInt_congr; intro sv _
      have hinner : sumInt Q2 (fun d => sumInt Q2 (fun x => sumInt Q2 (fun y =>
          f_blk k x y su sv * f_blk k (x ^^^ d) (y ^^^ d) su sv))) =
          sumInt Q2 (fun x => sumInt Q2 (fun c => sumInt Q2 (fun x' =>
            f_blk k x (x ^^^ c) su sv * f_blk k x' (x' ^^^ c) su sv))) := by
        rw [sumInt_swap]; apply sumInt_congr; intro x hx
        rw [sumInt_swap]
        rw [← sumInt_xor_reindex q x hx (fun c => sumInt Q2 (fun d =>
          f_blk k x c su sv * f_blk k (x ^^^ d) (c ^^^ d) su sv))]
        apply sumInt_congr; intro c hc
        rw [← sumInt_xor_reindex q x hx (fun x' => f_blk k x (x ^^^ c) su sv * f_blk k x' (x' ^^^ c) su sv)]
        apply sumInt_congr; intro d _
        rw [Nat.xor_comm c x, Nat.xor_comm d x, xor_right_comm_g x c d]
      rw [hinner, sumInt_swap]; apply sumInt_congr; intro c _
      unfold S_blk
      have hsq : sumInt Q2 (fun x => f_blk k x (x ^^^ c) su sv) ^ 2 =
          sumInt Q2 (fun x => f_blk k x (x ^^^ c) su sv) * sumInt Q2 (fun x' => f_blk k x' (x' ^^^ c) su sv) := by
        simp [Int.pow_succ]
      rw [hsq, ← sumInt_mul_right]; apply sumInt_congr; intro x _; rw [← sumInt_mul_left]
    rw [sumInt_congr (fun su _ => hsu_swap su), sumInt_swap]
    have h2 : sumInt 4 (fun sv => sumInt 4 (fun su => sumInt Q2 (fun c => S_blk k c su sv ^ 2))) =
        sumInt Q2 (fun c => sumInt 4 (fun su => sumInt 4 (fun sv => S_blk k c su sv ^ 2))) := by
      rw [sumInt_congr (fun sv _ => sumInt_swap 4 Q2 _), sumInt_swap]
      apply sumInt_congr; intro c _; rw [sumInt_swap]
    rw [h2]; rfl
  -- Last term d = Q2 - 1 equals ∑_{x, y < Q2} K4_blk k x y!
  have hlast : I_val k (Q2 - 1) (Q2 - 1) = sumInt Q2 (fun x => sumInt Q2 (fun y => K4_blk k x y)) := by
    rw [hI_split (Q2 - 1) (by omega)]
    have h1 : sumInt 4 (fun su => sumInt 4 (fun sv => sumInt Q2 (fun x => sumInt Q2 (fun y =>
        f_blk k x y su sv * f_blk k (x ^^^ (Q2 - 1)) (y ^^^ (Q2 - 1)) su sv)))) =
        sumInt Q2 (fun x => sumInt Q2 (fun y => sumInt 4 (fun su => sumInt 4 (fun sv =>
          f_blk k x y su sv * f_blk k (Q2 - 1 - x) (Q2 - 1 - y) su sv)))) := by
      rw [sumInt_congr (fun su _ => sumInt_swap 4 Q2 _), sumInt_swap]
      apply sumInt_congr; intro x hx
      rw [sumInt_congr (fun su _ => sumInt_swap 4 Q2 _), sumInt_swap]
      apply sumInt_congr; intro y hy
      apply sumInt_congr; intro su _; apply sumInt_congr; intro sv _
      rw [xor_pow_sub_one_eq_sub hx, xor_pow_sub_one_eq_sub hy]
    exact h1
  have hQ_succ : Q2 = (Q2 - 1) + 1 := by omega
  have hstep : sumInt Q2 (fun d => I_val k d d) =
      sumInt (Q2 - 1) (fun d => I_val k d d) + I_val k (Q2 - 1) (Q2 - 1) := by
    conv => lhs; rw [hQ_succ]
    rfl
  rw [hsum_all, hlast] at hstep; dsimp only [Q2, q] at hstep ⊢; omega

-- ============================================================================
-- SECTION 3: 4-ORBIT `4×4` MATRICES (`128 ∣ s2_blk k c` FOR ALL `1 ≤ c < Q2 / 2`)
-- ============================================================================

/-- Exact 4-orbit sum `O4_blk k c x su sv` (`-4..+4`). -/
private def O4_blk (k c x su sv : Nat) : Int :=
  let Q2 := 2 ^ (k - 4)
  let y := x ^^^ c
  f_blk k x y su sv + f_blk k y x su sv +
  f_blk k (Q2 - 1 - x) (Q2 - 1 - y) su sv + f_blk k (Q2 - 1 - y) (Q2 - 1 - x) su sv

/-- Exact connection between `O4_blk` and `LocalTheorems.orbit4Entry` (`ALL k ≥ 7`)! -/
private theorem O4_blk_eq_orbit4Entry (k c x su sv : Nat) (hk : k ≥ 7)
    (hc : c < 2 ^ (k - 4)) (hx : x < 2 ^ (k - 4)) :
    O4_blk k c x su sv = (orbit4Entry (c % 4) (x % 4) (P_mid k x (x ^^^ c)) su sv : Int) - 4 := by
  let q := k - 4; let Q2 := 2 ^ q; let y := x ^^^ c
  have hy : y < Q2 := xor_lt_two_pow hx hc
  have hQ4 : 4 ∣ Q2 := ⟨2 ^ (k - 6), by
    show 2 ^ q = 4 * 2 ^ (k - 6); rw [show q = (k - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hy4 : y % 4 = xor2 (x % 4) (c % 4) := by
    have hxor2_eq : ∀ a b, a < 4 → b < 4 → a ^^^ b = xor2 a b := by
      intro a b ha hb
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> decide
    dsimp only [y]; rw [show (4 : Nat) = 2 ^ 2 by rfl, xor_mod_two_pow_g 2 x c]
    exact hxor2_eq (x % 4) (c % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hxb : (Q2 - 1 - x) % 4 = 3 - x % 4 := by rcases hQ4 with ⟨t, ht⟩; dsimp only [Q2, q] at ht ⊢; omega
  have hyb : (Q2 - 1 - y) % 4 = 3 - y % 4 := by rcases hQ4 with ⟨t, ht⟩; dsimp only [Q2, q] at ht hy ⊢; omega
  have hP_sym : P_mid k y x = P_mid k x y := by unfold P_mid; rw [Nat.mul_comm]
  have hP_comp := P_mid_comp_both k x y hk hx hy
  have hP_comp_sym : P_mid k (Q2 - 1 - y) (Q2 - 1 - x) = P_mid k (Q2 - 1 - x) (Q2 - 1 - y) := by
    unfold P_mid; rw [Nat.mul_comm]
  have hsb : ∀ b : Nat, signBit (b % 2) = (((if (b % 2 == 0) then 2 else 0 : Nat) : Int)) - 1 := by
    intro b; rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [hb, signBit]
  unfold O4_blk f_blk orbit4Entry; dsimp only
  dsimp only [Q2, q, y] at hxb hyb hP_sym hP_comp_sym hP_comp hy4
  rw [multBit_shift_Q2_local k x (x ^^^ c) su sv hk,
      multBit_shift_Q2_local k (x ^^^ c) x su sv hk,
      multBit_shift_Q2_local k (2 ^ (k - 4) - 1 - x) (2 ^ (k - 4) - 1 - (x ^^^ c)) su sv hk,
      multBit_shift_Q2_local k (2 ^ (k - 4) - 1 - (x ^^^ c)) (2 ^ (k - 4) - 1 - x) su sv hk,
      hP_sym, hP_comp_sym, hP_comp, hxb, hyb, hy4]
  rw [hsb, hsb, hsb, hsb]
  have h4 (a b c d : Nat) : ((a : Int) - 1) + ((b : Int) - 1) + ((c : Int) - 1) + ((d : Int) - 1) =
      ((a + b + c + d : Nat) : Int) - 4 := by omega
  exact h4 _ _ _ _

/-- Canonical 4-coset minimum predicate on `[0, 2^q)` for `1 ≤ c ≤ 2^q - 2`. -/
@[inline] private def isMin4 (q c x : Nat) : Prop :=
  x < x ^^^ c ∧ x < x ^^^ (2 ^ q - 1) ∧ x < (x ^^^ c) ^^^ (2 ^ q - 1)

private instance (q c x : Nat) : Decidable (isMin4 q c x) := by unfold isMin4; infer_instance

private theorem exactly_one_min4 (a b c d : Nat) (g : Int)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    g = (if a < b ∧ a < c ∧ a < d then g else 0) +
        (if b < a ∧ b < d ∧ b < c then g else 0) +
        (if c < d ∧ c < a ∧ c < b then g else 0) +
        (if d < c ∧ d < b ∧ d < a then g else 0) := by
  by_cases h0 : a < b ∧ a < c ∧ a < d
  · have h1 : ¬ (b < a ∧ b < d ∧ b < c) := by omega
    have h2 : ¬ (c < d ∧ c < a ∧ c < b) := by omega
    have h3 : ¬ (d < c ∧ d < b ∧ d < a) := by omega
    simp [h0, h1, h2, h3]
  · by_cases h1 : b < a ∧ b < d ∧ b < c
    · have h2 : ¬ (c < d ∧ c < a ∧ c < b) := by omega
      have h3 : ¬ (d < c ∧ d < b ∧ d < a) := by omega
      simp [h0, h1, h2, h3]
    · by_cases h2 : c < d ∧ c < a ∧ c < b
      · have h3 : ¬ (d < c ∧ d < b ∧ d < a) := by omega
        simp [h0, h1, h2, h3]
      · have h3 : d < c ∧ d < b ∧ d < a := by omega
        simp [h0, h1, h2, h3]

private theorem isMin4_coset_collapse (q c : Nat) (hq : q ≥ 3) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ q - 2)
    (g : Nat → Int)
    (hgc : ∀ x, x < 2 ^ q → g (x ^^^ c) = g x)
    (hgQ : ∀ x, x < 2 ^ q → g (x ^^^ (2 ^ q - 1)) = g x) :
    sumInt (2 ^ q) g = 4 * sumInt (2 ^ q) (fun x => if isMin4 q c x then g x else 0) := by
  let Q2 := 2 ^ q; let Q1 := Q2 - 1
  have hQ1 : Q1 < Q2 := by have := Nat.two_pow_pos q; omega
  have hc : c < Q2 := by omega
  have hcQ : c ^^^ Q1 < Q2 := xor_lt_two_pow hc hQ1
  -- All 4 coset shifts {0, c, Q1, c ^^^ Q1} are pairwise distinct!
  have hne_c : c ≠ 0 := by omega
  have hne_Q1 : Q1 ≠ 0 := by have : 2 ^ 3 ≤ Q2 := Nat.pow_le_pow_right (by decide) hq; omega
  have hne_cQ : c ^^^ Q1 ≠ 0 := by intro h; have := (xor_eq_zero_iff c Q1).mp h; omega
  have hxor_ne : ∀ a b, b ≠ 0 → a ≠ a ^^^ b := by
    intro a b hb heq
    have h0 := (xor_eq_zero_iff a (a ^^^ b)).mpr heq
    have : a ^^^ (a ^^^ b) = b := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> rfl
    rw [this] at h0; exact hb h0
  -- Reindex sumInt Q2 (if isMin4 q c x then g x else 0) by s ∈ {0, c, Q1, c ^^^ Q1}!
  have hshift : ∀ s, s < Q2 → (∀ x, x < Q2 → g (x ^^^ s) = g x) →
      sumInt Q2 (fun x => if isMin4 q c x then g x else 0) =
      sumInt Q2 (fun x => if isMin4 q c (x ^^^ s) then g x else 0) := by
    intro s hs hgs
    rw [← sumInt_xor_reindex q s hs (fun x => if isMin4 q c x then g x else 0)]
    exact sumInt_congr (fun x hx => by rw [hgs x hx])
  have hg_cQ : ∀ x, x < Q2 → g (x ^^^ (c ^^^ Q1)) = g x := fun x hx => by
    rw [← Nat.xor_assoc, hgQ (x ^^^ c) (xor_lt_two_pow hx hc), hgc x hx]
  have h4 : 4 * sumInt Q2 (fun x => if isMin4 q c x then g x else 0) =
      sumInt Q2 (fun x =>
        (if isMin4 q c x then g x else 0) +
        (if isMin4 q c (x ^^^ c) then g x else 0) +
        (if isMin4 q c (x ^^^ Q1) then g x else 0) +
        (if isMin4 q c (x ^^^ (c ^^^ Q1)) then g x else 0)) := by
    rw [sumInt_add, sumInt_add, sumInt_add,
        ← hshift c hc hgc, ← hshift Q1 hQ1 hgQ, ← hshift (c ^^^ Q1) hcQ hg_cQ]; omega
  rw [h4]; apply sumInt_congr; intro x _
  -- Pointwise: among {x, x^^^c, x^^^Q1, x^^^(c^^^Q1)}, EXACTLY ONE is strictly smallest!
  let x0 := x; let x1 := x ^^^ c; let x2 := x ^^^ Q1; let x3 := (x ^^^ c) ^^^ Q1
  have hx3_eq : x ^^^ (c ^^^ Q1) = x3 := (Nat.xor_assoc x c Q1).symm
  have hd01 : x0 ≠ x1 := hxor_ne x c hne_c
  have hd02 : x0 ≠ x2 := hxor_ne x Q1 hne_Q1
  have hd03 : x0 ≠ x3 := by rw [← hx3_eq]; exact hxor_ne x (c ^^^ Q1) hne_cQ
  have hd12 : x1 ≠ x2 := by
    intro h; have := congrArg (fun z => z ^^^ c) h
    rw [xor_cancel_right, xor_right_comm_g] at this; exact hd03 this
  have hd13 : x1 ≠ x3 := hxor_ne x1 Q1 hne_Q1
  have hd23 : x2 ≠ x3 := by
    have : x3 = x2 ^^^ c := xor_right_comm_g x c Q1
    rw [this]; exact hxor_ne x2 c hne_c
  have hi0 : isMin4 q c x0 ↔ (x0 < x1 ∧ x0 < x2 ∧ x0 < x3) := Iff.rfl
  have hi1 : isMin4 q c x1 ↔ (x1 < x0 ∧ x1 < x3 ∧ x1 < x2) := by
    unfold isMin4; dsimp only [x0, x1, x2, x3]; rw [xor_cancel_right]
  have hi2 : isMin4 q c x2 ↔ (x2 < x3 ∧ x2 < x0 ∧ x2 < x1) := by
    unfold isMin4; dsimp only [x0, x1, x2, x3]
    rw [xor_cancel_right, show x ^^^ Q1 ^^^ c = (x ^^^ c) ^^^ Q1 from xor_right_comm_g x Q1 c, xor_cancel_right]
  have hi3 : isMin4 q c x3 ↔ (x3 < x2 ∧ x3 < x1 ∧ x3 < x0) := by
    unfold isMin4; dsimp only [x0, x1, x2, x3]
    rw [xor_cancel_right, show (x ^^^ c) ^^^ Q1 ^^^ c = x ^^^ Q1 by rw [xor_right_comm_g, xor_cancel_right],
        xor_cancel_right]
  rw [hx3_eq]
  change g x = (if isMin4 q c x0 then g x else 0) + (if isMin4 q c x1 then g x else 0) +
      (if isMin4 q c x2 then g x else 0) + (if isMin4 q c x3 then g x else 0)
  simp only [hi0, hi1, hi2, hi3]
  exact exactly_one_min4 x0 x1 x2 x3 (g x) hd01 hd02 hd03 hd12 hd13 hd23

/-- Zero-context helper extracting the `4×4` template of `orbit4Entry c4 x4 P` from `thm_G_4orbit_matrices`! -/
private theorem orbit4_matrix_bounds (c4 x4 P : Nat) (hc4 : c4 < 4) (hx4 : x4 < 4) (hP : P < 8) :
    let e (su sv : Nat) : Int := (orbit4Entry c4 x4 P su sv : Int) - 4
    (c4 = 0 → (4 : Int) ∣ e 0 0 ∧ (e 0 3 = 4 ∨ e 0 3 = -4) ∧
      e 0 1 = 0 ∧ e 0 2 = -e 0 0 ∧
      e 1 0 = 0 ∧ e 1 1 = -e 0 0 ∧ e 1 2 = e 0 3 ∧ e 1 3 = -e 0 0 ∧
      e 2 0 = -e 0 0 ∧ e 2 1 = e 0 3 ∧ e 2 2 = -e 0 0 ∧ e 2 3 = 0 ∧
      e 3 0 = e 0 3 ∧ e 3 1 = -e 0 0 ∧ e 3 2 = 0 ∧ e 3 3 = e 0 0) ∧
    (c4 = 1 → (4 : Int) ∣ e 0 1 ∧
      e 0 0 = 0 ∧ e 0 2 = 0 ∧ e 0 3 = e 0 1 ∧
      e 1 0 = e 0 1 ∧ e 1 1 = 0 ∧ e 1 2 = -e 0 1 ∧ e 1 3 = 0 ∧
      e 2 0 = 0 ∧ e 2 1 = -e 0 1 ∧ e 2 2 = 0 ∧ e 2 3 = e 0 1 ∧
      e 3 0 = e 0 1 ∧ e 3 1 = 0 ∧ e 3 2 = e 0 1 ∧ e 3 3 = 0) ∧
    (c4 = 2 → (4 : Int) ∣ e 0 0 ∧
      e 0 1 = 0 ∧ e 0 2 = e 0 0 ∧ e 0 3 = 0 ∧
      e 1 0 = 0 ∧ e 1 1 = -e 0 0 ∧ e 1 2 = 0 ∧ e 1 3 = e 0 0 ∧
      e 2 0 = e 0 0 ∧ e 2 1 = 0 ∧ e 2 2 = -e 0 0 ∧ e 2 3 = 0 ∧
      e 3 0 = 0 ∧ e 3 1 = e 0 0 ∧ e 3 2 = 0 ∧ e 3 3 = e 0 0) ∧
    (c4 = 3 → (e 0 0 = 4 ∨ e 0 0 = -4) ∧ (4 : Int) ∣ e 0 1 ∧
      e 0 2 = 0 ∧ e 0 3 = -e 0 1 ∧
      e 1 0 = e 0 1 ∧ e 1 1 = e 0 0 ∧ e 1 2 = e 0 1 ∧ e 1 3 = 0 ∧
      e 2 0 = 0 ∧ e 2 1 = e 0 1 ∧ e 2 2 = e 0 0 ∧ e 2 3 = e 0 1 ∧
      e 3 0 = -e 0 1 ∧ e 3 1 = 0 ∧ e 3 2 = e 0 1 ∧ e 3 3 = e 0 0) := by
  have h := thm_G_4orbit_matrices c4 x4 P hc4 hx4 hP
  unfold check_4orbit_state at h
  dsimp only at h ⊢
  rcases (by omega : c4 = 0 ∨ c4 = 1 ∨ c4 = 2 ∨ c4 = 3) with rfl | rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun _ => ?_, fun h1 => by omega, fun h1 => by omega, fun h1 => by omega⟩
    have hA0 : orbit4Entry 0 x4 P 0 0 = 0 ∨ orbit4Entry 0 x4 P 0 0 = 4 ∨ orbit4Entry 0 x4 P 0 0 = 8 := by
      rcases h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hA3 : orbit4Entry 0 x4 P 0 3 = 0 ∨ orbit4Entry 0 x4 P 0 3 = 8 := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hA0 with ha | ha | ha <;> rw [ha] <;> decide
    · rcases hA3 with ha | ha <;> rw [ha] <;> decide
    all_goals omega
  · simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun h1 => by omega, fun _ => ?_, fun h1 => by omega, fun h1 => by omega⟩
    have hB : orbit4Entry 1 x4 P 0 1 = 0 ∨ orbit4Entry 1 x4 P 0 1 = 4 ∨ orbit4Entry 1 x4 P 0 1 = 8 := by
      rcases h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hB with ha | ha | ha <;> rw [ha] <;> decide
    all_goals omega
  · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun h1 => by omega, fun h1 => by omega, fun _ => ?_, fun h1 => by omega⟩
    have hB : orbit4Entry 2 x4 P 0 0 = 0 ∨ orbit4Entry 2 x4 P 0 0 = 4 ∨ orbit4Entry 2 x4 P 0 0 = 8 := by
      rcases h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hB with ha | ha | ha <;> rw [ha] <;> decide
    all_goals omega
  · simp only [show (3 == 0) = false by decide, show (3 == 1) = false by decide, show (3 == 2) = false by decide,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨fun h1 => by omega, fun h1 => by omega, fun h1 => by omega, fun _ => ?_⟩
    have hB : orbit4Entry 3 x4 P 0 0 = 0 ∨ orbit4Entry 3 x4 P 0 0 = 8 := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hC : orbit4Entry 3 x4 P 0 1 = 0 ∨ orbit4Entry 3 x4 P 0 1 = 4 ∨ orbit4Entry 3 x4 P 0 1 = 8 := by
      rcases h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hB with ha | ha <;> rw [ha] <;> decide
    · rcases hC with ha | ha | ha <;> rw [ha] <;> decide
    all_goals omega

private theorem s2_template_c0 (A B : Int) (hA : (4 : Int) ∣ A) (hB : (8 : Int) ∣ B) :
    (128 : Int) ∣ (8 * A ^ 2 + 4 * B ^ 2) := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩; exact ⟨a ^ 2 + 2 * b ^ 2, by grind⟩

private theorem s2_template_c12 (B : Int) (hB : (4 : Int) ∣ B) :
    (128 : Int) ∣ (8 * B ^ 2) := by
  rcases hB with ⟨b, rfl⟩; exact ⟨b ^ 2, by grind⟩

private theorem s2_template_c3 (B C : Int) (hB : (8 : Int) ∣ B) (hC : (4 : Int) ∣ C) :
    (128 : Int) ∣ (4 * B ^ 2 + 8 * C ^ 2) := by
  rcases hB with ⟨b, rfl⟩; rcases hC with ⟨c, rfl⟩; exact ⟨2 * b ^ 2 + c ^ 2, by grind⟩

private theorem sum_pm4_even_cnt (n : Nat) (p : Nat → Prop) [DecidablePred p] (g : Nat → Int)
    (hg : ∀ x, x < n → g x = 4 ∨ g x = -4)
    (hcnt : (2 : Int) ∣ sumInt n (fun x => if p x then (1 : Int) else 0)) :
    (8 : Int) ∣ sumInt n (fun x => if p x then g x else 0) := by
  have hdiff : (8 : Int) ∣ sumInt n (fun x => (if p x then g x else 0) - 4 * (if p x then (1 : Int) else 0)) := by
    apply sumInt_dvd; intro x hx
    by_cases hp : p x
    · simp only [hp, ↓reduceIte, Int.mul_one]
      rcases hg x hx with h | h <;> rw [h] <;> decide
    · simp only [hp, ↓reduceIte]; decide
  rw [sumInt_sub, sumInt_mul_left] at hdiff
  rcases hdiff with ⟨u, hu⟩; rcases hcnt with ⟨v, hv⟩
  exact ⟨u + v, by omega⟩

private theorem sumInt4x4_c0 (m : Nat → Nat → Int) (A B : Int)
    (h00 : m 0 0 = A) (h01 : m 0 1 = 0) (h02 : m 0 2 = -A) (h03 : m 0 3 = B)
    (h10 : m 1 0 = 0) (h11 : m 1 1 = -A) (h12 : m 1 2 = B) (h13 : m 1 3 = -A)
    (h20 : m 2 0 = -A) (h21 : m 2 1 = B) (h22 : m 2 2 = -A) (h23 : m 2 3 = 0)
    (h30 : m 3 0 = B) (h31 : m 3 1 = -A) (h32 : m 3 2 = 0) (h33 : m 3 3 = A) :
    sumInt 4 (fun su => sumInt 4 (fun sv => m su sv ^ 2)) = 8 * A ^ 2 + 4 * B ^ 2 := by
  simp only [sumInt, Int.zero_add, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]; grind

private theorem sumInt4x4_c1 (m : Nat → Nat → Int) (B : Int)
    (h00 : m 0 0 = 0) (h01 : m 0 1 = B) (h02 : m 0 2 = 0) (h03 : m 0 3 = B)
    (h10 : m 1 0 = B) (h11 : m 1 1 = 0) (h12 : m 1 2 = -B) (h13 : m 1 3 = 0)
    (h20 : m 2 0 = 0) (h21 : m 2 1 = -B) (h22 : m 2 2 = 0) (h23 : m 2 3 = B)
    (h30 : m 3 0 = B) (h31 : m 3 1 = 0) (h32 : m 3 2 = B) (h33 : m 3 3 = 0) :
    sumInt 4 (fun su => sumInt 4 (fun sv => m su sv ^ 2)) = 8 * B ^ 2 := by
  simp only [sumInt, Int.zero_add, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]; grind

private theorem sumInt4x4_c2 (m : Nat → Nat → Int) (B : Int)
    (h00 : m 0 0 = B) (h01 : m 0 1 = 0) (h02 : m 0 2 = B) (h03 : m 0 3 = 0)
    (h10 : m 1 0 = 0) (h11 : m 1 1 = -B) (h12 : m 1 2 = 0) (h13 : m 1 3 = B)
    (h20 : m 2 0 = B) (h21 : m 2 1 = 0) (h22 : m 2 2 = -B) (h23 : m 2 3 = 0)
    (h30 : m 3 0 = 0) (h31 : m 3 1 = B) (h32 : m 3 2 = 0) (h33 : m 3 3 = B) :
    sumInt 4 (fun su => sumInt 4 (fun sv => m su sv ^ 2)) = 8 * B ^ 2 := by
  simp only [sumInt, Int.zero_add, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]; grind

private theorem sumInt4x4_c3 (m : Nat → Nat → Int) (B C : Int)
    (h00 : m 0 0 = B) (h01 : m 0 1 = C) (h02 : m 0 2 = 0) (h03 : m 0 3 = -C)
    (h10 : m 1 0 = C) (h11 : m 1 1 = B) (h12 : m 1 2 = C) (h13 : m 1 3 = 0)
    (h20 : m 2 0 = 0) (h21 : m 2 1 = C) (h22 : m 2 2 = B) (h23 : m 2 3 = C)
    (h30 : m 3 0 = -C) (h31 : m 3 1 = 0) (h32 : m 3 2 = C) (h33 : m 3 3 = B) :
    sumInt 4 (fun su => sumInt 4 (fun sv => m su sv ^ 2)) = 4 * B ^ 2 + 8 * C ^ 2 := by
  simp only [sumInt, Int.zero_add, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]; grind

/-- **STEP 3 (`128 ∣ s2_blk k c`, ALL `k ≥ 7`, ALL `1 ≤ c ≤ Q2 - 2`)**:
    Follows directly from `isMin4_coset_collapse` + `O4_blk_eq_orbit4Entry` + `thm_G_4orbit_matrices`! -/
private theorem s2_blk_div_128 (k c : Nat) (hk : k ≥ 7) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (k - 4) - 2) :
    (128 : Int) ∣ s2_blk k c := by
  let q := k - 4; let Q2 := 2 ^ q
  have hQ_eq : 2 ^ (k - 4) = Q2 := rfl
  rw [hQ_eq] at hc2
  have hc : c < Q2 := by omega
  have hQ8 : 8 ∣ Q2 := ⟨2 ^ (k - 7), by
    show 2 ^ q = 8 * 2 ^ (k - 7); rw [show q = (k - 7) + 3 by omega, Nat.pow_add, Nat.mul_comm]⟩
  -- Express S_blk k c su sv = ∑_{isMin4} O4_blk k c x su sv!
  have hS_O4 : ∀ su sv, S_blk k c su sv = sumInt Q2 (fun x => if isMin4 q c x then O4_blk k c x su sv else 0) := by
    intro su sv
    have h4S : 4 * S_blk k c su sv = sumInt Q2 (fun x => O4_blk k c x su sv) := by
      unfold S_blk O4_blk
      rw [sumInt_add, sumInt_add, sumInt_add]
      have h2 : sumInt Q2 (fun x => f_blk k (x ^^^ c) x su sv) = sumInt Q2 (fun x => f_blk k x (x ^^^ c) su sv) := by
        rw [← sumInt_xor_reindex q c hc (fun x => f_blk k x (x ^^^ c) su sv)]
        exact sumInt_congr (fun x _ => by rw [xor_cancel_right])
      have h3 : sumInt Q2 (fun x => f_blk k (Q2 - 1 - x) (Q2 - 1 - (x ^^^ c)) su sv) =
          sumInt Q2 (fun x => f_blk k x (x ^^^ c) su sv) := by
        rw [← sumInt_rev_q Q2 (fun x => f_blk k x (x ^^^ c) su sv)]
        apply sumInt_congr; intro x hx
        have h1 : (Q2 - 1 - x) ^^^ c = Q2 - 1 - (x ^^^ c) := by
          rw [← xor_pow_sub_one_eq_sub hx, xor_right_comm_g, xor_pow_sub_one_eq_sub (xor_lt_two_pow hx hc)]
        rw [h1]
      have h4 : sumInt Q2 (fun x => f_blk k (Q2 - 1 - (x ^^^ c)) (Q2 - 1 - x) su sv) =
          sumInt Q2 (fun x => f_blk k x (x ^^^ c) su sv) := by
        rw [← h3]; rw [← sumInt_xor_reindex q c hc (fun x => f_blk k (Q2 - 1 - x) (Q2 - 1 - (x ^^^ c)) su sv)]
        exact sumInt_congr (fun x _ => by rw [xor_cancel_right])
      dsimp only [Q2, q] at h2 h3 h4 ⊢
      rw [h2, h3, h4]; omega
    have hinv_c : ∀ x, x < Q2 → O4_blk k c (x ^^^ c) su sv = O4_blk k c x su sv := fun x _ => by
      unfold O4_blk; dsimp only; rw [xor_cancel_right]; omega
    have hinv_Q : ∀ x, x < Q2 → O4_blk k c (x ^^^ (Q2 - 1)) su sv = O4_blk k c x su sv := fun x hx => by
      unfold O4_blk
      have hxc := xor_lt_two_pow hx hc
      have h1 : x ^^^ (Q2 - 1) = Q2 - 1 - x := xor_pow_sub_one_eq_sub hx
      have h2 : (x ^^^ (Q2 - 1)) ^^^ c = Q2 - 1 - (x ^^^ c) := by
        rw [xor_right_comm_g, xor_pow_sub_one_eq_sub hxc]
      have h3 : Q2 - 1 - (Q2 - 1 - x) = x := by omega
      have h4 : Q2 - 1 - (Q2 - 1 - (x ^^^ c)) = x ^^^ c := by omega
      dsimp only [Q2, q] at h1 h2 h3 h4 ⊢
      rw [h2, h1, h3, h4]; omega
    have hcol := isMin4_coset_collapse q c (by omega) hc1 hc2 (fun x => O4_blk k c x su sv) hinv_c hinv_Q
    dsimp only [Q2, q] at hcol h4S ⊢; omega
  -- Count of isMin4 is Q2 / 4, which is EVEN since 8 ∣ Q2!
  have hcnt_even : (2 : Int) ∣ sumInt Q2 (fun x => if isMin4 q c x then (1 : Int) else 0) := by
    have hcol := isMin4_coset_collapse q c (by omega) hc1 hc2 (fun _ => (1 : Int)) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [sumInt_const, Int.mul_one] at hcol
    rcases hQ8 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp only [Q2, q] at ht hcol ⊢
    conv at hcol => lhs; rw [ht]
    push_cast at hcol; omega
  -- Helper: pointwise O4_blk properties from orbit4_matrix_bounds!
  have hO4_pt : ∀ x, x < Q2 →
      let e (su sv : Nat) := O4_blk k c x su sv
      (c % 4 = 0 → (4 : Int) ∣ e 0 0 ∧ (e 0 3 = 4 ∨ e 0 3 = -4) ∧
        e 0 1 = 0 ∧ e 0 2 = -e 0 0 ∧ e 1 0 = 0 ∧ e 1 1 = -e 0 0 ∧ e 1 2 = e 0 3 ∧ e 1 3 = -e 0 0 ∧
        e 2 0 = -e 0 0 ∧ e 2 1 = e 0 3 ∧ e 2 2 = -e 0 0 ∧ e 2 3 = 0 ∧
        e 3 0 = e 0 3 ∧ e 3 1 = -e 0 0 ∧ e 3 2 = 0 ∧ e 3 3 = e 0 0) ∧
      (c % 4 = 1 → (4 : Int) ∣ e 0 1 ∧
        e 0 0 = 0 ∧ e 0 2 = 0 ∧ e 0 3 = e 0 1 ∧ e 1 0 = e 0 1 ∧ e 1 1 = 0 ∧ e 1 2 = -e 0 1 ∧ e 1 3 = 0 ∧
        e 2 0 = 0 ∧ e 2 1 = -e 0 1 ∧ e 2 2 = 0 ∧ e 2 3 = e 0 1 ∧ e 3 0 = e 0 1 ∧ e 3 1 = 0 ∧ e 3 2 = e 0 1 ∧ e 3 3 = 0) ∧
      (c % 4 = 2 → (4 : Int) ∣ e 0 0 ∧
        e 0 1 = 0 ∧ e 0 2 = e 0 0 ∧ e 0 3 = 0 ∧ e 1 0 = 0 ∧ e 1 1 = -e 0 0 ∧ e 1 2 = 0 ∧ e 1 3 = e 0 0 ∧
        e 2 0 = e 0 0 ∧ e 2 1 = 0 ∧ e 2 2 = -e 0 0 ∧ e 2 3 = 0 ∧ e 3 0 = 0 ∧ e 3 1 = e 0 0 ∧ e 3 2 = 0 ∧ e 3 3 = e 0 0) ∧
      (c % 4 = 3 → (e 0 0 = 4 ∨ e 0 0 = -4) ∧ (4 : Int) ∣ e 0 1 ∧
        e 0 2 = 0 ∧ e 0 3 = -e 0 1 ∧ e 1 0 = e 0 1 ∧ e 1 1 = e 0 0 ∧ e 1 2 = e 0 1 ∧ e 1 3 = 0 ∧
        e 2 0 = 0 ∧ e 2 1 = e 0 1 ∧ e 2 2 = e 0 0 ∧ e 2 3 = e 0 1 ∧ e 3 0 = -e 0 1 ∧ e 3 1 = 0 ∧ e 3 2 = e 0 1 ∧ e 3 3 = e 0 0) := by
    intro x hx
    have hmb := orbit4_matrix_bounds (c % 4) (x % 4) (P_mid k x (x ^^^ c))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    dsimp only at hmb ⊢
    have hrew : ∀ su sv, O4_blk k c x su sv = (orbit4Entry (c % 4) (x % 4) (P_mid k x (x ^^^ c)) su sv : Int) - 4 :=
      fun su sv => O4_blk_eq_orbit4Entry k c x su sv hk hc hx
    simp only [hrew]; exact hmb
  -- Helper: lift pointwise zero / eq / neg from O4_blk to S_blk!
  have hS_zero : ∀ su sv, (∀ x, x < Q2 → O4_blk k c x su sv = 0) → S_blk k c su sv = 0 := by
    intro su sv hz; rw [hS_O4]
    have h0 : sumInt Q2 (fun x => if isMin4 q c x then O4_blk k c x su sv else 0) = sumInt Q2 (fun _ => (0 : Int)) :=
      sumInt_congr (fun x hx => by simp only [hz x hx, ite_self])
    rw [h0, sumInt_const]; exact Int.mul_zero _
  have hS_eq : ∀ su1 sv1 su2 sv2, (∀ x, x < Q2 → O4_blk k c x su1 sv1 = O4_blk k c x su2 sv2) →
      S_blk k c su1 sv1 = S_blk k c su2 sv2 := by
    intro su1 sv1 su2 sv2 heq; rw [hS_O4, hS_O4]
    exact sumInt_congr (fun x hx => by rw [heq x hx])
  have hS_neg : ∀ su1 sv1 su2 sv2, (∀ x, x < Q2 → O4_blk k c x su1 sv1 = -O4_blk k c x su2 sv2) →
      S_blk k c su1 sv1 = -S_blk k c su2 sv2 := by
    intro su1 sv1 su2 sv2 hneg; rw [hS_O4, hS_O4]
    have h1 : ∀ n (g : Nat → Int), sumInt n (fun x => -g x) = -sumInt n g := by
      intro n g; induction n with
      | zero => rfl
      | succ m ih => simp only [sumInt, ih]; omega
    rw [← h1]; exact sumInt_congr (fun x hx => by by_cases hm : isMin4 q c x <;> simp [hm, hneg x hx])
  have hS_dvd4 : ∀ su sv, (∀ x, x < Q2 → (4 : Int) ∣ O4_blk k c x su sv) → (4 : Int) ∣ S_blk k c su sv := by
    intro su sv hd; rw [hS_O4]; apply sumInt_dvd; intro x hx
    by_cases hm : isMin4 q c x
    · simp only [hm, ↓reduceIte]; exact hd x hx
    · simp only [hm, ↓reduceIte]; exact ⟨0, by omega⟩
  unfold s2_blk
  rcases (by omega : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3) with hc0 | hc1' | hc2' | hc3
  · rw [sumInt4x4_c0 (S_blk k c) (S_blk k c 0 0) (S_blk k c 0 3) rfl
      (hS_zero 0 1 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.1))
      (hS_neg 0 2 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.1)) rfl
      (hS_zero 1 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.1))
      (hS_neg 1 1 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.1))
      (hS_eq 1 2 0 3 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.1))
      (hS_neg 1 3 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.1))
      (hS_neg 2 0 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.1))
      (hS_eq 2 1 0 3 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.1))
      (hS_neg 2 2 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 2 3 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 0 0 3 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_neg 3 1 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 2 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 3 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))]
    exact s2_template_c0 _ _ (hS_dvd4 0 0 (fun x hx => ((hO4_pt x hx).1 hc0).1))
      (by rw [hS_O4]; exact sum_pm4_even_cnt Q2 (isMin4 q c) _ (fun x hx => ((hO4_pt x hx).1 hc0).2.1) hcnt_even)
  · rw [sumInt4x4_c1 (S_blk k c) (S_blk k c 0 1)
      (hS_zero 0 0 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.1)) rfl
      (hS_zero 0 2 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.1))
      (hS_eq 0 3 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.1))
      (hS_eq 1 0 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.1))
      (hS_zero 1 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.1))
      (hS_neg 1 2 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.1))
      (hS_zero 1 3 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.1))
      (hS_zero 2 0 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.1))
      (hS_neg 2 1 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.1))
      (hS_zero 2 2 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 2 3 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 0 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 2 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 3 (fun x hx => ((hO4_pt x hx).2.1 hc1').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))]
    exact s2_template_c12 _ (hS_dvd4 0 1 (fun x hx => ((hO4_pt x hx).2.1 hc1').1))
  · rw [sumInt4x4_c2 (S_blk k c) (S_blk k c 0 0) rfl
      (hS_zero 0 1 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.1))
      (hS_eq 0 2 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.1))
      (hS_zero 0 3 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.1))
      (hS_zero 1 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.1))
      (hS_neg 1 1 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.1))
      (hS_zero 1 2 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.1))
      (hS_eq 1 3 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.1))
      (hS_eq 2 0 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.1))
      (hS_zero 2 1 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.1))
      (hS_neg 2 2 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 2 3 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 1 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 2 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 3 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))]
    exact s2_template_c12 _ (hS_dvd4 0 0 (fun x hx => ((hO4_pt x hx).2.2.1 hc2').1))
  · rw [sumInt4x4_c3 (S_blk k c) (S_blk k c 0 0) (S_blk k c 0 1) rfl rfl
      (hS_zero 0 2 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.1))
      (hS_neg 0 3 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.1))
      (hS_eq 1 0 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.1))
      (hS_eq 1 1 0 0 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.1))
      (hS_eq 1 2 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.1))
      (hS_zero 1 3 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.1))
      (hS_zero 2 0 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.1))
      (hS_eq 2 1 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.1))
      (hS_eq 2 2 0 0 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 2 3 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_neg 3 0 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_zero 3 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 2 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS_eq 3 3 0 0 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))]
    exact s2_template_c3 _ _
      (by rw [hS_O4]; exact sum_pm4_even_cnt Q2 (isMin4 q c) _ (fun x hx => ((hO4_pt x hx).2.2.2 hc3).1) hcnt_even)
      (hS_dvd4 0 1 (fun x hx => ((hO4_pt x hx).2.2.2 hc3).2.1))

-- ============================================================================
-- SECTION 4: `c = 0` + `K4_blk` + `Phi_mod4_eq_one` → `odd_sqdiff_00_div_8K`!
-- ============================================================================

/-- Exact evaluation of `K4_blk k x y` via `thm_G_K4_mid` (`ALL k ≥ 7`, `x, y < Q2`)! -/
private theorem K4_blk_exact (k x y : Nat) (hk : k ≥ 7) (hx : x < 2 ^ (k - 4)) (hy : y < 2 ^ (k - 4)) :
    K4_blk k x y = -8 + 16 * ((((P_mid k x y + 8 - x % 4 - y % 4) % 4) / 2) % 2 : Nat) := by
  let q := k - 4; let Q2 := 2 ^ q
  have hQ4 : 4 ∣ Q2 := ⟨2 ^ (k - 6), by
    show 2 ^ q = 4 * 2 ^ (k - 6); rw [show q = (k - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hxb : (Q2 - 1 - x) % 4 = 3 - x % 4 := by rcases hQ4 with ⟨t, ht⟩; dsimp only [Q2, q] at ht ⊢; omega
  have hyb : (Q2 - 1 - y) % 4 = 3 - y % 4 := by rcases hQ4 with ⟨t, ht⟩; dsimp only [Q2, q] at ht ⊢; omega
  have hPp : P_mid k (Q2 - 1 - x) (Q2 - 1 - y) = (P_mid k x y + 16 - 2 - 2 * (x % 4) - 2 * (y % 4)) % 8 := by
    rw [P_mid_comp_both k x y hk hx hy]; congr 1; omega
  have hK := thm_G_K4_mid (x % 4) (y % 4) (P_mid k x y)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold check_K4_mid_state at hK; dsimp only at hK; rw [beq_iff_eq] at hK
  have hK4_eq : K4_blk k x y =
      (sumNat 4 (fun su => sumNat 4 (fun sv =>
        let b1 := (((P_mid k x y + su * (1 + 2 * (y % 4)) + sv * (1 + 2 * (x % 4))) % 8) / 4) % 2
        let b2 := ((((P_mid k x y + 16 - 2 - 2 * (x % 4) - 2 * (y % 4)) % 8 + su * (1 + 2 * (3 - y % 4)) + sv * (1 + 2 * (3 - x % 4))) % 8) / 4) % 2
        if b1 == b2 then 2 else 0)) : Int) - 16 := by
    unfold K4_blk f_blk
    rw [← sumInt_nat_cast 4]
    have h16 : (16 : Int) = sumInt 4 (fun _ => sumInt 4 (fun _ => (1 : Int))) := by decide
    conv => rhs; arg 2; rw [h16]
    rw [← sumInt_sub]; apply sumInt_congr; intro su _
    rw [← sumInt_nat_cast 4, ← sumInt_sub]; apply sumInt_congr; intro sv _
    rw [multBit_shift_Q2_local k x y su sv hk,
        multBit_shift_Q2_local k (Q2 - 1 - x) (Q2 - 1 - y) su sv hk,
        hPp, hxb, hyb]
    let a1 := (((P_mid k x y + su * (1 + 2 * (y % 4)) + sv * (1 + 2 * (x % 4))) % 8) / 4) % 2
    let a2 := ((((P_mid k x y + 16 - 2 - 2 * (x % 4) - 2 * (y % 4)) % 8 + su * (1 + 2 * (3 - y % 4)) + sv * (1 + 2 * (3 - x % 4))) % 8) / 4) % 2
    have ha1 : a1 = 0 ∨ a1 = 1 := by dsimp only [a1]; omega
    have ha2 : a2 = 0 ∨ a2 = 1 := by dsimp only [a2]; omega
    change signBit a1 * signBit a2 = ((if a1 == a2 then (2 : Nat) else (0 : Nat) : Nat) : Int) - 1
    rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;> simp [h1, h2, signBit]
  rw [hK4_eq, hK]
  rcases Nat.mod_two_eq_zero_or_one ((P_mid k x y + 8 - x % 4 - y % 4) % 4 / 2) with hb | hb <;>
    simp [hb]

/-- Exact symmetry `bexp(x, Q2 - 1 - y) = bexp(x, y)` (`ALL k ≥ 7`, `x, y < Q2`)! -/
private theorem bexp_comp_y (k x y : Nat) (hk : k ≥ 7) (_hx : x < 2 ^ (k - 4)) (hy : y < 2 ^ (k - 4)) :
    (((P_mid k x (2 ^ (k - 4) - 1 - y) + 8 - x % 4 - (2 ^ (k - 4) - 1 - y) % 4) % 4) / 2) % 2 =
    (((P_mid k x y + 8 - x % 4 - y % 4) % 4) / 2) % 2 := by
  let q := k - 4; let Q2 := 2 ^ q; let S := 2 ^ (k - 3)
  have h2Q : 2 * Q2 = S := by
    show 2 * 2 ^ (k - 4) = 2 ^ (k - 3); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hSpos : 0 < S := Nat.two_pow_pos _
  have hQ4 : 4 ∣ Q2 := ⟨2 ^ (k - 6), by
    show 2 ^ q = 4 * 2 ^ (k - 6); rw [show q = (k - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hyb : (Q2 - 1 - y) % 4 = 3 - y % 4 := by rcases hQ4 with ⟨t, ht⟩; dsimp only [Q2, q] at ht ⊢; omega
  have hrem_pos : 0 < ((1 + 2 * x) * (1 + 2 * y)) % S := by
    have hodd : ((1 + 2 * x) * (1 + 2 * y)) % 2 = 1 := by
      have h1 : (1 + 2 * x) % 2 = 1 := by omega
      have h2 : (1 + 2 * y) % 2 = 1 := by omega
      rw [Nat.mul_mod, h1, h2]
    have h2S : 2 ∣ S := ⟨Q2, h2Q.symm⟩
    rcases h2S with ⟨t, ht⟩
    have : (((1 + 2 * x) * (1 + 2 * y)) % S) % 2 = 1 := by rw [ht, Nat.mod_mul_right_mod]; exact hodd
    omega
  have hident : (1 + 2 * x) * (1 + 2 * (Q2 - 1 - y)) + (1 + 2 * x) * (1 + 2 * y) = S * (1 + 2 * x) := by
    have : (1 + 2 * (Q2 - 1 - y)) + (1 + 2 * y) = S := by dsimp only [Q2, q] at h2Q ⊢; omega
    rw [← Nat.mul_add, this, Nat.mul_comm]
  have hdiv : ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) / S + ((1 + 2 * x) * (1 + 2 * y)) / S + 1 = 1 + 2 * x := by
    have hA := Nat.div_add_mod ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) S
    have hB := Nat.div_add_mod ((1 + 2 * x) * (1 + 2 * y)) S
    have hremA : ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S < S := Nat.mod_lt _ hSpos
    have hremB : ((1 + 2 * x) * (1 + 2 * y)) % S < S := Nat.mod_lt _ hSpos
    have hsum_rem : ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S = S := by
      have htot : S * (((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) / S + ((1 + 2 * x) * (1 + 2 * y)) / S) +
          (((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S) = S * (1 + 2 * x) := by
        rw [Nat.mul_add]; omega
      have hmod0 : (((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S) % S = 0 := by
        have := congrArg (· % S) htot
        rw [Nat.mul_add_mod, Nat.mul_mod_right] at this; exact this
      by_cases hlt1 : ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S < S
      · rw [Nat.mod_eq_of_lt hlt1] at hmod0; omega
      · have hsub : (((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S) % S =
            ((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) % S + ((1 + 2 * x) * (1 + 2 * y)) % S - S := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsub] at hmod0; omega
    have htot2 : S * (((1 + 2 * x) * (1 + 2 * (Q2 - 1 - y))) / S + ((1 + 2 * x) * (1 + 2 * y)) / S + 1) =
        S * (1 + 2 * x) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    exact Nat.eq_of_mul_eq_mul_left hSpos htot2
  have hP_rel : (P_mid k x (Q2 - 1 - y) + P_mid k x y) % 4 = (2 * (x % 4)) % 4 := by
    dsimp only [S] at hdiv; unfold P_mid; omega
  dsimp only [Q2, q] at hyb hP_rel ⊢; rw [hyb]; omega

/-- Exact pointwise folding `bexp k x y = bk2Shift k ((2*(M-1-x)+1)*(2*(M-1-y)+1))` (`k ≥ 7`, `x, y < M`)! -/
private theorem bexp_eq_bk2Shift_rev (k x y : Nat) (hk : k ≥ 7)
    (hx : x < 2 ^ (k - 5)) (hy : y < 2 ^ (k - 5)) :
    (((P_mid k x y + 8 - x % 4 - y % 4) % 4) / 2) % 2 =
    bk2Shift k ((2 * (2 ^ (k - 5) - 1 - x) + 1) * (2 * (2 ^ (k - 5) - 1 - y) + 1)) := by
  let M := 2 ^ (k - 5); let Q2 := 2 ^ (k - 4); let S := 2 ^ (k - 3)
  have hQ2M : Q2 = 2 * M := by
    show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); rw [show k - 4 = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hS2Q : S = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hSpos : 0 < S := Nat.two_pow_pos _
  have hQ2_sq : 4 * S ∣ Q2 * Q2 := by
    refine ⟨2 ^ (k - 7), ?_⟩
    show 2 ^ (k - 4) * 2 ^ (k - 4) = 4 * 2 ^ (k - 3) * 2 ^ (k - 7)
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have ha : 2 * (M - 1 - x) + 1 = Q2 - (1 + 2 * x) := by omega
  have hb : 2 * (M - 1 - y) + 1 = Q2 - (1 + 2 * y) := by omega
  have hle1 : 1 + 2 * x ≤ Q2 := by omega
  have hle2 : 1 + 2 * y ≤ Q2 := by omega
  have hident : (Q2 - (1 + 2 * x)) * (Q2 - (1 + 2 * y)) + S + S * (x + y) =
      Q2 * Q2 + (1 + 2 * x) * (1 + 2 * y) := by
    have h1 : Q2 = (Q2 - (1 + 2 * x)) + (1 + 2 * x) := (Nat.sub_add_cancel hle1).symm
    have h2 : Q2 = (Q2 - (1 + 2 * y)) + (1 + 2 * y) := (Nat.sub_add_cancel hle2).symm
    have he : Q2 * Q2 = ((Q2 - (1 + 2 * x)) + (1 + 2 * x)) * ((Q2 - (1 + 2 * y)) + (1 + 2 * y)) := by
      conv => lhs; arg 1; rw [h1]
      conv => lhs; arg 2; rw [h2]
    have h3 : Q2 * (1 + 2 * x) = ((Q2 - (1 + 2 * y)) + (1 + 2 * y)) * (1 + 2 * x) := by
      conv => lhs; arg 1; rw [h2]
    have h4 : Q2 * (1 + 2 * y) = ((Q2 - (1 + 2 * x)) + (1 + 2 * x)) * (1 + 2 * y) := by
      conv => lhs; arg 1; rw [h1]
    have hS_xy : S + S * (x + y) = Q2 * ((1 + 2 * x) + (1 + 2 * y)) := by rw [hS2Q]; grind
    grind
  rcases hQ2_sq with ⟨tQ, htQ⟩
  have hdiv : ((Q2 - (1 + 2 * x)) * (Q2 - (1 + 2 * y)) + S) / S + (x + y) =
      4 * tQ + ((1 + 2 * x) * (1 + 2 * y)) / S := by
    have hL := Nat.add_mul_div_left ((Q2 - (1 + 2 * x)) * (Q2 - (1 + 2 * y)) + S) (x + y) hSpos
    have hR := Nat.add_mul_div_left ((1 + 2 * x) * (1 + 2 * y)) (4 * tQ) hSpos
    rw [Nat.add_comm ((1 + 2 * x) * (1 + 2 * y)), show S * (4 * tQ) = Q2 * Q2 by rw [htQ]; grind] at hR
    rw [← hL, hident, hR]; omega
  unfold bk2Shift bit P_mid
  rw [ha, hb, show 2 ^ (k - 2) = S * 2 by
    show 2 ^ (k - 2) = 2 ^ (k - 3) * 2; rw [show k - 2 = (k - 3) + 1 by omega, Nat.pow_succ]]
  rw [← Nat.div_div_eq_div_mul]
  change (((((1 + 2 * x) * (1 + 2 * y)) / S % 8 + 8 - x % 4 - y % 4) % 4) / 2) % 2 =
    ((((Q2 - (1 + 2 * x)) * (Q2 - (1 + 2 * y)) + S) / S) / 2) % 2
  omega

/-- Exact `S_blk k 0 0 3` square-bit formula (`ALL k ≥ 7`, `x < M = 2^(k-5)`)! -/
private theorem multBit_S3_eq_sq_rev (k x : Nat) (hk : k ≥ 7) (hx : x < 2 ^ (k - 5)) :
    multBit (k - 1) x (x + 2 ^ (k - 4) * 3) =
    if k = 7 then bit (k - 1) ((2 * (2 ^ (k - 5) - 1 - x) + 1) * (2 * (2 ^ (k - 5) - 1 - x) + 1))
    else 1 - bit (k - 1) ((2 * (2 ^ (k - 5) - 1 - x) + 1) * (2 * (2 ^ (k - 5) - 1 - x) + 1)) := by
  let M := 2 ^ (k - 5); let Q2 := 2 ^ (k - 4); let S := 2 ^ (k - 3)
  have hQ2M : Q2 = 2 * M := by
    show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); rw [show k - 4 = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hS2Q : S = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h4S : 4 * S = 2 ^ (k - 1) := by
    show 4 * 2 ^ (k - 3) = 2 ^ (k - 1); rw [show k - 1 = (k - 3) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have h8S : 8 * S = 2 ^ k := by
    show 8 * 2 ^ (k - 3) = 2 ^ k; conv => rhs; rw [show k = (k - 3) + 3 by omega, Nat.pow_add, Nat.mul_comm]
  let r := 1 + 2 * x
  have hr_le : r ≤ Q2 := by omega
  have ha : 2 * (M - 1 - x) + 1 = Q2 - r := by omega
  have h1 : (1 + 2 * x) * (1 + 2 * (x + Q2 * 3)) = r * r + 3 * S * r := by
    have : 1 + 2 * (x + Q2 * 3) = r + 3 * S := by rw [hS2Q]; dsimp only [r]; omega
    rw [this]; dsimp only [r]; grind
  have h2 : (Q2 - r) * (Q2 - r) + S * r = Q2 * Q2 + r * r := by
    have hq : Q2 = (Q2 - r) + r := (Nat.sub_add_cancel hr_le).symm
    have hsq : Q2 * Q2 = ((Q2 - r) + r) * ((Q2 - r) + r) := by
      conv => lhs; arg 1; rw [hq]
      conv => lhs; arg 2; rw [hq]
    have hSr : S * r = 2 * ((Q2 - r) + r) * r := by
      rw [hS2Q]; conv => lhs; arg 1; arg 2; rw [hq]
    grind
  have h3 : (r * r + 3 * S * r) + Q2 * Q2 = (Q2 - r) * (Q2 - r) + 4 * S * r := by
    have hSr4 : 3 * S * r + S * r = 4 * S * r := by grind
    omega
  have h4Sr_mod : (4 * S * r) % 2 ^ k = 2 ^ (k - 1) := by
    rw [h4S, show r = 2 * x + 1 by omega, Nat.mul_add, Nat.mul_one,
        show 2 ^ (k - 1) * (2 * x) = 2 ^ k * x by
          conv => rhs; arg 1; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
          grind,
        Nat.mul_add_mod]
    have hlt : 2 ^ (k - 1) < 2 ^ k := by
      conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
      have := Nat.two_pow_pos (k - 1); omega
    exact Nat.mod_eq_of_lt hlt
  unfold multBit
  rw [ha, show 2 * x + 1 = 1 + 2 * x by omega,
      show 2 * (x + 2 ^ (k - 4) * 3) + 1 = 1 + 2 * (x + Q2 * 3) by omega, h1]
  rw [← bit_mod_two_pow (p := k) (by omega) (n := r * r + 3 * S * r),
      ← bit_mod_two_pow (p := k) (by omega) (n := (Q2 - r) * (Q2 - r))]
  by_cases hk7 : k = 7
  · subst hk7; simp only [↓reduceIte]
    have hQ2_64 : Q2 * Q2 = 64 := rfl
    have h2k_128 : 2 ^ 7 = 128 := rfl
    have hmod_eq : (r * r + 3 * S * r) % 128 = ((Q2 - r) * (Q2 - r)) % 128 := by
      have hm := congrArg (· % 128) h3
      rw [hQ2_64, Nat.add_mod, Nat.add_mod ((Q2 - r) * (Q2 - r)), h4Sr_mod] at hm
      omega
    rw [h2k_128, hmod_eq]
  · simp only [hk7, ↓reduceIte]
    have hQ2_dvd : 2 ^ k ∣ Q2 * Q2 := by
      refine ⟨2 ^ (k - 8), ?_⟩
      show 2 ^ (k - 4) * 2 ^ (k - 4) = 2 ^ k * 2 ^ (k - 8)
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rcases hQ2_dvd with ⟨t, ht⟩
    have hmod_flip : (r * r + 3 * S * r) % 2 ^ k = (((Q2 - r) * (Q2 - r)) % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k := by
      have hm := congrArg (· % 2 ^ k) h3
      rw [ht, Nat.add_mul_mod_self_left, Nat.add_mod ((Q2 - r) * (Q2 - r)), h4Sr_mod] at hm
      exact hm
    rw [hmod_flip]; unfold bit
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    let Z := ((Q2 - r) * (Q2 - r)) % 2 ^ k
    have hZ_lt : Z < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    change ((Z + 2 ^ (k - 1)) % 2 ^ k) / 2 ^ (k - 1) % 2 = 1 - Z / 2 ^ (k - 1) % 2
    by_cases hlo : Z < 2 ^ (k - 1)
    · have hadd_lt : Z + 2 ^ (k - 1) < 2 ^ k := by omega
      rw [Nat.mod_eq_of_lt hadd_lt, Nat.div_eq_of_lt hlo,
          show Z + 2 ^ (k - 1) = Z + 2 ^ (k - 1) * 1 by omega,
          add_mul_pow_div hlo]
    · have hsub : (Z + 2 ^ (k - 1)) % 2 ^ k = Z - 2 ^ (k - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), show Z + 2 ^ (k - 1) - 2 ^ k = Z - 2 ^ (k - 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub, Nat.div_eq_of_lt (by omega : Z - 2 ^ (k - 1) < 2 ^ (k - 1)),
          show Z = (Z - 2 ^ (k - 1)) + 2 ^ (k - 1) * 1 by omega,
          add_mul_pow_div (by omega)]

private theorem c0_K4_combine_256 (S0 t3 r2 bk2 Q2 : Int)
    (hS0 : S0 % 4 = 2) (ht3 : t3 % 2 = r2 % 2) (hPhi : (bk2 + 2 * r2) % 4 = 1) (hQ8 : (8 : Int) ∣ Q2) :
    (256 : Int) ∣ (2 * (8 * S0 ^ 2 + 4 * (4 * t3) ^ 2) - (-8 * (Q2 * Q2) + 64 * bk2)) := by
  have hS0_sq : (16 * S0 ^ 2) % 256 = 64 := by
    have h1 : S0 = 4 * (S0 / 4) + 2 := by omega
    let a := S0 / 4
    have h2 : S0 = 4 * a + 2 := h1
    have h3 : 16 * S0 ^ 2 = 256 * (a ^ 2 + a) + 64 := by rw [h2]; grind
    rw [h3]; omega
  have ht3_sq : (128 * t3 ^ 2) % 256 = (128 * r2) % 256 := by
    rcases (by omega : r2 % 2 = 0 ∨ r2 % 2 = 1) with hr | hr
    · have : t3 = 2 * (t3 / 2) := by omega
      have : 128 * t3 ^ 2 = 256 * (2 * (t3 / 2) ^ 2) := by rw [this]; grind
      omega
    · have : t3 = 2 * (t3 / 2) + 1 := by omega
      have : 128 * t3 ^ 2 = 256 * (2 * (t3 / 2) ^ 2 + 2 * (t3 / 2)) + 128 := by rw [this]; grind
      omega
  have h8Q : (256 : Int) ∣ (8 * (Q2 * Q2)) := by
    rcases hQ8 with ⟨u, hu⟩; exact ⟨2 * u * u, by rw [hu]; grind⟩
  have h128 : 2 * (8 * S0 ^ 2 + 4 * (4 * t3) ^ 2) = 16 * S0 ^ 2 + 128 * t3 ^ 2 := by grind
  rw [h128]
  rcases h8Q with ⟨qQ, hqQ⟩
  have hneg : -8 * (Q2 * Q2) = -(256 * qQ) := by rw [← hqQ]; omega
  apply Int.dvd_of_emod_eq_zero; rw [hneg]; omega

/-- **STEP 4 (`256 ∣ (2 * s2_blk k 0 - ∑ K4_blk)`, ALL `k ≥ 7`)**:
    Chains `b_sq_odd_all`, `multBit_S3_eq_sq_rev`, `K4_blk_exact`, `bexp_comp_y`,
    `bexp_eq_bk2Shift_rev`, and `Phi_mod4_eq_one`! -/
private theorem c0_sub_K4_div_256 (k : Nat) (hk : k ≥ 7) :
    let Q2 := 2 ^ (k - 4)
    (256 : Int) ∣ (2 * s2_blk k 0 - sumInt Q2 (fun x => sumInt Q2 (fun y => K4_blk k x y))) := by
  dsimp only
  let q := k - 4; let Q2 := 2 ^ q; let M := 2 ^ (k - 5)
  have hQ2M : Q2 = 2 * M := by
    show 2 ^ q = 2 * 2 ^ (k - 5); rw [show q = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hQ8 : 8 ∣ Q2 := ⟨2 ^ (k - 7), by
    show 2 ^ q = 8 * 2 ^ (k - 7); rw [show q = (k - 7) + 3 by omega, Nat.pow_add, Nat.mul_comm]⟩
  have hM4 : 4 ∣ M := ⟨2 ^ (k - 7), by
    show 2 ^ (k - 5) = 4 * 2 ^ (k - 7); rw [show k - 5 = (k - 7) + 2 by omega, Nat.pow_add, Nat.mul_comm]⟩
  -- Part A: c = 0 matrix template via O4_blk k 0!
  have h2S0 : ∀ su sv, 2 * S_blk k 0 su sv = sumInt M (fun x => O4_blk k 0 x su sv) := by
    intro su sv
    unfold S_blk O4_blk; simp only [Nat.xor_zero]
    rw [show 2 ^ (k - 4) = 2 * M from hQ2M, sumInt_double]
    have hrev : sumInt M (fun x => f_blk k (M + x) (M + x) su sv) =
        sumInt M (fun x => f_blk k (Q2 - 1 - x) (Q2 - 1 - x) su sv) := by
      rw [← sumInt_rev_q M]
      exact sumInt_congr (fun x hx => by rw [show M + (M - 1 - x) = Q2 - 1 - x by omega])
    rw [sumInt_add, hrev, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro x _; dsimp only [Q2, q] at hQ2M ⊢; rw [← hQ2M]; omega
  have hO4_0 : ∀ x, x < M →
      let e (su sv : Nat) := O4_blk k 0 x su sv
      (e 0 3 = 4 ∨ e 0 3 = -4) ∧
      e 0 1 = 0 ∧ e 0 2 = -e 0 0 ∧ e 1 0 = 0 ∧ e 1 1 = -e 0 0 ∧ e 1 2 = e 0 3 ∧ e 1 3 = -e 0 0 ∧
      e 2 0 = -e 0 0 ∧ e 2 1 = e 0 3 ∧ e 2 2 = -e 0 0 ∧ e 2 3 = 0 ∧
      e 3 0 = e 0 3 ∧ e 3 1 = -e 0 0 ∧ e 3 2 = 0 ∧ e 3 3 = e 0 0 := by
    intro x hx
    have hmb := (orbit4_matrix_bounds 0 (x % 4) (P_mid k x (x ^^^ 0))
      (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).1 rfl
    dsimp only at hmb ⊢
    have hrew : ∀ su sv, O4_blk k 0 x su sv = (orbit4Entry 0 (x % 4) (P_mid k x (x ^^^ 0)) su sv : Int) - 4 :=
      fun su sv => O4_blk_eq_orbit4Entry k 0 x su sv hk (Nat.two_pow_pos _) (by dsimp only [Q2, q] at hQ2M; omega)
    simp only [hrew]; exact hmb.2
  have hS0_zero : ∀ su sv, (∀ x, x < M → O4_blk k 0 x su sv = 0) → S_blk k 0 su sv = 0 := by
    intro su sv hz; have h := h2S0 su sv
    rw [sumInt_congr (fun x hx => hz x hx), sumInt_const] at h; omega
  have hS0_eq : ∀ su1 sv1 su2 sv2, (∀ x, x < M → O4_blk k 0 x su1 sv1 = O4_blk k 0 x su2 sv2) →
      S_blk k 0 su1 sv1 = S_blk k 0 su2 sv2 := by
    intro su1 sv1 su2 sv2 heq; have h1 := h2S0 su1 sv1; have h2 := h2S0 su2 sv2
    rw [sumInt_congr (fun x hx => heq x hx)] at h1; omega
  have hS0_neg : ∀ su1 sv1 su2 sv2, (∀ x, x < M → O4_blk k 0 x su1 sv1 = -O4_blk k 0 x su2 sv2) →
      S_blk k 0 su1 sv1 = -S_blk k 0 su2 sv2 := by
    intro su1 sv1 su2 sv2 hneg; have h1 := h2S0 su1 sv1; have h2 := h2S0 su2 sv2
    have hneg_s : ∀ n (g : Nat → Int), sumInt n (fun x => -g x) = -sumInt n g := by
      intro n g; induction n with
      | zero => rfl
      | succ m ih => simp only [sumInt, ih]; omega
    rw [sumInt_congr (fun x hx => hneg x hx), hneg_s] at h1; omega
  have hs2_0 : s2_blk k 0 = 8 * S_blk k 0 0 0 ^ 2 + 4 * S_blk k 0 0 3 ^ 2 := by
    unfold s2_blk
    exact sumInt4x4_c0 (S_blk k 0) (S_blk k 0 0 0) (S_blk k 0 0 3) rfl
      (hS0_zero 0 1 (fun x hx => (hO4_0 x hx).2.1))
      (hS0_neg 0 2 0 0 (fun x hx => (hO4_0 x hx).2.2.1)) rfl
      (hS0_zero 1 0 (fun x hx => (hO4_0 x hx).2.2.2.1))
      (hS0_neg 1 1 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.1))
      (hS0_eq 1 2 0 3 (fun x hx => (hO4_0 x hx).2.2.2.2.2.1))
      (hS0_neg 1 3 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.1))
      (hS0_neg 2 0 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.1))
      (hS0_eq 2 1 0 3 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.1))
      (hS0_neg 2 2 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.1))
      (hS0_zero 2 3 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.2.1))
      (hS0_eq 3 0 0 3 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.2.2.1))
      (hS0_neg 3 1 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS0_zero 3 2 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hS0_eq 3 3 0 0 (fun x hx => (hO4_0 x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2))
  -- S_blk k 0 0 0 = Q2 - 2 * b_sq k => S_blk k 0 0 0 % 4 = 2!
  have hS00_mod4 : S_blk k 0 0 0 % 4 = 2 := by
    have hS00_eq : S_blk k 0 0 0 = (Q2 : Int) - 2 * (b_sq k : Int) := by
      unfold S_blk f_blk b_sq
      rw [← sumInt_nat_cast, ← sumInt_mul_left]
      have hQ : (Q2 : Int) = sumInt Q2 (fun _ => (1 : Int)) := by rw [sumInt_const, Int.mul_one]
      conv => rhs; arg 1; rw [hQ]
      rw [← sumInt_sub]; apply sumInt_congr; intro x _
      simp only [Nat.xor_zero, Nat.mul_zero, Nat.add_zero]
      unfold multBit signBit
      rcases Nat.mod_two_eq_zero_or_one (((2 * x + 1) * (2 * x + 1)) / 2 ^ (k - 1)) with hb | hb <;>
        unfold bit <;> simp [hb]
    have hbsq := b_sq_odd_all k (by omega)
    rcases hQ8 with ⟨t, ht⟩
    rw [hS00_eq, ht]; omega
  -- S_blk k 0 0 3 = 4 * t3 with t3 % 2 = r2_sum % 2!
  let r2_sum : Nat := sumNat M (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)))
  have hS03_eq : ∃ t3 : Int, S_blk k 0 0 3 = 4 * t3 ∧ t3 % 2 = (r2_sum : Int) % 2 := by
    have hf_pair : ∀ x, x < M → f_blk k (Q2 - 1 - x) (Q2 - 1 - x) 0 3 = f_blk k x x 0 3 := by
      intro x hx
      have hA3 := (hO4_0 x hx).1
      unfold O4_blk at hA3; simp only [Nat.xor_zero] at hA3
      rcases signBit_cases (multBit (k - 1) (x + Q2 * 0) (x + Q2 * 3)) with h1 | h1 <;>
      rcases signBit_cases (multBit (k - 1) (Q2 - 1 - x + Q2 * 0) (Q2 - 1 - x + Q2 * 3)) with h2 | h2
      all_goals
        change f_blk k x x 0 3 = _ at h1
        change f_blk k (Q2 - 1 - x) (Q2 - 1 - x) 0 3 = _ at h2
        rw [h1, h2] at hA3
        rw [h1, h2]
      all_goals omega
    have hS3_M : S_blk k 0 0 3 = 2 * sumInt M (fun x => f_blk k x x 0 3) := by
      have h := h2S0 0 3
      have hO : sumInt M (fun x => O4_blk k 0 x 0 3) = 4 * sumInt M (fun x => f_blk k x x 0 3) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro x hx
        unfold O4_blk; simp only [Nat.xor_zero]; rw [hf_pair x hx]; omega
      rw [hO] at h; omega
    have hM_sum : sumInt M (fun x => f_blk k x x 0 3) =
        if k = 7 then (M : Int) - 2 * (r2_sum : Int) else 2 * (r2_sum : Int) - (M : Int) := by
      have hrev : sumInt M (fun x => f_blk k x x 0 3) =
          sumInt M (fun x =>
            if k = 7 then 1 - 2 * (bit (k - 1) ((2 * (M - 1 - x) + 1) * (2 * (M - 1 - x) + 1)) : Int)
            else 2 * (bit (k - 1) ((2 * (M - 1 - x) + 1) * (2 * (M - 1 - x) + 1)) : Int) - 1) := by
        apply sumInt_congr; intro x hx
        unfold f_blk; simp only [Nat.mul_zero, Nat.add_zero]
        rw [multBit_S3_eq_sq_rev k x hk hx]
        let v := bit (k - 1) ((2 * (M - 1 - x) + 1) * (2 * (M - 1 - x) + 1))
        have hv : v = 0 ∨ v = 1 := by dsimp only [v]; unfold bit; omega
        change signBit (if k = 7 then v else 1 - v) = if k = 7 then 1 - 2 * (v : Int) else 2 * (v : Int) - 1
        by_cases hk7 : k = 7 <;> rcases hv with hv | hv <;> simp [hk7, hv, signBit]
      rw [hrev, sumInt_rev_q M (fun i =>
        if k = 7 then 1 - 2 * (bit (k - 1) ((2 * i + 1) * (2 * i + 1)) : Int)
        else 2 * (bit (k - 1) ((2 * i + 1) * (2 * i + 1)) : Int) - 1)]
      by_cases hk7 : k = 7
      · simp only [show (k = 7) = True from eq_true hk7, ↓reduceIte]
        rw [sumInt_sub, sumInt_const, Int.mul_one, sumInt_mul_left, sumInt_nat_cast]
      · simp only [show (k = 7) = False from eq_false hk7, ↓reduceIte]
        rw [sumInt_sub, sumInt_const, Int.mul_one, sumInt_mul_left, sumInt_nat_cast]
    rcases hM4 with ⟨tM, htM⟩
    by_cases hk7 : k = 7
    · rw [hM_sum] at hS3_M; simp only [show (k = 7) = True from eq_true hk7, ↓reduceIte] at hS3_M
      exact ⟨2 * (tM : Int) - (r2_sum : Int), by rw [hS3_M, htM]; omega, by omega⟩
    · rw [hM_sum] at hS3_M; simp only [show (k = 7) = False from eq_false hk7, ↓reduceIte] at hS3_M
      exact ⟨(r2_sum : Int) - 2 * (tM : Int), by rw [hS3_M, htM]; omega, by omega⟩
  -- Part B: ∑_{x, y < Q2} K4_blk k x y = -8 * Q2^2 + 64 * bk2_sum!
  let bk2_sum : Nat := sumNat M (fun i => sumNat M (fun j => bk2Shift k ((2 * i + 1) * (2 * j + 1))))
  have hK4_tot : sumInt Q2 (fun x => sumInt Q2 (fun y => K4_blk k x y)) =
      -8 * ((Q2 : Int) * (Q2 : Int)) + 64 * (bk2_sum : Int) := by
    rw [sumInt_congr (fun x hx => sumInt_congr (fun y hy => K4_blk_exact k x y hk hx hy))]
    rw [sumInt_congr (fun x _ => by rw [sumInt_add, sumInt_const, sumInt_mul_left]),
        sumInt_add, sumInt_const, sumInt_mul_left]
    congr 1
    · grind
    · let bexp (x y : Nat) : Int := ((((P_mid k x y + 8 - x % 4 - y % 4) % 4) / 2) % 2 : Nat)
      have hb_sym : ∀ x y, bexp y x = bexp x y := fun x y => by
        dsimp only [bexp]; unfold P_mid; rw [Nat.mul_comm (1 + 2 * y)]; congr 3; omega
      have hb_comp_y : ∀ x y, x < Q2 → y < Q2 → bexp x (Q2 - 1 - y) = bexp x y := fun x y hx hy => by
        dsimp only [bexp]; exact congrArg Int.ofNat (bexp_comp_y k x y hk hx hy)
      have hb_comp_x : ∀ x y, x < Q2 → y < Q2 → bexp (Q2 - 1 - x) y = bexp x y := fun x y hx hy => by
        rw [hb_sym, hb_comp_y y x hy hx, hb_sym]
      have hfold_y : ∀ x, x < Q2 → sumInt Q2 (fun y => bexp x y) = 2 * sumInt M (fun y => bexp x y) := by
        intro x hx; rw [hQ2M, sumInt_double, sumInt_add]
        have hrev : sumInt M (fun y => bexp x (M + y)) = sumInt M (fun y => bexp x y) := by
          rw [← sumInt_rev_q M]; apply sumInt_congr; intro y hy
          rw [show M + (M - 1 - y) = Q2 - 1 - y by omega]; exact hb_comp_y x y hx (by omega)
        change sumInt M (fun y => bexp x y) + sumInt M (fun y => bexp x (M + y)) = 2 * sumInt M (fun y => bexp x y)
        rw [hrev]; omega
      have hfold_x : sumInt Q2 (fun x => sumInt M (fun y => bexp x y)) =
          2 * sumInt M (fun x => sumInt M (fun y => bexp x y)) := by
        rw [hQ2M, sumInt_double, sumInt_add]
        have hrev : sumInt M (fun x => sumInt M (fun y => bexp (M + x) y)) =
            sumInt M (fun x => sumInt M (fun y => bexp x y)) := by
          rw [← sumInt_rev_q M]; apply sumInt_congr; intro x hx; apply sumInt_congr; intro y hy
          rw [show M + (M - 1 - x) = Q2 - 1 - x by omega]; exact hb_comp_x x y (by omega) (by omega)
        rw [hrev]; omega
      have hM_bk2 : sumInt M (fun x => sumInt M (fun y => bexp x y)) = (bk2_sum : Int) := by
        have hpt : ∀ x y, x < M → y < M →
            bexp x y = (bk2Shift k ((2 * (M - 1 - x) + 1) * (2 * (M - 1 - y) + 1)) : Int) := fun x y hx hy => by
          dsimp only [bexp]; exact congrArg Int.ofNat (bexp_eq_bk2Shift_rev k x y hk hx hy)
        rw [sumInt_congr (fun x hx => sumInt_congr (fun y hy => hpt x y hx hy)),
            sumInt_rev_q M (fun x => sumInt M (fun y => (bk2Shift k ((2 * x + 1) * (2 * (M - 1 - y) + 1)) : Int)))]
        rw [sumInt_congr (fun x _ => sumInt_rev_q M (fun y => (bk2Shift k ((2 * x + 1) * (2 * y + 1)) : Int)))]
        dsimp only [bk2_sum]
        rw [← sumInt_nat_cast]; apply sumInt_congr; intro i _; rw [← sumInt_nat_cast]
      change 16 * sumInt Q2 (fun x => sumInt Q2 (fun y => bexp x y)) = 64 * (bk2_sum : Int)
      rw [sumInt_congr hfold_y, sumInt_mul_left, hfold_x, hM_bk2]; omega
  -- Part C: Combine via Phi_mod4_eq_one!
  have hPhi : ((bk2_sum : Int) + 2 * (r2_sum : Int)) % 4 = 1 := by
    have h := Phi_mod4_eq_one k hk
    unfold Phi at h; dsimp only at h
    have hcast : ((bk2_sum + 2 * r2_sum : Nat) : Int) % 4 = 1 := by
      dsimp only [bk2_sum, r2_sum, M]; omega
    push_cast at hcast; exact hcast
  rcases hS03_eq with ⟨t3, ht3_eq, ht3_par⟩
  rw [hs2_0, ht3_eq, hK4_tot]
  exact c0_K4_combine_256 (S_blk k 0 0 0) t3 (r2_sum : Int) (bk2_sum : Int) (Q2 : Int)
    hS00_mod4 ht3_par hPhi (by rcases hQ8 with ⟨u, hu⟩; exact ⟨u, by rw [hu]; push_cast; rfl⟩)

/-- **UNIVERSAL THEOREM G PART A (`odd_sqdiff_00_div_8K`, ALL `k ≥ 7`)**:
    `8 * 2^(2k - 6) ∣ odd_sqdiff_00 k` (equivalently `C_k = 0`) for EVERY `k ≥ 7`! -/
theorem odd_sqdiff_00_div_8K (k : Nat) (hk : k ≥ 7) :
    (8 * (2 : Int) ^ (2 * k - 6)) ∣ odd_sqdiff_00 k := by
  let m := k - 3; let q := k - 4; let Q2 := 2 ^ q; let M := 2 ^ (k - 5)
  have hQ2M : Q2 = 2 * M := by
    show 2 ^ q = 2 * 2 ^ (k - 5); rw [show q = (k - 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hsum256 : (256 : Int) ∣ sumInt (Q2 - 1) (fun d => I_val k d d) := by
    rw [sum_I_val_diag_eq_s2_sub_K4 k hk]
    have hfold_s2 : sumInt Q2 (fun c => s2_blk k c) = 2 * sumInt M (fun c => s2_blk k c) := by
      rw [hQ2M, sumInt_double, sumInt_add]
      have hrev : sumInt M (fun c => s2_blk k (M + c)) = sumInt M (fun c => s2_blk k c) := by
        rw [← sumInt_rev_q M]; apply sumInt_congr; intro c hc
        have harg : M + (M - 1 - c) = c ^^^ (Q2 - 1) := by
          rw [xor_pow_sub_one_eq_sub (by omega : c < Q2)]; omega
        rw [harg]; exact s2_blk_comp k c hk (by dsimp only [Q2, q] at hQ2M ⊢; omega)
      change sumInt M (fun c => s2_blk k c) + sumInt M (fun c => s2_blk k (M + c)) = 2 * sumInt M (fun c => s2_blk k c)
      rw [hrev]; omega
    have hsplit_0 : sumInt M (fun c => s2_blk k c) =
        s2_blk k 0 + sumInt (M - 1) (fun i => s2_blk k (i + 1)) := by
      have h1 : ∀ n (g : Nat → Int), sumInt (n + 1) g = g 0 + sumInt n (fun i => g (i + 1)) := by
        intro n g; induction n with
        | zero => simp [sumInt]
        | succ t ih =>
          show sumInt (t + 1) g + g (t + 1) = g 0 + (sumInt t (fun i => g (i + 1)) + g (t + 1))
          rw [ih]; omega
      have hM_pos : 0 < M := Nat.two_pow_pos _
      conv => lhs; rw [show M = (M - 1) + 1 by omega]
      exact h1 (M - 1) (s2_blk k)
    have hrest_128 : (128 : Int) ∣ sumInt (M - 1) (fun i => s2_blk k (i + 1)) := by
      apply sumInt_dvd; intro i hi
      exact s2_blk_div_128 k (i + 1) hk (by omega) (by dsimp only [Q2, q] at hQ2M ⊢; omega)
    have hc0 := c0_sub_K4_div_256 k hk
    dsimp only at hc0
    rcases hrest_128 with ⟨u, hu⟩; rcases hc0 with ⟨v, hv⟩
    exact ⟨u + v, by rw [hfold_s2, hsplit_0, hu]; omega⟩
  apply odd_sqdiff_00_div_8K_of_I_val_sq k hk
  have hD4 := sumInt_D4_fold m (fun ap aq => I_val k ap aq ^ 2)
    (fun a b => by rw [I_val_swap])
    (fun a b ha => by rw [show m + 1 = k - 2 by omega] at ha ⊢; rw [I_val_comp_ap k a b (by omega) ha])
    (fun a b hb => by rw [show m + 1 = k - 2 by omega] at hb ⊢; rw [I_val_comp_aq k a b (by omega) hb])
  rw [show m + 1 = k - 2 by omega] at hD4
  rw [hD4]
  have hoff := offdiag_I_val_sq_div_2p17 k hk; dsimp only at hoff
  have hdiag := diag_I_val_sq_of_sum_256 k hk hsum256; dsimp only at hdiag
  rcases hoff with ⟨u1, hu1⟩; rcases hdiag with ⟨u2, hu2⟩
  exact ⟨u1 + u2, by dsimp only [m] at hu1 hu2 ⊢; omega⟩

end MultiplicationMagic

