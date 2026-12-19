/-
  DiagonalSqDiff.lean — Master Theorem G (`∑_{d=0}^{H-1} sq4(d) ≡ 0 (mod 2)`, ALL `k ≥ 7`)
  ==========================================================================================
  100% Pure Lean 4 (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero axioms).

  Proves `sum_diag_sq4_mod2`:
      ∀ k ≥ 7,
        (sumInt (2 ^ (k - 3)) (fun d => (odd_sqdiff_sub k d d / (4 * (2 : Int) ^ (2 * k - 6))) % 2)) % 2 = 0

  Architecture (5 modular sections):
    1. Pure `F_2^r` sign-cancellation (`lemma_single_sign_cancel_mod16`, `lemma_pair_sign_A4_mod32`)
       & the `V_u × V_t` transpose-involution combinatorial theorem (`lemma_tau_prod_lhs_mod16`).
    2. `G_8`-transversal reduction of `{d, d ^^^ (H-1)}` via `thm_G_L3b_P_ratio` + `lemma_sign_cancel_mod32`
       + exact `P_00/P_01` collapse to `odd_sqdiff_00 k` + `odd_sqdiff_00_div_8K` → `pair_sq4_eq_uns2`.
    3. Middle shift `d = Q2` (`d' = Q2 - 1`): `thm_G_L3c_mid_dM2` + `pm1_wht_odd_star` → `uns2(Q2) = 0`.
    4. Bulk pairing `1 ≤ d ≤ Q2 - 2`:
       - Exact level-`(k-1)` decomposition `g00(d) = ±(a - b)`, `g01(d) = ±(a + b)` and `(Q2, Q2)` split
         `a(u^Q2, v^Q2) = a(u, v)`, `b = bp + bm`.
       - Part (A): 4 slice lemmas (`b_sq_odd_all`, commutativity, `thm_G_L3c_mid_dM2`) + explicit
         `(u, u ^^^ v)` projection onto `V_u × V_t` + `lemma_tau_prod_lhs_mod16` →
         `c00_11(d) - y4_1(d) ≡ 12 (mod 16)`.
       - Part (B): `bm` ↔ `Jmode (k-1) d d 0 (1 - d0) 0 1 / 2` + `thm_G_L3b_P_ratio` at `k - 1`
         + `lemma_single_sign_cancel_mod16` → `16 ∣ (y4_1(d ^^^ (Q2 - 1)) - y4_1(d))`.
       - Combine (A) + (B) → `uns2(d) = uns2(d ^^^ (Q2 - 1))` for all `1 ≤ d ≤ Q2 - 2`.
    5. Master Assembly `sum_diag_sq4_mod2`: pair `{0, H-1}` (both `0`), `{Q2 - 1, Q2}` (`uns2 = 0`),
       and `{d, d ^^^ (H-1)}` for `1 ≤ d ≤ Q2 - 2` paired by `d ↔ d ^^^ (Q2 - 1)` → `0 (mod 2)`!
-/

import MultiplicationMagic.DiagSqDiff00

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: PURE `F_2^r` SIGN-CANCELLATION & `V_u × V_t` COMBINATORIAL ENGINE
-- ============================================================================

/-- 4th-moment autocorrelation norm `A4 r f = ∑_{c < 2^r} auto1D r f c ^ 2`. -/
def A4 (r : Nat) (f : Nat → Int) : Int :=
  sumInt (2 ^ r) (fun c => auto1D r f c ^ 2)

/-- Cross-correlation `cross1D r f g c = ∑_{x < 2^r} f x * g (x ^^^ c)`. -/
def cross1D (r : Nat) (f g : Nat → Int) (c : Nat) : Int :=
  sumInt (2 ^ r) (fun x => f x * g (x ^^^ c))

/-- 2D packing onto `[0, 2^(a + b))` via `(x, y) ↦ x + 2^a * y`. -/
@[inline] def pack2D_ab (a : Nat) (f : Nat → Nat → Int) (z : Nat) : Int :=
  f (z % 2 ^ a) (z / 2 ^ a)

/-- 2D autocorrelation on `[0, 2^a) × [0, 2^b)`. -/
def auto2D_ab (a b : Nat) (f : Nat → Nat → Int) (cx cy : Nat) : Int :=
  sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => f x y * f (x ^^^ cx) (y ^^^ cy)))

/-- 2D cross-correlation on `[0, 2^a) × [0, 2^b)`. -/
def cross2D_ab (a b : Nat) (f g : Nat → Nat → Int) (cx cy : Nat) : Int :=
  sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => f x y * g (x ^^^ cx) (y ^^^ cy)))

private theorem int_sum_mod_dsq (m : Int) (n : Nat) (f : Nat → Int) :
    sumInt n f % m = sumInt n (fun i => f i % m) % m := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih]; symm; rw [Int.add_emod, Int.emod_emod]

private theorem xor_right_comm_dsq (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

private theorem sumInt_dvd_pt {m : Int} {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → m ∣ f i) : m ∣ sumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumInt]⟩
  | succ k ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumInt_neg_dsq (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

private theorem four_dvd_auto_sub_dsq (r c : Nat) (hc : c < 2 ^ r) (h d : Nat → Int) :
    (4 : Int) ∣ (auto1D r (fun x => h x + 2 * d x) c - auto1D r h c) := by
  have hsym : sumInt (2 ^ r) (fun x => d x * h (x ^^^ c)) = sumInt (2 ^ r) (fun x => h x * d (x ^^^ c)) := by
    rw [← sumInt_xor_reindex r c hc (fun x => h x * d (x ^^^ c))]
    apply sumInt_congr; intro x _; rw [xor_cancel_right, Int.mul_comm]
  have hexp : auto1D r (fun x => h x + 2 * d x) c - auto1D r h c =
      2 * sumInt (2 ^ r) (fun x => h x * d (x ^^^ c)) +
      2 * sumInt (2 ^ r) (fun x => d x * h (x ^^^ c)) +
      4 * sumInt (2 ^ r) (fun x => d x * d (x ^^^ c)) := by
    unfold auto1D
    rw [← sumInt_sub, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro x _; grind
  rw [hexp, hsym]
  exact ⟨sumInt (2 ^ r) (fun x => h x * d (x ^^^ c)) + sumInt (2 ^ r) (fun x => d x * d (x ^^^ c)), by omega⟩

private theorem mul_sub_one_two (r0 t0 q : Int) (ht : t0 - 1 = 2 * q) :
    r0 * t0 - r0 = 2 * (r0 * q) := by
  have h1 : r0 * t0 - r0 = r0 * (t0 - 1) := by grind
  rw [h1, ht]; grind

private theorem four_dvd_slice_comb (hA j0 j2 : Int) :
    (2 * hA - (2 * j0 + 1)) * (2 * hA - (2 * j0 + 1) - 1) +
    (2 * j2 + 1) * (2 * j2 + 1 - 1) +
    (2 * hA - (2 * j2 + 1)) * (2 * hA - (2 * j2 + 1) - 1) +
    2 * (2 * hA * (2 * hA - 1)) - 2 * j0 =
    4 * (4 * hA ^ 2 - 4 * hA - 2 * hA * j0 + j0 ^ 2 + j0 - 2 * hA * j2 + 2 * j2 ^ 2 + 2 * j2 + 1) := by
  grind

theorem sumInt_pack2D_ab (a b : Nat) (f : Nat → Nat → Int) :
    sumInt (2 ^ (a + b)) (pack2D_ab a f) = sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => f x y)) := by
  rw [Nat.pow_add, sumInt_mul_split (2 ^ a) (2 ^ b), sumInt_swap]
  apply sumInt_congr; intro x hx
  apply sumInt_congr; intro y _
  unfold pack2D_ab
  rw [add_mul_pow_mod hx, add_mul_pow_div hx]

theorem auto1D_pack2D_ab (a b : Nat) (f : Nat → Nat → Int) (cx cy : Nat)
    (hcx : cx < 2 ^ a) :
    auto1D (a + b) (pack2D_ab a f) (cx + 2 ^ a * cy) = auto2D_ab a b f cx cy := by
  unfold auto1D auto2D_ab
  rw [Nat.pow_add, sumInt_mul_split (2 ^ a) (2 ^ b), sumInt_swap]
  apply sumInt_congr; intro x hx
  apply sumInt_congr; intro y _
  unfold pack2D_ab
  rw [add_mul_pow_mod hx, add_mul_pow_div hx, xor_add_mul_pow hx hcx,
      add_mul_pow_mod (xor_lt_two_pow hx hcx), add_mul_pow_div (xor_lt_two_pow hx hcx)]

private theorem cross1D_pack2D_ab (a b : Nat) (f g : Nat → Nat → Int) (cx cy : Nat)
    (hcx : cx < 2 ^ a) :
    cross1D (a + b) (pack2D_ab a f) (pack2D_ab a g) (cx + 2 ^ a * cy) = cross2D_ab a b f g cx cy := by
  unfold cross1D cross2D_ab
  rw [Nat.pow_add, sumInt_mul_split (2 ^ a) (2 ^ b), sumInt_swap]
  apply sumInt_congr; intro x hx
  apply sumInt_congr; intro y _
  unfold pack2D_ab
  rw [add_mul_pow_mod hx, add_mul_pow_div hx, xor_add_mul_pow hx hcx,
      add_mul_pow_mod (xor_lt_two_pow hx hcx), add_mul_pow_div (xor_lt_two_pow hx hcx)]

/-- **SINGLE-FUNCTION SIGN CANCELLATION (`lemma_single_sign_cancel_mod16`)**:
    For ANY `{0, ±1}`-valued `f` and ANY `±1`-valued `s`, `16 ∣ (A4 r (s * f) - A4 r f)`! -/
theorem lemma_single_sign_cancel_mod16 (r : Nat) (f s : Nat → Int)
    (hf : ∀ x, x < 2 ^ r → f x = 0 ∨ f x = 1 ∨ f x = -1)
    (hs : ∀ x, x < 2 ^ r → s x = 1 ∨ s x = -1) :
    (16 : Int) ∣ (A4 r (fun x => s x * f x) - A4 r f) := by
  unfold A4
  rw [← sumInt_sub]
  apply sumInt_dvd_pt
  intro c hc
  have h1 : (16 : Int) ∣ (auto1D r (fun x => f x * f x) c ^ 2 - auto1D r f c ^ 2) := by
    have hsc := lemma_sign_cancel_mod32 r c hc f (fun _ => 1) hf (fun _ _ => Or.inl rfl)
    have ha : auto1D r (fun x => (1 : Int) * (f x * f x)) c = auto1D r (fun x => f x * f x) c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    have hb : auto1D r (fun x => (1 : Int) * f x) c = auto1D r f c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    rw [ha, hb] at hsc; rcases hsc with ⟨u, hu⟩; exact ⟨u, by omega⟩
  have h2 : (16 : Int) ∣ (auto1D r (fun x => (s x * f x) * (s x * f x)) c ^ 2 - auto1D r (fun x => s x * f x) c ^ 2) := by
    have hsf : ∀ x, x < 2 ^ r → s x * f x = 0 ∨ s x * f x = 1 ∨ s x * f x = -1 := by
      intro x hx; rcases hs x hx with h | h <;> rcases hf x hx with h' | h' | h' <;> simp [h, h']
    have hsc := lemma_sign_cancel_mod32 r c hc (fun x => s x * f x) (fun _ => 1) hsf (fun _ _ => Or.inl rfl)
    have ha : auto1D r (fun x => (1 : Int) * ((s x * f x) * (s x * f x))) c =
        auto1D r (fun x => (s x * f x) * (s x * f x)) c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    have hb : auto1D r (fun x => (1 : Int) * (s x * f x)) c = auto1D r (fun x => s x * f x) c := by
      unfold auto1D; apply sumInt_congr; intro x _; simp
    rw [ha, hb] at hsc; rcases hsc with ⟨u, hu⟩; exact ⟨u, by omega⟩
  have habs : auto1D r (fun x => (s x * f x) * (s x * f x)) c = auto1D r (fun x => f x * f x) c := by
    unfold auto1D; apply sumInt_congr; intro x hx
    have hx' := xor_lt_two_pow hx hc; dsimp only
    rcases hs x hx with h1' | h1' <;> rcases hs (x ^^^ c) hx' with h2' | h2' <;>
      rw [h1', h2'] <;> grind
  rw [habs] at h2
  rcases h1 with ⟨u1, hu1⟩; rcases h2 with ⟨u2, hu2⟩
  exact ⟨u1 - u2, by omega⟩

/-- Helper: `2 ∣ (auto(1_a) + auto(1_p))` and `4 ∣ (auto(ap) + auto(bp) - (auto(1_a) + auto(1_p)))` for `c ≠ 0`. -/
private theorem pair_auto_diff_mod4 (r c : Nat) (hc : c < 2 ^ r) (hc0 : c ≠ 0)
    (ap bp : Nat → Int)
    (hap : ∀ x, x < 2 ^ r → ap x = 0 ∨ ap x = 1 ∨ ap x = -1)
    (hbp : ∀ x, x < 2 ^ r → bp x = 0 ∨ bp x = 1 ∨ bp x = -1) :
    (2 : Int) ∣ (auto1D r (fun x => ap x * ap x) c + auto1D r (fun x => bp x * bp x) c) ∧
    (4 : Int) ∣ ((auto1D r ap c + auto1D r bp c) -
      (auto1D r (fun x => ap x * ap x) c + auto1D r (fun x => bp x * bp x) c)) := by
  have hd1 := two_dvd_auto1D_nonzero r c hc hc0 (fun x => ap x * ap x)
  have hd2 := two_dvd_auto1D_nonzero r c hc hc0 (fun x => bp x * bp x)
  refine ⟨Int.dvd_add hd1 hd2, ?_⟩
  have hsub1 : (4 : Int) ∣ (auto1D r ap c - auto1D r (fun x => ap x * ap x) c) := by
    have h4 := four_dvd_auto_sub_dsq r c hc (fun x => ap x * ap x)
      (fun x => if ap x = -1 then -1 else 0)
    have heq : auto1D r (fun x => ap x * ap x + 2 * (if ap x = -1 then -1 else 0)) c = auto1D r ap c := by
      unfold auto1D; apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      rcases hap x hx with h1 | h1 | h1 <;> rcases hap (x ^^^ c) hx' with h2 | h2 | h2 <;> simp [h1, h2]
    rw [heq] at h4; exact h4
  have hsub2 : (4 : Int) ∣ (auto1D r bp c - auto1D r (fun x => bp x * bp x) c) := by
    have h4 := four_dvd_auto_sub_dsq r c hc (fun x => bp x * bp x)
      (fun x => if bp x = -1 then -1 else 0)
    have heq : auto1D r (fun x => bp x * bp x + 2 * (if bp x = -1 then -1 else 0)) c = auto1D r bp c := by
      unfold auto1D; apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc
      rcases hbp x hx with h1 | h1 | h1 <;> rcases hbp (x ^^^ c) hx' with h2 | h2 | h2 <;> simp [h1, h2]
    rw [heq] at h4; exact h4
  rcases hsub1 with ⟨u1, hu1⟩; rcases hsub2 with ⟨u2, hu2⟩
  exact ⟨u1 + u2, by omega⟩

/-- Helper: `cross1D r ap bp c ≡ cross1D r |ap| |bp| c (mod 2)`! -/
private theorem cross1D_mod2_sign_free (r c : Nat) (hc : c < 2 ^ r) (ap bp : Nat → Int)
    (hap : ∀ x, x < 2 ^ r → ap x = 0 ∨ ap x = 1 ∨ ap x = -1)
    (hbp : ∀ x, x < 2 ^ r → bp x = 0 ∨ bp x = 1 ∨ bp x = -1) :
    (2 : Int) ∣ (cross1D r ap bp c - cross1D r (fun x => ap x * ap x) (fun x => bp x * bp x) c) := by
  unfold cross1D; rw [← sumInt_sub]
  apply sumInt_dvd_pt; intro x hx
  have hx' := xor_lt_two_pow hx hc
  rcases hap x hx with h1 | h1 | h1 <;> rcases hbp (x ^^^ c) hx' with h2 | h2 | h2 <;> simp [h1, h2]

/-- Helper: `auto1D r (ap + bp) c = auto1D r ap c + auto1D r bp c + 2 * cross1D r ap bp c` when disjoint. -/
private theorem auto1D_add_split (r c : Nat) (hc : c < 2 ^ r) (ap bp : Nat → Int) :
    auto1D r (fun x => ap x + bp x) c =
      auto1D r ap c + auto1D r bp c + 2 * cross1D r ap bp c := by
  have hcross_sym : sumInt (2 ^ r) (fun x => bp x * ap (x ^^^ c)) = cross1D r ap bp c := by
    unfold cross1D
    rw [← sumInt_xor_reindex r c hc (fun x => ap x * bp (x ^^^ c))]
    apply sumInt_congr; intro x _; rw [xor_cancel_right, Int.mul_comm]
  unfold auto1D
  have hpt : ∀ x, x < 2 ^ r →
      (ap x + bp x) * (ap (x ^^^ c) + bp (x ^^^ c)) =
      ap x * ap (x ^^^ c) + bp x * bp (x ^^^ c) + ap x * bp (x ^^^ c) + bp x * ap (x ^^^ c) := by
    intro x _; grind
  rw [sumInt_congr hpt, sumInt_add, sumInt_add, sumInt_add, hcross_sym]
  unfold cross1D; omega

private theorem auto1D_sub_split (r c : Nat) (hc : c < 2 ^ r) (ap bp : Nat → Int) :
    auto1D r (fun x => ap x - bp x) c =
      auto1D r ap c + auto1D r bp c - 2 * cross1D r ap bp c := by
  have h1 := auto1D_add_split r c hc ap (fun x => -bp x)
  have hL : auto1D r (fun x => ap x - bp x) c = auto1D r (fun x => ap x + -bp x) c := by
    unfold auto1D; apply sumInt_congr; intro x _; grind
  have hB : auto1D r (fun x => -bp x) c = auto1D r bp c := by
    unfold auto1D; apply sumInt_congr; intro x _; grind
  have hC : cross1D r ap (fun x => -bp x) c = -cross1D r ap bp c := by
    unfold cross1D; rw [← sumInt_neg_dsq]; apply sumInt_congr; intro x _; grind
  rw [hL, h1, hB, hC]; omega

/-- Exact indicator difference `A4 r 1_U - A4 r 1_m` when `1_U + 1_m = 1` on `[0, 2^r)`! -/
private theorem A4_comp_indicator_diff (r : Nat) (hr : r ≥ 4) (u1 m1 : Nat → Int)
    (hpart : ∀ x, x < 2 ^ r → u1 x + m1 x = 1) :
    let S : Int := sumInt (2 ^ r) m1
    (32 : Int) ∣ (2 * (A4 r u1 - A4 r m1) + 8 * S ^ 3) := by
  dsimp only
  let N : Int := (2 : Int) ^ r
  let S : Int := sumInt (2 ^ r) m1
  have hNpos : 0 < N := by
    dsimp only [N]; have := Nat.two_pow_pos r; exact_mod_cast this
  have hN16 : (16 : Int) ∣ N := by
    refine ⟨(2 : Int) ^ (r - 4), ?_⟩
    dsimp only [N]; have hr4 : r = 4 + (r - 4) := by omega
    conv => lhs; rw [hr4, Int.pow_add]
    rw [show (2 : Int) ^ 4 = 16 by rfl]
  have hW_u : ∀ b, b < 2 ^ r → wht r u1 b = (if b = 0 then N else 0) - wht r m1 b := by
    intro b hb
    have hsum : wht r u1 b + wht r m1 b = if b = 0 then N else 0 := by
      unfold wht; rw [← sumInt_add]
      have h1 : sumInt (2 ^ r) (fun x => u1 x * chi r b x + m1 x * chi r b x) =
          sumInt (2 ^ r) (fun x => chi r x b) := by
        apply sumInt_congr; intro x hx
        have hp := hpart x hx; rw [chi_comm r b x]; grind
      rw [h1, sumInt_chi_orthog r b hb]
    omega
  have hWm0 : wht r m1 0 = S := by
    unfold wht; dsimp only [S]; apply sumInt_congr; intro x _; rw [chi_zero_left, Int.mul_one]
  have hW4_diff : sumInt (2 ^ r) (fun b => wht r u1 b ^ 4) - sumInt (2 ^ r) (fun b => wht r m1 b ^ 4) =
      (N - S) ^ 4 - S ^ 4 := by
    rw [← sumInt_sub]
    have hpt : ∀ b, b < 2 ^ r → wht r u1 b ^ 4 - wht r m1 b ^ 4 =
        if b = 0 then (N - S) ^ 4 - S ^ 4 else 0 := by
      intro b hb; rw [hW_u b hb]
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte, hWm0]
      · simp only [hb0, ↓reduceIte]; grind
    rw [sumInt_congr hpt, sumInt_single (2 ^ r) 0 (Nat.two_pow_pos r)]
  have hA4_diff : N * (A4 r u1 - A4 r m1) = N * (N ^ 3 - 4 * N ^ 2 * S + 6 * N * S ^ 2 - 4 * S ^ 3) := by
    have h1 := sum_wht_fourth_eq_auto_sq r u1
    have h2 := sum_wht_fourth_eq_auto_sq r m1
    change sumInt (2 ^ r) (fun b => wht r u1 b ^ 4) = N * A4 r u1 at h1
    change sumInt (2 ^ r) (fun b => wht r m1 b ^ 4) = N * A4 r m1 at h2
    have hsub : N * (A4 r u1 - A4 r m1) = (N - S) ^ 4 - S ^ 4 := by
      rw [Int.mul_sub, ← h1, ← h2, hW4_diff]
    rw [hsub]; grind
  have hcancel : A4 r u1 - A4 r m1 = N ^ 3 - 4 * N ^ 2 * S + 6 * N * S ^ 2 - 4 * S ^ 3 :=
    Int.eq_of_mul_eq_mul_left (by omega : N ≠ 0) hA4_diff
  rcases hN16 with ⟨q, hq⟩
  refine ⟨256 * q ^ 3 - 64 * q ^ 2 * S + 6 * q * S ^ 2, ?_⟩
  rw [hcancel, hq]; grind

/-- **PAIR SIGN-FREE `A4` REDUCTION MOD 32 (`lemma_pair_sign_A4_mod32`)**:
    For ANY disjoint `{0, ±1}` functions `ap, bp, bm` on `[0, 2^r)` (`r ≥ 4`) with `|ap| + |bp| + |bm| = 1`,
    reduces `A4(ap + bp) + A4(ap - bp) - 2*A4(bm)` mod 32 to `-8*|Sm|^3 + 16*∑_{c ≠ 0} r_c * t_c`! -/
theorem lemma_pair_sign_A4_mod32 (r : Nat) (hr : r ≥ 4) (ap bp bm : Nat → Int)
    (hap : ∀ x, x < 2 ^ r → ap x = 0 ∨ ap x = 1 ∨ ap x = -1)
    (hbp : ∀ x, x < 2 ^ r → bp x = 0 ∨ bp x = 1 ∨ bp x = -1)
    (hbm : ∀ x, x < 2 ^ r → bm x = 0 ∨ bm x = 1 ∨ bm x = -1)
    (hpart : ∀ x, x < 2 ^ r → ap x * ap x + bp x * bp x + bm x * bm x = 1) :
    let sA : Nat → Int := fun x => ap x * ap x
    let sP : Nat → Int := fun x => bp x * bp x
    let sM : Nat → Int := fun x => bm x * bm x
    let S : Int := sumInt (2 ^ r) sM
    (32 : Int) ∣
      (A4 r (fun x => ap x + bp x) + A4 r (fun x => ap x - bp x) - 2 * A4 r bm + 8 * S ^ 3 -
       16 * sumInt (2 ^ r) (fun c => if c = 0 then 0 else
         ((auto1D r sA c + auto1D r sP c) / 2) * cross1D r sA sP c)) := by
  dsimp only
  let sA : Nat → Int := fun x => ap x * ap x
  let sP : Nat → Int := fun x => bp x * bp x
  let sM : Nat → Int := fun x => bm x * bm x
  let sU : Nat → Int := fun x => sA x + sP x
  let S : Int := sumInt (2 ^ r) sM
  -- Step 1: 32 | (2 * A4 bm - 2 * A4 sM)
  have hbm32 : (32 : Int) ∣ (2 * A4 r bm - 2 * A4 r sM) := by
    have h16 := lemma_single_sign_cancel_mod16 r sM (fun x => if bm x = -1 then -1 else 1)
      (fun x hx => by dsimp only [sM]; rcases hbm x hx with h | h | h <;> simp [h])
      (fun x _ => by split <;> simp)
    have heq : A4 r (fun x => (if bm x = -1 then -1 else 1) * sM x) = A4 r bm := by
      unfold A4; apply sumInt_congr; intro c hc
      congr 1; unfold auto1D; apply sumInt_congr; intro x hx
      have hx' := xor_lt_two_pow hx hc; dsimp only [sM]
      rcases hbm x hx with h1 | h1 | h1 <;> rcases hbm (x ^^^ c) hx' with h2 | h2 | h2 <;> simp [h1, h2]
    rw [heq] at h16; rcases h16 with ⟨u, hu⟩; exact ⟨u, by omega⟩
  -- Step 2: 32 | (2 * (A4 sU - A4 sM) + 8 * S^3)
  have hcomp32 := A4_comp_indicator_diff r hr sU sM (fun x hx => by dsimp only [sU, sA, sP, sM]; exact hpart x hx)
  -- Step 3: 32 | (A4(ap+bp) + A4(ap-bp) - 2*A4(sU) - 16*sum_{c!=0} rc*tc)
  have hU32 : (32 : Int) ∣
      (A4 r (fun x => ap x + bp x) + A4 r (fun x => ap x - bp x) - 2 * A4 r sU -
       16 * sumInt (2 ^ r) (fun c => if c = 0 then 0 else
         ((auto1D r sA c + auto1D r sP c) / 2) * cross1D r sA sP c)) := by
    unfold A4
    rw [← sumInt_add, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_mul_left, ← sumInt_sub]
    apply sumInt_dvd_pt
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; simp only [↓reduceIte, Int.mul_zero, Int.sub_zero]
      have hd1 : auto1D r (fun x => ap x + bp x) 0 = auto1D r sU 0 := by
        unfold auto1D; apply sumInt_congr; intro x hx
        simp only [Nat.xor_zero]; dsimp only [sU, sA, sP]
        have hp := hpart x hx
        rcases hap x hx with h1 | h1 | h1 <;> rcases hbp x hx with h2 | h2 | h2 <;>
          rcases hbm x hx with h3 | h3 | h3 <;> simp [h1, h2, h3] at hp ⊢
      have hd2 : auto1D r (fun x => ap x - bp x) 0 = auto1D r sU 0 := by
        unfold auto1D; apply sumInt_congr; intro x hx
        simp only [Nat.xor_zero]; dsimp only [sU, sA, sP]
        have hp := hpart x hx
        rcases hap x hx with h1 | h1 | h1 <;> rcases hbp x hx with h2 | h2 | h2 <;>
          rcases hbm x hx with h3 | h3 | h3 <;> simp [h1, h2, h3] at hp ⊢
      rw [hd1, hd2]; exact ⟨0, by omega⟩
    · simp only [hc0, ↓reduceIte]
      rw [auto1D_add_split r c hc ap bp, auto1D_sub_split r c hc ap bp, auto1D_add_split r c hc sA sP]
      have ⟨h2_ev, h4_diff⟩ := pair_auto_diff_mod4 r c hc hc0 ap bp hap hbp
      have h2_cr := cross1D_mod2_sign_free r c hc ap bp hap hbp
      rcases h2_ev with ⟨rc, hrc⟩
      rcases h4_diff with ⟨t, ht⟩
      rcases h2_cr with ⟨w, hw⟩
      have hdiv : (auto1D r sA c + auto1D r sP c) / 2 = rc := by rw [hrc]; omega
      rw [hdiv]
      have hab : auto1D r ap c + auto1D r bp c = 2 * rc + 4 * t := by dsimp only [sA, sP] at *; omega
      have hcr : cross1D r ap bp c = cross1D r sA sP c + 2 * w := by dsimp only [sA, sP] at *; omega
      let cr0 := cross1D r sA sP c
      have hexp :
          ((auto1D r ap c + auto1D r bp c + 2 * cross1D r ap bp c) ^ 2 +
           (auto1D r ap c + auto1D r bp c - 2 * cross1D r ap bp c) ^ 2) -
          2 * (auto1D r sA c + auto1D r sP c + 2 * cr0) ^ 2 - 16 * (rc * cr0) =
          32 * (t * (rc + t) + w * (cr0 + w) - rc * cr0) := by
        dsimp only [cr0] at *
        rw [hab, hrc, hcr]; grind
      exact ⟨t * (rc + t) + w * (cr0 + w) - rc * cr0, hexp⟩
  rcases hbm32 with ⟨u1, hu1⟩
  rcases hcomp32 with ⟨u2, hu2⟩
  rcases hU32 with ⟨u3, hu3⟩
  exact ⟨u3 + u2 - u1, by dsimp only [sA, sP, sM, S] at *; omega⟩

-- Helper: `sumInt` over a fixed-point-free involution `σ` on `[0, n)` with `g (σ x) = g x` is even!
theorem two_dvd_sumInt_involution (n : Nat) (σ : Nat → Nat) (g : Nat → Int)
    (hlt : ∀ x, x < n → σ x < n)
    (hinv : ∀ x, x < n → σ (σ x) = x)
    (hne : ∀ x, x < n → σ x ≠ x)
    (hge : ∀ x, x < n → g (σ x) = g x) :
    (2 : Int) ∣ sumInt n g := by
  have hhalf : sumInt n g = 2 * sumInt n (fun x => if x < σ x then g x else 0) := by
    have hre : sumInt n (fun x => if x < σ x then g x else 0) =
        sumInt n (fun x => if σ x < x then g x else 0) := by
      symm
      exact sumInt_bij' σ σ hlt hlt hinv hinv (fun x hx => by rw [hinv x hx, hge x hx])
    have h2 : 2 * sumInt n (fun x => if x < σ x then g x else 0) =
        sumInt n (fun x => (if x < σ x then g x else 0) + (if σ x < x then g x else 0)) := by
      rw [sumInt_add, ← hre]; omega
    rw [h2]; apply sumInt_congr; intro x hx
    have hne' := hne x hx
    by_cases h1 : x < σ x
    · have h2' : ¬ (σ x < x) := by omega
      simp [h1, h2']
    · have h2' : σ x < x := by omega
      simp [h1, h2']
  exact ⟨sumInt n (fun x => if x < σ x then g x else 0), hhalf⟩

/-- Helper: `2 ∣ (∑_{x < n} g x - ∑_{x < n, σ x = x} g x)` for ANY involution `σ` with `g (σ x) = g x`! -/
theorem sumInt_involution_mod2 (n : Nat) (σ : Nat → Nat) (g : Nat → Int)
    (hlt : ∀ x, x < n → σ x < n)
    (hinv : ∀ x, x < n → σ (σ x) = x)
    (hge : ∀ x, x < n → g (σ x) = g x) :
    (2 : Int) ∣ (sumInt n g - sumInt n (fun x => if σ x = x then g x else 0)) := by
  have hsub : sumInt n g - sumInt n (fun x => if σ x = x then g x else 0) =
      sumInt n (fun x => if σ x ≠ x then g x else 0) := by
    rw [← sumInt_sub]; apply sumInt_congr; intro x _
    by_cases h : σ x = x <;> simp [h]
  rw [hsub]
  have hhalf : sumInt n (fun x => if σ x ≠ x then g x else 0) =
      2 * sumInt n (fun x => if x < σ x then g x else 0) := by
    have hre : sumInt n (fun x => if x < σ x then g x else 0) =
        sumInt n (fun x => if σ x < x then g x else 0) := by
      symm
      exact sumInt_bij' σ σ hlt hlt hinv hinv (fun x hx => by rw [hinv x hx, hge x hx])
    have h2 : 2 * sumInt n (fun x => if x < σ x then g x else 0) =
        sumInt n (fun x => (if x < σ x then g x else 0) + (if σ x < x then g x else 0)) := by
      rw [sumInt_add, ← hre]; omega
    rw [h2]; apply sumInt_congr; intro x _
    by_cases heq : σ x = x
    · simp [heq]
    · by_cases h1 : x < σ x
      · have h2' : ¬ (σ x < x) := by omega
        simp [heq, h1, h2']
      · have h2' : σ x < x := by omega
        simp [heq, h1, h2']
  exact ⟨sumInt n (fun x => if x < σ x then g x else 0), hhalf⟩

/-- Helper: `∑_{c = 1}^{2^a - 1} auto1D a f c = (∑ f)^2 - ∑ f^2` for ANY `f : Nat → Int`! -/
private theorem sumInt_auto1D_nonzero (a : Nat) (f : Nat → Int) :
    sumInt (2 ^ a) (fun c => if c = 0 then 0 else auto1D a f c) =
      sumInt (2 ^ a) f * sumInt (2 ^ a) f - sumInt (2 ^ a) (fun x => f x * f x) := by
  have htot : sumInt (2 ^ a) (fun c => auto1D a f c) = sumInt (2 ^ a) f * sumInt (2 ^ a) f := by
    unfold auto1D; rw [sumInt_swap]
    have hin : ∀ x, x < 2 ^ a →
        sumInt (2 ^ a) (fun c => f x * f (x ^^^ c)) = f x * sumInt (2 ^ a) f := by
      intro x hx
      rw [sumInt_mul_left]; congr 1
      have hre := sumInt_xor_reindex a x hx f
      simpa only [Nat.xor_comm] using hre
    rw [sumInt_congr hin, sumInt_mul_right]
  have hsplit : sumInt (2 ^ a) (fun c => auto1D a f c) =
      auto1D a f 0 + sumInt (2 ^ a) (fun c => if c = 0 then 0 else auto1D a f c) := by
    have h0 : auto1D a f 0 = sumInt (2 ^ a) (fun c => if c = 0 then auto1D a f c else 0) :=
      (sumInt_single (2 ^ a) 0 (Nat.two_pow_pos a) (auto1D a f 0)).symm.trans
        (sumInt_congr (fun c _ => by by_cases h : c = 0 <;> simp [h]))
    rw [h0, ← sumInt_add]; apply sumInt_congr; intro c _; by_cases h : c = 0 <;> simp [h]
  rw [auto1D_zero] at hsplit; omega

/-- Helper: for `{0, 1}`-valued `f` on `[0, 2^a)` (`a ≥ 1`) with `c ≠ 0`:
    `cross1D a f (1 - f) c ≡ ∑ f (mod 2)`! -/
private theorem cross_comp_mod2 (a c : Nat) (hc : c < 2 ^ a) (hc0 : c ≠ 0) (f : Nat → Int) :
    (2 : Int) ∣ (cross1D a f (fun x => 1 - f x) c - sumInt (2 ^ a) f) := by
  have h1 : cross1D a f (fun x => 1 - f x) c = sumInt (2 ^ a) f - auto1D a f c := by
    unfold cross1D auto1D; rw [← sumInt_sub]; apply sumInt_congr; intro x _; grind
  have h2 := two_dvd_auto1D_nonzero a c hc hc0 f
  rcases h2 with ⟨u, hu⟩; exact ⟨-u, by omega⟩

/-- **MASTER `V_u × V_t` COMBINATORIAL IDENTITY (`lemma_tau_prod_rt_sum_mod2`)**:
    For `V = [0, 2^a) × [0, 2^b)` (`a ≥ 1, b ≥ 3`), linear surjection `φ : [0, 2^b) → [0, 2^a)`
    with 4-element kernel `{0, y1, y2, y3}` and fibers of size 4, involution `τ(x, y) = (x ^^^ φ y, y)`,
    and `τ`-invariant partition `sA + sP + sM = 1` matching our 4 exact slice properties:
      `(∑_{(cx,cy) ≠ (0,0)} rc(cx,cy) * tc(cx,cy)) % 2 = ((|sM| - 1) / 2) % 2`! -/
theorem lemma_tau_prod_rt_sum_mod2 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 3)
    (φ : Nat → Nat) (y1 y2 y3 : Nat)
    (hφ_lt : ∀ y, y < 2 ^ b → φ y < 2 ^ a)
    (hφ_xor : ∀ y y', y < 2 ^ b → y' < 2 ^ b → φ (y ^^^ y') = φ y ^^^ φ y')
    (hy1 : y1 < 2 ^ b) (hy2 : y2 < 2 ^ b) (hy3 : y3 < 2 ^ b)
    (hdist : y1 ≠ 0 ∧ y2 ≠ 0 ∧ y3 ≠ 0 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3)
    (hker : ∀ y, y < 2 ^ b → (φ y = 0 ↔ y = 0 ∨ y = y1 ∨ y = y2 ∨ y = y3))
    (hfib : ∀ u, u < 2 ^ a → sumInt (2 ^ b) (fun y => if φ y = u then 1 else 0) = 4)
    (sA sP sM : Nat → Nat → Int)
    (hsA01 : ∀ x y, x < 2 ^ a → y < 2 ^ b → sA x y = 0 ∨ sA x y = 1)
    (hsP01 : ∀ x y, x < 2 ^ a → y < 2 ^ b → sP x y = 0 ∨ sP x y = 1)
    (hsM01 : ∀ x y, x < 2 ^ a → y < 2 ^ b → sM x y = 0 ∨ sM x y = 1)
    (hpart : ∀ x y, x < 2 ^ a → y < 2 ^ b → sA x y + sP x y + sM x y = 1)
    (hτA : ∀ x y, x < 2 ^ a → y < 2 ^ b → sA (x ^^^ φ y) y = sA x y)
    (hτP : ∀ x y, x < 2 ^ a → y < 2 ^ b → sP (x ^^^ φ y) y = sP x y)
    (hτM : ∀ x y, x < 2 ^ a → y < 2 ^ b → sM (x ^^^ φ y) y = sM x y)
    -- The 4 slice properties:
    (hSl0_P : ∀ x, x < 2 ^ a → sP x 0 = 0)
    (hSl0_Modd : sumInt (2 ^ a) (fun x => sM x 0) % 2 = 1)
    (hSl1_M : ∀ x, x < 2 ^ a → sM x y1 = 0)
    (hSl1_hom : (∀ x, x < 2 ^ a → sA x y1 = 0) ∨ (∀ x, x < 2 ^ a → sP x y1 = 0))
    (hSl2_M : ∀ x, x < 2 ^ a → sM x y2 = 0)
    (hSl2_Aodd : sumInt (2 ^ a) (fun x => sA x y2) % 2 = 1)
    (hSl3_A : ∀ x, x < 2 ^ a → sA x y3 = 1) :
    let rt : Nat → Nat → Int := fun cx cy =>
      if cx = 0 ∧ cy = 0 then 0 else
        ((auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) / 2) * cross2D_ab a b sA sP cx cy
    let S : Int := sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => sM x y))
    (2 : Int) ∣ (sumInt (2 ^ a) (fun cx => sumInt (2 ^ b) (fun cy => rt cx cy)) - (S - 1) / 2) := by
  dsimp only
  let A : Nat := 2 ^ a; let B : Nat := 2 ^ b
  have hA2 : (2 : Int) ∣ (A : Int) := by
    refine ⟨(2 : Int) ^ (a - 1), ?_⟩
    dsimp only [A]; have ha1 : a = 1 + (a - 1) := by omega
    push_cast; conv => lhs; rw [ha1, Int.pow_add]
    rw [show (2 : Int) ^ 1 = 2 by rfl]
  have hφ0 : φ 0 = 0 := (hker 0 (Nat.two_pow_pos b)).mpr (Or.inl rfl)
  have hφ1 : φ y1 = 0 := (hker y1 hy1).mpr (Or.inr (Or.inl rfl))
  have hφ2 : φ y2 = 0 := (hker y2 hy2).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hφ3 : φ y3 = 0 := (hker y3 hy3).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hSl3_P : ∀ x, x < A → sP x y3 = 0 := by
    intro x hx; have hp := hpart x y3 hx hy3; have hA' := hSl3_A x hx
    rcases hsP01 x y3 hx hy3 with h1 | h1 <;> rcases hsM01 x y3 hx hy3 with h2 | h2 <;> omega
  have hSl3_M : ∀ x, x < A → sM x y3 = 0 := by
    intro x hx; have hp := hpart x y3 hx hy3; have hA' := hSl3_A x hx
    rcases hsP01 x y3 hx hy3 with h1 | h1 <;> rcases hsM01 x y3 hx hy3 with h2 | h2 <;> omega
  let rt : Nat → Nat → Int := fun cx cy =>
    if cx = 0 ∧ cy = 0 then 0 else
      ((auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) / 2) * cross2D_ab a b sA sP cx cy
  let S : Int := sumInt A (fun x => sumInt B (fun y => sM x y))
  -- Step 1: Drop all `cy` with `φ cy ≠ 0` by involution `cx ↦ cx ^^^ φ cy`!
  have hrt_τ : ∀ cx cy, cx < A → cy < B → rt (cx ^^^ φ cy) cy = rt cx cy := by
    intro cx cy hcx hcy
    have hφlt := hφ_lt cy hcy
    have h0iff : (cx ^^^ φ cy = 0 ∧ cy = 0) ↔ (cx = 0 ∧ cy = 0) := by
      constructor
      · rintro ⟨h1, rfl⟩; rw [hφ0, Nat.xor_zero] at h1; exact ⟨h1, rfl⟩
      · rintro ⟨rfl, rfl⟩; rw [hφ0, Nat.xor_zero]; exact ⟨rfl, rfl⟩
    dsimp only [rt]
    by_cases h0 : cx = 0 ∧ cy = 0
    · simp [h0, hφ0]
    · have h0' : ¬ (cx ^^^ φ cy = 0 ∧ cy = 0) := fun h => h0 (h0iff.mp h)
      simp only [h0, h0', ↓reduceIte]
      have hre_ab : ∀ f g : Nat → Nat → Int,
          (∀ x y, x < A → y < B → f (x ^^^ φ y) y = f x y) →
          (∀ x y, x < A → y < B → g (x ^^^ φ y) y = g x y) →
          sumInt A (fun x => sumInt B (fun y => f x y * g (x ^^^ (cx ^^^ φ cy)) (y ^^^ cy))) =
          sumInt A (fun x => sumInt B (fun y => f x y * g (x ^^^ cx) (y ^^^ cy))) := by
        intro f g hf hg
        rw [sumInt_swap, sumInt_swap A B]; apply sumInt_congr; intro y hy
        rw [← sumInt_xor_reindex a (φ y) (hφ_lt y hy)]
        apply sumInt_congr; intro x hx
        have hlt1 := xor_lt_two_pow hx (hφ_lt y hy)
        have hy' := xor_lt_two_pow hy hcy
        rw [hf x y hx hy]
        have hx' : (x ^^^ φ y) ^^^ (cx ^^^ φ cy) = (x ^^^ cx) ^^^ φ (y ^^^ cy) := by
          rw [hφ_xor y cy hy hcy]
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
          cases x.testBit i <;> cases (φ y).testBit i <;> cases cx.testBit i <;> cases (φ cy).testBit i <;> rfl
        rw [hx', hg (x ^^^ cx) (y ^^^ cy) (xor_lt_two_pow hx hcx) hy']
      unfold auto2D_ab cross2D_ab
      rw [hre_ab sA sA hτA hτA, hre_ab sP sP hτP hτP, hre_ab sA sP hτA hτP]
  have hstep1 : (2 : Int) ∣
      (sumInt A (fun cx => sumInt B (fun cy => rt cx cy)) -
       sumInt A (fun cx => rt cx 0 + rt cx y1 + rt cx y2 + rt cx y3)) := by
    rw [sumInt_swap]
    have houter : sumInt B (fun cy => sumInt A (fun cx => rt cx cy)) -
        sumInt A (fun cx => rt cx 0 + rt cx y1 + rt cx y2 + rt cx y3) =
        sumInt B (fun cy => if φ cy = 0 then 0 else sumInt A (fun cx => rt cx cy)) := by
      have hker_sum : sumInt B (fun cy => if φ cy = 0 then sumInt A (fun cx => rt cx cy) else 0) =
          sumInt A (fun cx => rt cx 0 + rt cx y1 + rt cx y2 + rt cx y3) := by
        have hpt : ∀ cy, cy < B →
            (if φ cy = 0 then sumInt A (fun cx => rt cx cy) else 0) =
            (if cy = 0 then sumInt A (fun cx => rt cx 0) else 0) +
            (if cy = y1 then sumInt A (fun cx => rt cx y1) else 0) +
            (if cy = y2 then sumInt A (fun cx => rt cx y2) else 0) +
            (if cy = y3 then sumInt A (fun cx => rt cx y3) else 0) := by
          intro cy hcy
          by_cases hc0 : cy = 0
          · subst hc0; simp [hφ0, hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm]
          · by_cases hc1 : cy = y1
            · subst hc1; simp [hφ1, hc0, hdist.2.2.2.1, hdist.2.2.2.2.1]
            · by_cases hc2 : cy = y2
              · subst hc2; simp [hφ2, hc0, hc1, hdist.2.2.2.2.2]
              · by_cases hc3 : cy = y3
                · subst hc3; simp [hφ3, hc0, hc1, hc2]
                · have hne0 : φ cy ≠ 0 := fun h => by
                    rcases (hker cy hcy).mp h with h | h | h | h <;> contradiction
                  simp [hne0, hc0, hc1, hc2, hc3]
        rw [sumInt_congr hpt, sumInt_add, sumInt_add, sumInt_add,
            sumInt_single B 0 (Nat.two_pow_pos b), sumInt_single B y1 hy1,
            sumInt_single B y2 hy2, sumInt_single B y3 hy3]
        simp only [sumInt_add]
      rw [← hker_sum, ← sumInt_sub]; apply sumInt_congr; intro cy _
      by_cases h : φ cy = 0 <;> simp [h]
    rw [houter]
    apply sumInt_dvd_pt; intro cy hcy
    by_cases h : φ cy = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact two_dvd_sumInt_involution A (fun cx => cx ^^^ φ cy) (fun cx => rt cx cy)
        (fun cx hcx => xor_lt_two_pow hcx (hφ_lt cy hcy))
        (fun cx _ => xor_cancel_right cx (φ cy))
        (fun cx _ h1 => h ((xor_eq_zero_iff cx (cx ^^^ φ cy)).mpr h1.symm |> fun h2 => by
          have : cx ^^^ (cx ^^^ φ cy) = φ cy := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [this] at h2; exact h2))
        (fun cx hcx => hrt_τ cx cy hcx hcy)
  -- Step 2: For any `cy ∈ ker φ` (`y ∈ {0, y1, y2, y3}`), `y ↦ y ^^^ cy` preserves `ker φ`!
  --   So for `cy ∈ {y1, y2, y3}`, `(x, y) ↦ (x ^^^ φ y, y)` is fixed-point-free on `φ y ≠ 0`,
  --   AND on `φ y = 0` (`F`), `rc_F + tc_F = 2*A - |Sm ∩ {0}|` (ODD!), hence `rt cx cy` is EVEN!!
  have hker_closed : ∀ y cy, y < B → cy < B → φ cy = 0 → (φ (y ^^^ cy) = 0 ↔ φ y = 0) := by
    intro y cy hy hcy hφc; rw [hφ_xor y cy hy hcy, hφc, Nat.xor_zero]
  have hF_eval : ∀ (f : Nat → Int),
      sumInt B (fun y => if φ y = 0 then f y else 0) = f 0 + f y1 + f y2 + f y3 := by
    intro f
    have hpt : ∀ y, y < B → (if φ y = 0 then f y else 0) =
        (if y = 0 then f 0 else 0) + (if y = y1 then f y1 else 0) +
        (if y = y2 then f y2 else 0) + (if y = y3 then f y3 else 0) := by
      intro y hy
      by_cases h0 : y = 0
      · subst h0; simp [hφ0, hdist.1.symm, hdist.2.1.symm, hdist.2.2.1.symm]
      · by_cases h1 : y = y1
        · subst h1; simp [hφ1, h0, hdist.2.2.2.1, hdist.2.2.2.2.1]
        · by_cases h2 : y = y2
          · subst h2; simp [hφ2, h0, h1, hdist.2.2.2.2.2]
          · by_cases h3 : y = y3
            · subst h3; simp [hφ3, h0, h1, h2]
            · have hne : φ y ≠ 0 := fun h => by rcases (hker y hy).mp h with h | h | h | h <;> contradiction
              simp [hne, h0, h1, h2, h3]
    rw [sumInt_congr hpt, sumInt_add, sumInt_add, sumInt_add,
        sumInt_single B 0 (Nat.two_pow_pos b), sumInt_single B y1 hy1,
        sumInt_single B y2 hy2, sumInt_single B y3 hy3]
  -- Helper: For `cy ∈ {y1, y2, y3}` (`cy ≠ 0`, `φ cy = 0`) and ANY `cx < A`: `2 ∣ rt cx cy`!
  have hstep2 : ∀ cy, cy < B → φ cy = 0 → cy ≠ 0 → ∀ cx, cx < A → (2 : Int) ∣ rt cx cy := by
    intro cy hcy hφc hcy0 cx hcx
    dsimp only [rt]
    have hne00 : ¬ (cx = 0 ∧ cy = 0) := fun h => hcy0 h.2
    simp only [hne00, ↓reduceIte]
    -- Show `tc` and `rc` have OPPOSITE parity mod 2!
    -- Part (i): `tc = cross2D_ab a b sA sP cx cy ≡ cross_F (mod 2)`
    --   because for `φ y ≠ 0`, `x ↦ x ^^^ φ y` is a fixed-point-free involution!
    let crossF : Int := sumInt B (fun y => if φ y = 0 then
        sumInt A (fun x => sA x y * sP (x ^^^ cx) (y ^^^ cy)) else 0)
    have htc_mod2 : (2 : Int) ∣ (cross2D_ab a b sA sP cx cy - crossF) := by
      unfold cross2D_ab; rw [sumInt_swap]; dsimp only [crossF]
      rw [← sumInt_sub]; apply sumInt_dvd_pt; intro y hy
      by_cases hφy : φ y = 0
      · dsimp only [A]; simp [hφy]
      · simp only [hφy, ↓reduceIte, Int.sub_zero]
        exact two_dvd_sumInt_involution A (fun x => x ^^^ φ y)
          (fun x => sA x y * sP (x ^^^ cx) (y ^^^ cy))
          (fun x hx => xor_lt_two_pow hx (hφ_lt y hy))
          (fun x _ => xor_cancel_right x (φ y))
          (fun x _ h1 => hφy ((xor_eq_zero_iff x (x ^^^ φ y)).mpr h1.symm |> fun h2 => by
            have : x ^^^ (x ^^^ φ y) = φ y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [this] at h2; exact h2))
          (fun x hx => by
            rw [hτA x y hx hy]
            have hφyc : φ (y ^^^ cy) = φ y := by rw [hφ_xor y cy hy hcy, hφc, Nat.xor_zero]
            have hx' : (x ^^^ φ y) ^^^ cx = (x ^^^ cx) ^^^ φ (y ^^^ cy) := by
              rw [hφyc]; exact xor_right_comm_dsq x (φ y) cx
            rw [hx', hτP (x ^^^ cx) (y ^^^ cy) (xor_lt_two_pow hx hcx) (xor_lt_two_pow hy hcy)])
    -- Part (ii): `auto2D_ab sA + auto2D_ab sP`: for `φ y ≠ 0`, `y ≠ y ^^^ cy` (since `cy ≠ 0`)!
    --   So the 4-element orbit `{(x,y), (x^^^φ y, y), (x^^^cx, y^^^cy), (x^^^cx^^^φ y, y^^^cy)}`
    --   has 4 DISTINCT elements! Hence `4 ∣ (auto_off_F)`!
    let autoF : Nat → Nat → Int → Int := fun _ _ _ => 0 -- unused
    let autoF_U : Int := sumInt B (fun y => if φ y = 0 then
        sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy)) else 0)
    have hauto_off4 : (4 : Int) ∣ ((auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) - autoF_U) := by
      unfold auto2D_ab; rw [← sumInt_add]
      have hrew : sumInt A (fun x => sumInt B (fun y => sA x y * sA (x ^^^ cx) (y ^^^ cy)) +
            sumInt B (fun y => sP x y * sP (x ^^^ cx) (y ^^^ cy))) =
          sumInt B (fun y => sumInt A (fun x =>
            sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy))) := by
        rw [sumInt_congr (fun x _ => (sumInt_add B _ _).symm), sumInt_swap]
      rw [hrew]; dsimp only [autoF_U]; rw [← sumInt_sub]
      have hinner_eq : sumInt B (fun y =>
          sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy)) -
          if φ y = 0 then sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy)) else 0) =
          sumInt B (fun y => if φ y = 0 then 0 else
            sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy))) := by
        apply sumInt_congr; intro y _; by_cases h : φ y = 0 <;> simp [h]
      rw [hinner_eq]
      -- Each `y` with `φ y ≠ 0` has `2 ∣ inner(y)` (by `x ↦ x ^^^ φ y`) AND pairs with `y ^^^ cy ≠ y`!
      have hpair_y : (2 : Int) ∣ sumInt B (fun y => if φ y = 0 then 0 else
          (sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy))) / 2) := by
        apply two_dvd_sumInt_involution B (fun y => y ^^^ cy)
        · intro y hy; exact xor_lt_two_pow hy hcy
        · intro y _; exact xor_cancel_right y cy
        · intro y _ h1; exact hcy0 ((xor_eq_zero_iff y (y ^^^ cy)).mpr h1.symm |> fun h2 => by
            have : y ^^^ (y ^^^ cy) = cy := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [this] at h2; exact h2)
        · intro y hy
          have hker_y := hker_closed y cy hy hcy hφc
          by_cases hφy : φ y = 0
          · have hφy' := hker_y.mpr hφy; simp [hφy, hφy']
          · have hφy' : φ (y ^^^ cy) ≠ 0 := fun h => hφy (hker_y.mp h)
            simp only [hφy, hφy', ↓reduceIte]
            congr 1
            rw [← sumInt_xor_reindex a cx hcx]
            apply sumInt_congr; intro x hx
            rw [xor_cancel_right, xor_cancel_right, Int.mul_comm (sA (x ^^^ cx) (y ^^^ cy)),
                Int.mul_comm (sP (x ^^^ cx) (y ^^^ cy))]
      have h2_each : ∀ y, y < B → φ y ≠ 0 →
          (2 : Int) ∣ sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy)) := by
        intro y hy hφy
        apply two_dvd_sumInt_involution A (fun x => x ^^^ φ y)
        · intro x hx; exact xor_lt_two_pow hx (hφ_lt y hy)
        · intro x _; exact xor_cancel_right x (φ y)
        · intro x _ h1; exact hφy ((xor_eq_zero_iff x (x ^^^ φ y)).mpr h1.symm |> fun h2 => by
            have : x ^^^ (x ^^^ φ y) = φ y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [this] at h2; exact h2)
        · intro x hx
          have hφyc : φ (y ^^^ cy) = φ y := by rw [hφ_xor y cy hy hcy, hφc, Nat.xor_zero]
          have hx' : (x ^^^ φ y) ^^^ cx = (x ^^^ cx) ^^^ φ (y ^^^ cy) := by
            rw [hφyc]; exact xor_right_comm_dsq x (φ y) cx
          rw [hτA x y hx hy, hτP x y hx hy, hx',
              hτA (x ^^^ cx) (y ^^^ cy) (xor_lt_two_pow hx hcx) (xor_lt_two_pow hy hcy),
              hτP (x ^^^ cx) (y ^^^ cy) (xor_lt_two_pow hx hcx) (xor_lt_two_pow hy hcy)]
      have hmul2 : sumInt B (fun y => if φ y = 0 then 0 else
            sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy))) =
          2 * sumInt B (fun y => if φ y = 0 then 0 else
            (sumInt A (fun x => sA x y * sA (x ^^^ cx) (y ^^^ cy) + sP x y * sP (x ^^^ cx) (y ^^^ cy))) / 2) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro y hy
        by_cases h : φ y = 0
        · simp [h]
        · simp only [h, ↓reduceIte]
          rcases h2_each y hy h with ⟨q, hq⟩; rw [hq]; omega
      rw [hmul2]; rcases hpair_y with ⟨q, hq⟩; rw [hq]; exact ⟨q, by omega⟩
    -- Part (iii): Evaluate `autoF_U + 2 * crossF = auto_F(1 - sM)`!
    --   Since `sM` vanishes on `{y1, y2, y3}` and `cy ≠ 0`, `sM x y * sM (x ^^^ cx) (y ^^^ cy) = 0` for ALL `y ∈ F`!
    --   Hence `autoF_U + 2 * crossF = 4 * A - 2 * |sM ∩ {0}|`!
    have hautoF_ev : (2 : Int) ∣ autoF_U := by
      dsimp only [autoF_U]
      apply two_dvd_sumInt_involution B (fun y => y ^^^ cy)
      · intro y hy; exact xor_lt_two_pow hy hcy
      · intro y _; exact xor_cancel_right y cy
      · intro y _ h1; exact hcy0 ((xor_eq_zero_iff y (y ^^^ cy)).mpr h1.symm |> fun h2 => by
          have : y ^^^ (y ^^^ cy) = cy := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [this] at h2; exact h2)
      · intro y hy
        have hker_y := hker_closed y cy hy hcy hφc
        by_cases hφy : φ y = 0
        · have hφy' := hker_y.mpr hφy; simp only [hφy, hφy', ↓reduceIte]
          rw [← sumInt_xor_reindex a cx hcx]
          apply sumInt_congr; intro x _
          rw [xor_cancel_right, xor_cancel_right, Int.mul_comm (sA (x ^^^ cx) (y ^^^ cy)),
              Int.mul_comm (sP (x ^^^ cx) (y ^^^ cy))]
        · have hφy' : φ (y ^^^ cy) ≠ 0 := fun h => hφy (hker_y.mp h)
          simp [hφy, hφy']
    have hF_id : autoF_U + 2 * crossF = 4 * (A : Int) - 2 * sumInt A (fun x => sM x 0) := by
      have hcrossF_sym : sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => sP x y * sA (x ^^^ cx) (y ^^^ cy)) else 0) = crossF := by
        dsimp only [crossF]
        exact sumInt_bij' (fun y => y ^^^ cy) (fun y => y ^^^ cy)
          (fun y hy => xor_lt_two_pow hy hcy) (fun y hy => xor_lt_two_pow hy hcy)
          (fun y _ => xor_cancel_right y cy) (fun y _ => xor_cancel_right y cy)
          (fun y hy => by
            have hker_y := hker_closed y cy hy hcy hφc
            by_cases hφy : φ y = 0
            · have hφy' := hker_y.mpr hφy; simp only [hφy, hφy', ↓reduceIte]
              rw [← sumInt_xor_reindex a cx hcx]
              apply sumInt_congr; intro x _
              rw [xor_cancel_right, xor_cancel_right, Int.mul_comm]
            · have hφy' : φ (y ^^^ cy) ≠ 0 := fun h => hφy (hker_y.mp h)
              simp [hφy, hφy'])
      have hsum_U : autoF_U + 2 * crossF = sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => (1 - sM x y) * (1 - sM (x ^^^ cx) (y ^^^ cy))) else 0) := by
        have h2c : 2 * crossF = crossF + sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => sP x y * sA (x ^^^ cx) (y ^^^ cy)) else 0) := by rw [hcrossF_sym]; omega
        rw [h2c]; dsimp only [autoF_U, crossF]
        rw [← Int.add_assoc, ← sumInt_add, ← sumInt_add]
        apply sumInt_congr; intro y hy
        by_cases hφy : φ y = 0
        · simp only [hφy, ↓reduceIte, ← sumInt_add]
          apply sumInt_congr; intro x hx
          have hp1 := hpart x y hx hy
          have hp2 := hpart (x ^^^ cx) (y ^^^ cy) (xor_lt_two_pow hx hcx) (xor_lt_two_pow hy hcy)
          have hu1 : sA x y + sP x y = 1 - sM x y := by omega
          have hu2 : sA (x ^^^ cx) (y ^^^ cy) + sP (x ^^^ cx) (y ^^^ cy) = 1 - sM (x ^^^ cx) (y ^^^ cy) := by omega
          rw [← hu1, ← hu2]; grind
        · simp [hφy]
      rw [hsum_U]
      have hprod0 : ∀ y, y < B → φ y = 0 → ∀ x, x < A →
          sM x y * sM (x ^^^ cx) (y ^^^ cy) = 0 := by
        intro y hy hφy x hx
        by_cases hy0 : y = 0
        · subst hy0; rw [Nat.zero_xor]
          have hcyF := (hker cy hcy).mp hφc
          rcases hcyF with h | rfl | rfl | rfl
          · exact absurd h hcy0
          · rw [hSl1_M (x ^^^ cx) (xor_lt_two_pow hx hcx)]; omega
          · rw [hSl2_M (x ^^^ cx) (xor_lt_two_pow hx hcx)]; omega
          · rw [hSl3_M (x ^^^ cx) (xor_lt_two_pow hx hcx)]; omega
        · rcases (hker y hy).mp hφy with h | rfl | rfl | rfl
          · exact absurd h hy0
          · rw [hSl1_M x hx]; omega
          · rw [hSl2_M x hx]; omega
          · rw [hSl3_M x hx]; omega
      have h1 : sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => (1 - sM x y) * (1 - sM (x ^^^ cx) (y ^^^ cy))) else 0) =
          sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => 1 - sM x y - sM (x ^^^ cx) (y ^^^ cy)) else 0) := by
        apply sumInt_congr; intro y hy
        by_cases hφy : φ y = 0
        · simp only [hφy, ↓reduceIte]; apply sumInt_congr; intro x hx
          have hp0 := hprod0 y hy hφy x hx; grind
        · simp [hφy]
      rw [h1]
      have hsplit : sumInt B (fun y => if φ y = 0 then
            sumInt A (fun x => 1 - sM x y - sM (x ^^^ cx) (y ^^^ cy)) else 0) =
          sumInt B (fun y => if φ y = 0 then (A : Int) else 0) -
          sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM x y) else 0) -
          sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM (x ^^^ cx) (y ^^^ cy)) else 0) := by
        rw [← sumInt_sub, ← sumInt_sub]; apply sumInt_congr; intro y _
        by_cases hφy : φ y = 0
        · simp only [hφy, ↓reduceIte, sumInt_sub, sumInt_const]; omega
        · simp [hφy]
      rw [hsplit]
      have hA4 : sumInt B (fun y => if φ y = 0 then (A : Int) else 0) = 4 * (A : Int) := by
        rw [hF_eval (fun _ => (A : Int))]; omega
      have hM1 : sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM x y) else 0) =
          sumInt A (fun x => sM x 0) := by
        rw [hF_eval (fun y => sumInt A (fun x => sM x y))]
        have hz1 : sumInt A (fun x => sM x y1) = 0 := by
          rw [sumInt_congr (fun x hx => hSl1_M x hx), sumInt_const]; omega
        have hz2 : sumInt A (fun x => sM x y2) = 0 := by
          rw [sumInt_congr (fun x hx => hSl2_M x hx), sumInt_const]; omega
        have hz3 : sumInt A (fun x => sM x y3) = 0 := by
          rw [sumInt_congr (fun x hx => hSl3_M x hx), sumInt_const]; omega
        rw [hz1, hz2, hz3]; omega
      have hM2 : sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM (x ^^^ cx) (y ^^^ cy)) else 0) =
          sumInt A (fun x => sM x 0) := by
        have hbij : sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM (x ^^^ cx) (y ^^^ cy)) else 0) =
            sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM x y) else 0) := by
          exact sumInt_bij' (fun y => y ^^^ cy) (fun y => y ^^^ cy)
            (fun y hy => xor_lt_two_pow hy hcy) (fun y hy => xor_lt_two_pow hy hcy)
            (fun y _ => xor_cancel_right y cy) (fun y _ => xor_cancel_right y cy)
            (fun y hy => by
              have hker_y := hker_closed y cy hy hcy hφc
              by_cases hφy : φ y = 0
              · have hφy' := hker_y.mpr hφy; simp only [hφy, hφy', ↓reduceIte]
                rw [xor_cancel_right]; exact sumInt_xor_reindex a cx hcx (fun x => sM x y)
              · have hφy' : φ (y ^^^ cy) ≠ 0 := fun h => hφy (hker_y.mp h)
                simp [hφy, hφy'])
        rw [hbij, hM1]
      rw [hA4, hM1, hM2]; omega
    -- Now `autoF_U / 2 + crossF = 2*A - |sM ∩ {0}|` (ODD!), AND
    -- `(auto2D_ab sA + auto2D_ab sP)/2 ≡ autoF_U / 2 (mod 2)` AND `cross2D_ab ≡ crossF (mod 2)`!
    -- Therefore ONE of `rc, tc` is EVEN → `2 ∣ rc * tc`!
    rcases hautoF_ev with ⟨rf, hrf⟩
    rcases hauto_off4 with ⟨q4, hq4⟩
    rcases htc_mod2 with ⟨qt, hqt⟩
    have hdiv_eq : (auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) / 2 = rf + 2 * q4 := by omega
    have htc_eq : cross2D_ab a b sA sP cx cy = crossF + 2 * qt := by omega
    have hsum_odd : (rf + crossF) % 2 = 1 := by
      rcases hA2 with ⟨qA, hqA⟩; dsimp only [A] at *; omega
    rw [hdiv_eq, htc_eq]
    rcases (by omega : rf % 2 = 0 ∨ rf % 2 = 1) with hr0 | hr1
    · have : (rf + 2 * q4) % 2 = 0 := by omega
      refine ⟨((rf + 2 * q4) / 2) * (crossF + 2 * qt), ?_⟩
      have h2 : rf + 2 * q4 = 2 * ((rf + 2 * q4) / 2) := by omega
      conv => lhs; rw [h2]; rw [Int.mul_assoc]
    · have hc0 : (crossF + 2 * qt) % 2 = 0 := by omega
      refine ⟨(rf + 2 * q4) * ((crossF + 2 * qt) / 2), ?_⟩
      have h2 : crossF + 2 * qt = 2 * ((crossF + 2 * qt) / 2) := by omega
      conv => lhs; rw [h2]; rw [← Int.mul_assoc, Int.mul_comm (rf + 2 * q4) 2, Int.mul_assoc]
  -- Step 3: Now ONLY `cy = 0, cx ≠ 0` survives!
  --   For EVERY `1 ≤ cx < A`:
  --     (a) `cross2D_ab a b sA sP cx 0 ≡ 1 (mod 2)` (from Slice 2 alone!)
  --     (b) `(auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0) / 2 ≡ rc_F(cx) + m_c(cx) (mod 2)`!
  --   Sum over `1 ≤ cx < A`:
  --     `∑ rc_F(cx) ≡ (s0 - 1)/2 (mod 2)` AND `∑ m_c(cx) = (S - s0)/2`!
  --   Adding gives `(S - 1) / 2 (mod 2)`!!
  have hstep3 : (2 : Int) ∣ (sumInt A (fun cx => rt cx 0) - (S - 1) / 2) := by
    -- (a) For every `1 ≤ cx < A`, `cross2D_ab a b sA sP cx 0 % 2 = 1`!
    have htc_odd : ∀ cx, cx < A → cx ≠ 0 → cross2D_ab a b sA sP cx 0 % 2 = 1 := by
      intro cx hcx hcx0
      let crossF0 : Int := sumInt B (fun y => if φ y = 0 then
          sumInt A (fun x => sA x y * sP (x ^^^ cx) y) else 0)
      have hmod2 : (2 : Int) ∣ (cross2D_ab a b sA sP cx 0 - crossF0) := by
        unfold cross2D_ab; rw [sumInt_swap]; dsimp only [crossF0]; rw [← sumInt_sub]
        apply sumInt_dvd_pt; intro y hy
        simp only [Nat.xor_zero]
        by_cases hφy : φ y = 0
        · dsimp only [A]; simp [hφy]
        · simp only [hφy, ↓reduceIte, Int.sub_zero]
          exact two_dvd_sumInt_involution A (fun x => x ^^^ φ y)
            (fun x => sA x y * sP (x ^^^ cx) y)
            (fun x hx => xor_lt_two_pow hx (hφ_lt y hy))
            (fun x _ => xor_cancel_right x (φ y))
            (fun x _ h1 => hφy ((xor_eq_zero_iff x (x ^^^ φ y)).mpr h1.symm |> fun h2 => by
              have : x ^^^ (x ^^^ φ y) = φ y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              rw [this] at h2; exact h2))
            (fun x hx => by
              rw [hτA x y hx hy, xor_right_comm_dsq x (φ y) cx, hτP (x ^^^ cx) y (xor_lt_two_pow hx hcx) hy])
      have hF0 : crossF0 = cross1D a (fun x => sA x y2) (fun x => 1 - sA x y2) cx := by
        dsimp only [crossF0]; rw [hF_eval (fun y => sumInt A (fun x => sA x y * sP (x ^^^ cx) y))]
        have hz0 : sumInt A (fun x => sA x 0 * sP (x ^^^ cx) 0) = 0 := by
          rw [sumInt_congr (fun x hx => by rw [hSl0_P (x ^^^ cx) (xor_lt_two_pow hx hcx), Int.mul_zero]), sumInt_const]; omega
        have hz1 : sumInt A (fun x => sA x y1 * sP (x ^^^ cx) y1) = 0 := by
          rcases hSl1_hom with hA0 | hP0
          · rw [sumInt_congr (fun x hx => by rw [hA0 x hx, Int.zero_mul]), sumInt_const]; omega
          · rw [sumInt_congr (fun x hx => by rw [hP0 (x ^^^ cx) (xor_lt_two_pow hx hcx), Int.mul_zero]), sumInt_const]; omega
        have hz3 : sumInt A (fun x => sA x y3 * sP (x ^^^ cx) y3) = 0 := by
          rw [sumInt_congr (fun x hx => by rw [hSl3_P (x ^^^ cx) (xor_lt_two_pow hx hcx), Int.mul_zero]), sumInt_const]; omega
        have h2eq : sumInt A (fun x => sA x y2 * sP (x ^^^ cx) y2) =
            cross1D a (fun x => sA x y2) (fun x => 1 - sA x y2) cx := by
          unfold cross1D; apply sumInt_congr; intro x hx
          have hp := hpart (x ^^^ cx) y2 (xor_lt_two_pow hx hcx) hy2
          have hM := hSl2_M (x ^^^ cx) (xor_lt_two_pow hx hcx)
          have hPeq : sP (x ^^^ cx) y2 = 1 - sA (x ^^^ cx) y2 := by omega
          rw [hPeq]
        rw [hz0, hz1, hz3, h2eq]; omega
      have hcr := cross_comp_mod2 a cx hcx hcx0 (fun x => sA x y2)
      rcases hmod2 with ⟨q1, hq1⟩; rcases hcr with ⟨q2, hq2⟩; rw [hF0] at hq1; omega
    -- (b) Replace `rt cx 0` by `(auto2D_ab sA cx 0 + auto2D_ab sP cx 0) / 2` mod 2!
    have hrt_mod2 : (2 : Int) ∣
        (sumInt A (fun cx => rt cx 0) -
         sumInt A (fun cx => if cx = 0 then 0 else (auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0) / 2)) := by
      rw [← sumInt_sub]; apply sumInt_dvd_pt; intro cx hcx
      dsimp only [rt]
      by_cases h0 : cx = 0
      · simp [h0]
      · simp only [h0, false_and, ↓reduceIte]
        have hodd := htc_odd cx hcx h0
        have ht2 : cross2D_ab a b sA sP cx 0 - 1 = 2 * ((cross2D_ab a b sA sP cx 0 - 1) / 2) := by omega
        refine ⟨((auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0) / 2) *
            ((cross2D_ab a b sA sP cx 0 - 1) / 2), ?_⟩
        exact mul_sub_one_two _ _ _ ht2
    -- (c) Compute `∑_{cx=1}^{A-1} (auto2D_ab sA cx 0 + auto2D_ab sP cx 0)` EXACTLY (and divide by 2)!
    --   Split `y` into `φ y = 0` (`F`) and `φ y ≠ 0` (`φ y = cx` vs `φ y ≠ cx`)!
    --   Even simpler: compute `auto2D_ab sA cx 0 + auto2D_ab sP cx 0` DIRECTLY by splitting `y`!
    --   For each fixed `y < B`:
    --     let `I(y, cx) := auto1D a (fun x => sA x y) cx + auto1D a (fun x => sP x y) cx`.
    --     * If `φ y ≠ 0` and `φ y ≠ cx`: `x ↦ x ^^^ φ y` AND `x ↦ x ^^^ cx` generate a 4-element group
    --       acting freely on `A`, so `4 ∣ I(y, cx)`!!
    --     * If `φ y = cx`: `sA (x ^^^ cx) y = sA x y` and `sP (x ^^^ cx) y = sP x y`, so
    --       `I(y, cx) = ∑_x (sA x y + sP x y) = A - ∑_x sM x y`!
    --       AND `2 ∣ ∑_x sM x y` (because `x ↦ x ^^^ cx` pairs `sM x y` with `sM (x ^^^ cx) y`!)
    --       AND `I(y, cx) / 2 = A / 2 - (∑_x sM x y) / 2`!
    --       Summing over the `4` values of `y` with `φ y = cx` (`hfib cx`), `4 * (A / 2) = 2 * A` (EVEN!!),
    --       and `∑_{φ y = cx} (∑_x sM x y) / 2 = (∑_{φ y = cx, x} sM x y) / 2`!!
    --     * Summing over ALL `1 ≤ cx < A` gives `(S - s0) / 2`!!
    let I_y : Nat → Nat → Int := fun y cx =>
      auto1D a (fun x => sA x y) cx + auto1D a (fun x => sP x y) cx
    have hI_ev : ∀ y cx, y < B → cx < A → cx ≠ 0 → (2 : Int) ∣ I_y y cx := fun y cx _ hcx hcx0 =>
      Int.dvd_add (two_dvd_auto1D_nonzero a cx hcx hcx0 _) (two_dvd_auto1D_nonzero a cx hcx hcx0 _)
    have hI_div4 : ∀ y cx, y < B → cx < A → cx ≠ 0 → φ y ≠ 0 → φ y ≠ cx → (4 : Int) ∣ I_y y cx := by
      intro y cx hy hcx hcx0 hφy hφne
      -- Split `I_y y cx = 2 * ∑_{x < x ^^^ cx} (sA x y * sA (x^^^cx) y + sP x y * sP (x^^^cx) y)`!
      -- Notice `x ↦ x ^^^ φ y` commutes with `x ↦ x ^^^ cx`, and `φ y ≠ 0, φ y ≠ cx` so on the
      -- 4-element coset `{x, x^cx, x^φy, x^cx^φy}` the two pairs `{x, x^cx}` and `{x^φy, x^cx^φy}` are DISJOINT
      -- and have IDENTICAL values (by `hτA`, `hτP`)!
      let g : Nat → Int := fun x => sA x y * sA (x ^^^ cx) y + sP x y * sP (x ^^^ cx) y
      have hg_cx : ∀ x, x < A → g (x ^^^ cx) = g x := by
        intro x _; dsimp only [g]; rw [xor_cancel_right, Int.mul_comm (sA (x ^^^ cx) y), Int.mul_comm (sP (x ^^^ cx) y)]
      have hg_φ : ∀ x, x < A → g (x ^^^ φ y) = g x := by
        intro x hx; dsimp only [g]
        rw [hτA x y hx hy, hτP x y hx hy, xor_right_comm_dsq x (φ y) cx,
            hτA (x ^^^ cx) y (xor_lt_two_pow hx hcx) hy, hτP (x ^^^ cx) y (xor_lt_two_pow hx hcx) hy]
      have hI_eq : I_y y cx = sumInt A g := by
        dsimp only [I_y, g]; unfold auto1D; rw [← sumInt_add]
      rw [hI_eq]
      -- Use `x ↦ min(x, x ^^^ cx)` indicator `x < x ^^^ cx` + pair with `x ^^^ φ y`!
      have h2 : sumInt A g = 2 * sumInt A (fun x => if x < x ^^^ cx then g x else 0) := by
        have hre : sumInt A (fun x => if x < x ^^^ cx then g x else 0) =
            sumInt A (fun x => if x ^^^ cx < x then g x else 0) := by
          symm
          exact sumInt_bij' (fun x => x ^^^ cx) (fun x => x ^^^ cx)
            (fun x hx => xor_lt_two_pow hx hcx) (fun x hx => xor_lt_two_pow hx hcx)
            (fun x _ => xor_cancel_right x cx) (fun x _ => xor_cancel_right x cx)
            (fun x hx => by rw [xor_cancel_right, hg_cx x hx])
        have hsum2 : 2 * sumInt A (fun x => if x < x ^^^ cx then g x else 0) =
            sumInt A (fun x => (if x < x ^^^ cx then g x else 0) + (if x ^^^ cx < x then g x else 0)) := by
          rw [sumInt_add, ← hre]; omega
        rw [hsum2]; apply sumInt_congr; intro x _
        have hne : x ≠ x ^^^ cx := by
          intro h1
          have h2 := congrArg (fun z => x ^^^ z) h1
          rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
          exact hcx0 h2.symm
        by_cases hlt : x < x ^^^ cx
        · have : ¬ (x ^^^ cx < x) := by omega
          simp [hlt, this]
        · have : x ^^^ cx < x := by omega
          simp [hlt, this]
      -- Define involution `σ(x) := if (x ^^^ φ y) < (x ^^^ φ y) ^^^ cx then x ^^^ φ y else (x ^^^ φ y) ^^^ cx`
      -- on the set `{x < A : x < x ^^^ cx}`!
      let σ : Nat → Nat := fun x =>
        if x < x ^^^ cx then
          if (x ^^^ φ y) < (x ^^^ φ y) ^^^ cx then x ^^^ φ y else (x ^^^ φ y) ^^^ cx
        else x
      have hφlt := hφ_lt y hy
      have hσ_lt : ∀ x, x < A → σ x < A := by
        intro x hx; dsimp only [σ]; split
        · split; exact xor_lt_two_pow hx hφlt; exact xor_lt_two_pow (xor_lt_two_pow hx hφlt) hcx
        · exact hx
      have hσ_inv : ∀ x, x < A → σ (σ x) = x := by
        intro x hx; dsimp only [σ]
        by_cases h1 : x < x ^^^ cx
        · simp only [h1, ↓reduceIte]
          by_cases h2 : x ^^^ φ y < (x ^^^ φ y) ^^^ cx
          · simp only [h2, ↓reduceIte, xor_cancel_right, h1, ↓reduceIte]
          · have hne2 : x ^^^ φ y ≠ (x ^^^ φ y) ^^^ cx := fun he => hcx0 (by
              have := congrArg (fun z => (x ^^^ φ y) ^^^ z) he
              rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact this.symm)
            have h3 : (x ^^^ φ y) ^^^ cx < ((x ^^^ φ y) ^^^ cx) ^^^ cx := by rw [xor_cancel_right]; omega
            simp only [h2, h3, ↓reduceIte]
            have h4 : ((x ^^^ φ y) ^^^ cx) ^^^ φ y = x ^^^ cx := by
              rw [xor_right_comm_dsq, xor_cancel_right]
            have h5 : ¬ (x ^^^ cx < (x ^^^ cx) ^^^ cx) := by rw [xor_cancel_right]; omega
            rw [h4]; simp only [h5, ↓reduceIte]
            rw [xor_cancel_right]
        · simp [h1]
      have hσ_eq : ∀ x, x < A →
          (if σ x < σ x ^^^ cx then g (σ x) else 0) = (if x < x ^^^ cx then g x else 0) := by
        intro x hx; dsimp only [σ]
        by_cases h1 : x < x ^^^ cx
        · simp only [h1, ↓reduceIte]
          by_cases h2 : x ^^^ φ y < (x ^^^ φ y) ^^^ cx
          · simp only [h2, ↓reduceIte]; exact hg_φ x hx
          · have hne2 : x ^^^ φ y ≠ (x ^^^ φ y) ^^^ cx := fun he => hcx0 (by
              have := congrArg (fun z => (x ^^^ φ y) ^^^ z) he
              rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact this.symm)
            have h3 : (x ^^^ φ y) ^^^ cx < ((x ^^^ φ y) ^^^ cx) ^^^ cx := by rw [xor_cancel_right]; omega
            simp only [h2, h3, ↓reduceIte]
            rw [hg_cx (x ^^^ φ y) (xor_lt_two_pow hx hφlt), hg_φ x hx]
        · simp [h1]
      have hσ_fix0 : ∀ x, x < A → σ x = x → (if x < x ^^^ cx then g x else 0) = 0 := by
        intro x hx hfx
        by_cases h1 : x < x ^^^ cx
        · exfalso; dsimp only [σ] at hfx; simp only [h1, ↓reduceIte] at hfx
          by_cases h2 : x ^^^ φ y < (x ^^^ φ y) ^^^ cx
          · simp only [h2, ↓reduceIte] at hfx
            have := congrArg (fun z => x ^^^ z) hfx
            have hL : x ^^^ (x ^^^ φ y) = φ y := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [hL, Nat.xor_self] at this
            exact hφy this
          · simp only [h2, ↓reduceIte] at hfx
            have := congrArg (fun z => x ^^^ z) hfx
            have hL : x ^^^ ((x ^^^ φ y) ^^^ cx) = φ y ^^^ cx := by
              rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [hL, Nat.xor_self] at this
            exact hφne ((xor_eq_zero_iff (φ y) cx).mp this)
        · simp [h1]
      have h2half := sumInt_involution_mod2 A σ (fun x => if x < x ^^^ cx then g x else 0) hσ_lt hσ_inv hσ_eq
      have hfix0 : sumInt A (fun x => if σ x = x then if x < x ^^^ cx then g x else 0 else 0) = 0 := by
        have hpt0 : ∀ x, x < A → (if σ x = x then if x < x ^^^ cx then g x else 0 else 0) = 0 := by
          intro x hx; by_cases h : σ x = x
          · simp only [h, ↓reduceIte]; exact hσ_fix0 x hx h
          · simp only [h, ↓reduceIte]
        rw [sumInt_congr hpt0, sumInt_const]; omega
      rw [hfix0, Int.sub_zero] at h2half
      rcases h2half with ⟨q, hq⟩; rw [h2, hq]; exact ⟨q, by omega⟩
    have hI_eq_cx : ∀ y cx, y < B → cx < A → cx ≠ 0 → φ y = cx →
        I_y y cx = (A : Int) - sumInt A (fun x => sM x y) ∧ (2 : Int) ∣ sumInt A (fun x => sM x y) := by
      intro y cx hy hcx hcx0 hφeq
      have hI : I_y y cx = (A : Int) - sumInt A (fun x => sM x y) := by
        dsimp only [I_y]; unfold auto1D; rw [← sumInt_add]
        have hpt : ∀ x, x < A → sA x y * sA (x ^^^ cx) y + sP x y * sP (x ^^^ cx) y = 1 - sM x y := by
          intro x hx
          rw [← hφeq, hτA x y hx hy, hτP x y hx hy]
          have hp := hpart x y hx hy
          rcases hsA01 x y hx hy with h1 | h1 <;> rcases hsP01 x y hx hy with h2 | h2 <;>
            rcases hsM01 x y hx hy with h3 | h3 <;> simp [h1, h2, h3] at hp ⊢
        rw [sumInt_congr hpt, sumInt_sub, sumInt_const]; omega
      have hMev : (2 : Int) ∣ sumInt A (fun x => sM x y) := by
        apply two_dvd_sumInt_involution A (fun x => x ^^^ cx) (fun x => sM x y)
        · intro x hx; exact xor_lt_two_pow hx hcx
        · intro x _; exact xor_cancel_right x cx
        · intro x _ h1; exact hcx0 ((xor_eq_zero_iff x (x ^^^ cx)).mpr h1.symm |> fun h2 => by
            have : x ^^^ (x ^^^ cx) = cx := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [this] at h2; exact h2)
        · intro x hx; rw [← hφeq]; exact hτM x y hx hy
      exact ⟨hI, hMev⟩
    -- Now assemble `∑_{cx=1}^{A-1} (auto2D_ab sA cx 0 + auto2D_ab sP cx 0) / 2`!
    -- Notice `auto2D_ab sA cx 0 + auto2D_ab sP cx 0 = ∑_{y < B} I_y y cx`, and each `I_y y cx` is EVEN!
    -- So `(auto2D_ab sA cx 0 + auto2D_ab sP cx 0) / 2 = ∑_{y < B} (I_y y cx / 2)`!
    have hsum_half : ∀ cx, cx < A → cx ≠ 0 →
        (auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0) / 2 = sumInt B (fun y => I_y y cx / 2) := by
      intro cx hcx hcx0
      have heq : auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0 = sumInt B (fun y => I_y y cx) := by
        unfold auto2D_ab; rw [← sumInt_add, sumInt_congr (fun x _ => (sumInt_add B _ _).symm), sumInt_swap]
        apply sumInt_congr; intro y _; dsimp only [I_y]; unfold auto1D
        simp only [Nat.xor_zero, ← sumInt_add]
      have h2m : sumInt B (fun y => I_y y cx) = 2 * sumInt B (fun y => I_y y cx / 2) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro y hy
        rcases hI_ev y cx hy hcx hcx0 with ⟨q, hq⟩; rw [hq]; omega
      rw [heq, h2m]; omega
    -- Rewrite `∑_{cx=1}^{A-1} ∑_{y < B} (I_y y cx / 2)` by splitting `y` into `φ y = 0` vs `φ y ≠ 0`!
    let sum_F : Int := sumInt A (fun cx => if cx = 0 then 0 else
        sumInt B (fun y => if φ y = 0 then I_y y cx / 2 else 0))
    let sum_off : Int := sumInt A (fun cx => if cx = 0 then 0 else
        sumInt B (fun y => if φ y = 0 then 0 else I_y y cx / 2))
    have hsplit_half : sumInt A (fun cx => if cx = 0 then 0 else
          (auto2D_ab a b sA cx 0 + auto2D_ab a b sP cx 0) / 2) = sum_F + sum_off := by
      dsimp only [sum_F, sum_off]; rw [← sumInt_add]; apply sumInt_congr; intro cx hcx
      by_cases h0 : cx = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, hsum_half cx hcx h0, ← sumInt_add]
        apply sumInt_congr; intro y _; by_cases hφy : φ y = 0 <;> simp [hφy]
    -- Evaluate `sum_off (mod 2)`!
    --   For each `cx ≠ 0` and `φ y ≠ 0`: if `φ y ≠ cx`, `2 ∣ (I_y y cx / 2)`!
    --   If `φ y = cx`, `I_y y cx / 2 = A / 2 - (∑_x sM x y) / 2`!
    --   Summing over `y < B` with `φ y ≠ 0` and `cx = φ y`:
    --     `sum_off ≡ ∑_{y : φ y ≠ 0} (A / 2 - (∑_x sM x y) / 2) (mod 2)`.
    --   Note `#{y : φ y ≠ 0} = B - 4` (MULTIPLE OF 4, since `B = 2^b ≥ 8`!), so `(B - 4) * (A / 2)` is EVEN!
    --   And `∑_{y : φ y ≠ 0} (∑_x sM x y) / 2 = (S - s0) / 2` (since `sM = 0` on `y1, y2, y3`!)!
    let s0 : Int := sumInt A (fun x => sM x 0)
    have hS_split : S - s0 = sumInt B (fun y => if φ y = 0 then 0 else sumInt A (fun x => sM x y)) := by
      dsimp only [S, s0]; rw [sumInt_swap]
      have hkerM : sumInt B (fun y => if φ y = 0 then sumInt A (fun x => sM x y) else 0) =
          sumInt A (fun x => sM x 0) := by
        rw [hF_eval (fun y => sumInt A (fun x => sM x y))]
        have hz1 : sumInt A (fun x => sM x y1) = 0 := by rw [sumInt_congr (fun x hx => hSl1_M x hx), sumInt_const]; omega
        have hz2 : sumInt A (fun x => sM x y2) = 0 := by rw [sumInt_congr (fun x hx => hSl2_M x hx), sumInt_const]; omega
        have hz3 : sumInt A (fun x => sM x y3) = 0 := by rw [sumInt_congr (fun x hx => hSl3_M x hx), sumInt_const]; omega
        rw [hz1, hz2, hz3]; omega
      rw [← hkerM, ← sumInt_sub]; apply sumInt_congr; intro y _; by_cases h : φ y = 0 <;> simp [h]
    have hsum_off_mod2 : (2 : Int) ∣ (sum_off - (S - s0) / 2) := by
      -- First swap `cx` and `y` in `sum_off`, then drop `cx ≠ φ y` (even!)
      have hswap_off : sum_off = sumInt B (fun y => if φ y = 0 then 0 else
            sumInt A (fun cx => if cx = 0 then 0 else I_y y cx / 2)) := by
        dsimp only [sum_off]
        have h1 : sumInt A (fun cx => if cx = 0 then 0 else
              sumInt B (fun y => if φ y = 0 then 0 else I_y y cx / 2)) =
            sumInt A (fun cx => sumInt B (fun y => if cx = 0 ∨ φ y = 0 then 0 else I_y y cx / 2)) := by
          apply sumInt_congr; intro cx _
          by_cases h0 : cx = 0
          · simp only [h0, true_or, ↓reduceIte, sumInt_const]; omega
          · simp only [h0, false_or, ↓reduceIte]
        rw [h1, sumInt_swap]; apply sumInt_congr; intro y _
        by_cases hφy : φ y = 0
        · simp only [hφy, or_true, ↓reduceIte, sumInt_const]; omega
        · simp only [hφy, or_false, ↓reduceIte]
      have hdrop : (2 : Int) ∣
          (sum_off - sumInt B (fun y => if φ y = 0 then 0 else I_y y (φ y) / 2)) := by
        rw [hswap_off, ← sumInt_sub]; apply sumInt_dvd_pt; intro y hy
        by_cases hφy : φ y = 0
        · dsimp only [A]; simp [hφy]
        · simp only [hφy, ↓reduceIte]
          have hsing : I_y y (φ y) / 2 = sumInt A (fun cx => if cx = φ y then I_y y cx / 2 else 0) :=
            (sumInt_single A (φ y) (hφ_lt y hy) (I_y y (φ y) / 2)).symm.trans
              (sumInt_congr (fun cx _ => by by_cases h : cx = φ y; subst h; simp; simp [h]))
          rw [hsing, ← sumInt_sub]; apply sumInt_dvd_pt; intro cx hcx
          by_cases h0 : cx = 0
          · subst h0; simp [Ne.symm hφy]
          · by_cases heq : cx = φ y
            · subst heq; simp [h0]
            · simp only [h0, heq, ↓reduceIte, Int.sub_zero]
              rcases hI_div4 y cx hy hcx h0 hφy (Ne.symm heq) with ⟨q, hq⟩
              exact ⟨q, by omega⟩
      have heval_diag : sumInt B (fun y => if φ y = 0 then 0 else I_y y (φ y) / 2) =
          ((B : Int) - 4) * ((A : Int) / 2) - (S - s0) / 2 := by
        have hMev_y : ∀ y, y < B → φ y ≠ 0 → (2 : Int) ∣ sumInt A (fun x => sM x y) :=
          fun y hy hφy => (hI_eq_cx y (φ y) hy (hφ_lt y hy) hφy rfl).2
        have hS_half : (S - s0) / 2 = sumInt B (fun y => if φ y = 0 then 0 else sumInt A (fun x => sM x y) / 2) := by
          rw [hS_split]
          have h2m : sumInt B (fun y => if φ y = 0 then 0 else sumInt A (fun x => sM x y)) =
              2 * sumInt B (fun y => if φ y = 0 then 0 else sumInt A (fun x => sM x y) / 2) := by
            rw [← sumInt_mul_left]; apply sumInt_congr; intro y hy
            by_cases hφy : φ y = 0
            · simp [hφy]
            · simp only [hφy, ↓reduceIte]
              rcases hMev_y y hy hφy with ⟨q, hq⟩; rw [hq]; omega
          rw [h2m]; omega
        have hcnt : sumInt B (fun y => if φ y = 0 then 0 else ((A : Int) / 2)) =
            ((B : Int) - 4) * ((A : Int) / 2) := by
          have hB4 : sumInt B (fun y => if φ y = 0 then (1 : Int) else 0) = 4 := hfib 0 (Nat.two_pow_pos a)
          have h1 : sumInt B (fun y => if φ y = 0 then (0 : Int) else 1) = (B : Int) - 4 := by
            have hadd : sumInt B (fun y => (if φ y = 0 then (1 : Int) else 0) +
                (if φ y = 0 then (0 : Int) else 1)) = (B : Int) := by
              have hpt1 : ∀ y, y < B → ((if φ y = 0 then (1 : Int) else 0) +
                  (if φ y = 0 then (0 : Int) else 1)) = (1 : Int) := by
                intro y _; by_cases h : φ y = 0 <;> simp [h]
              rw [sumInt_congr hpt1, sumInt_const]; omega
            rw [sumInt_add, hB4] at hadd; omega
          have hmul : sumInt B (fun y => if φ y = 0 then 0 else ((A : Int) / 2)) =
              sumInt B (fun y => if φ y = 0 then (0 : Int) else 1) * ((A : Int) / 2) := by
            rw [← sumInt_mul_right]; apply sumInt_congr; intro y _; by_cases h : φ y = 0 <;> simp [h]
          rw [hmul, h1]
        rw [hS_half, ← hcnt, ← sumInt_sub]; apply sumInt_congr; intro y hy
        by_cases hφy : φ y = 0
        · dsimp only [A]; simp [hφy]
        · simp only [hφy, ↓reduceIte]
          have ⟨hI, hMe⟩ := hI_eq_cx y (φ y) hy (hφ_lt y hy) hφy rfl
          rcases hA2 with ⟨qA, hqA⟩; rcases hMe with ⟨qM, hqM⟩
          rw [hI, hqA, hqM]; omega
      have hB_ev : (2 : Int) ∣ ((B : Int) - 4) := by
        have hB8 : (8 : Int) ∣ (B : Int) := by
          refine ⟨(2 : Int) ^ (b - 3), ?_⟩
          dsimp only [B]; have hb3 : b = 3 + (b - 3) := by omega
          push_cast; conv => lhs; rw [hb3, Int.pow_add]
          rw [show (2 : Int) ^ 3 = 8 by rfl]
        rcases hB8 with ⟨q, hq⟩; exact ⟨4 * q - 2, by omega⟩
      rcases hdrop with ⟨q1, hq1⟩; rcases hB_ev with ⟨q2, hq2⟩
      rw [heval_diag, hq2] at hq1
      refine ⟨q1 + q2 * ((A : Int) / 2) - (S - s0) / 2, ?_⟩; grind
    -- Evaluate `sum_F (mod 2)`!
    --   `sum_F = (∑_{cx=1}^{A-1} (I_y 0 cx + I_y y1 cx + I_y y2 cx + I_y y3 cx)) / 2`
    --   By `sumInt_auto1D_nonzero`, for ANY `{0, 1}`-valued `f` on `[0, A)` with `|f| = n`:
    --     `∑_{cx=1}^{A-1} auto1D a f cx = n * (n - 1)`!
    --   So `2 * sum_F = (A - s0)*(A - s0 - 1) + A*(A - 1) + a2*(a2 - 1) + (A - a2)*(A - a2 - 1) + A*(A - 1)`!
    --   Notice `2 * A * (A - 1)` is divisible by `4` (since `2 ∣ A`!),
    --   and `(A - s0)*(A - s0 - 1) + a2*(a2 - 1) + (A - a2)*(A - a2 - 1) ≡ (s0 - 1) (mod 4)`?
    --   WAIT: divide by `2` → `C(A - s0, 2) + C(a2, 2) + C(A - a2, 2) ≡ (s0 - 1) / 2 (mod 2)`!!
    have hsum_F_mod2 : (2 : Int) ∣ (sum_F - (s0 - 1) / 2) := by
      have h2F : 2 * sum_F =
          sumInt A (fun cx => if cx = 0 then 0 else I_y 0 cx) +
          sumInt A (fun cx => if cx = 0 then 0 else I_y y1 cx) +
          sumInt A (fun cx => if cx = 0 then 0 else I_y y2 cx) +
          sumInt A (fun cx => if cx = 0 then 0 else I_y y3 cx) := by
        dsimp only [sum_F]
        rw [← sumInt_mul_left, ← sumInt_add, ← sumInt_add, ← sumInt_add]
        apply sumInt_congr; intro cx hcx
        by_cases h0 : cx = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          rw [hF_eval (fun y => I_y y cx / 2)]
          rcases hI_ev 0 cx (Nat.two_pow_pos b) hcx h0 with ⟨q0, hq0⟩
          rcases hI_ev y1 cx hy1 hcx h0 with ⟨q1, hq1⟩
          rcases hI_ev y2 cx hy2 hcx h0 with ⟨q2, hq2⟩
          rcases hI_ev y3 cx hy3 hcx h0 with ⟨q3, hq3⟩
          rw [hq0, hq1, hq2, hq3]; omega
      have h01_sq : ∀ (f : Nat → Int), (∀ x, x < A → f x = 0 ∨ f x = 1) →
          sumInt A (fun cx => if cx = 0 then 0 else auto1D a f cx) =
          sumInt A f * (sumInt A f - 1) := by
        intro f hf; rw [sumInt_auto1D_nonzero]
        have hsq : sumInt A (fun x => f x * f x) = sumInt A f := by
          apply sumInt_congr; intro x hx; rcases hf x hx with h | h <;> simp [h]
        rw [hsq]; grind
      have hI_nz : ∀ y, y < B →
          sumInt A (fun cx => if cx = 0 then 0 else I_y y cx) =
          sumInt A (fun x => sA x y) * (sumInt A (fun x => sA x y) - 1) +
          sumInt A (fun x => sP x y) * (sumInt A (fun x => sP x y) - 1) := by
        intro y hy
        have hsp : sumInt A (fun cx => if cx = 0 then 0 else I_y y cx) =
            sumInt A (fun cx => if cx = 0 then 0 else auto1D a (fun x => sA x y) cx) +
            sumInt A (fun cx => if cx = 0 then 0 else auto1D a (fun x => sP x y) cx) := by
          rw [← sumInt_add]; apply sumInt_congr; intro cx _
          dsimp only [I_y]; by_cases h : cx = 0 <;> simp [h]
        rw [hsp, h01_sq (fun x => sA x y) (fun x hx => hsA01 x y hx hy),
            h01_sq (fun x => sP x y) (fun x hx => hsP01 x y hx hy)]
      rw [hI_nz 0 (Nat.two_pow_pos b), hI_nz y1 hy1, hI_nz y2 hy2, hI_nz y3 hy3] at h2F
      -- Substitute exact sums on the 4 slices!
      have hA0 : sumInt A (fun x => sA x 0) = (A : Int) - s0 := by
        have hpt : ∀ x, x < A → sA x 0 = 1 - sM x 0 := by
          intro x hx; have := hpart x 0 hx (Nat.two_pow_pos b); have := hSl0_P x hx; omega
        rw [sumInt_congr hpt, sumInt_sub, sumInt_const]; dsimp only [s0]; omega
      have hP0 : sumInt A (fun x => sP x 0) = 0 := by
        rw [sumInt_congr (fun x hx => hSl0_P x hx), sumInt_const]; omega
      have h1sum : sumInt A (fun x => sA x y1) * (sumInt A (fun x => sA x y1) - 1) +
          sumInt A (fun x => sP x y1) * (sumInt A (fun x => sP x y1) - 1) = (A : Int) * ((A : Int) - 1) := by
        rcases hSl1_hom with hA0' | hP0'
        · have hz : sumInt A (fun x => sA x y1) = 0 := by rw [sumInt_congr hA0', sumInt_const]; omega
          have h1 : sumInt A (fun x => sP x y1) = (A : Int) := by
            have hpt1 : ∀ x, x < A → sP x y1 = (1 : Int) := by
              intro x hx; have := hpart x y1 hx hy1; have := hA0' x hx; have := hSl1_M x hx; omega
            rw [sumInt_congr hpt1, sumInt_const]; omega
          rw [hz, h1]; omega
        · have hz : sumInt A (fun x => sP x y1) = 0 := by rw [sumInt_congr hP0', sumInt_const]; omega
          have h1 : sumInt A (fun x => sA x y1) = (A : Int) := by
            have hpt1 : ∀ x, x < A → sA x y1 = (1 : Int) := by
              intro x hx; have := hpart x y1 hx hy1; have := hP0' x hx; have := hSl1_M x hx; omega
            rw [sumInt_congr hpt1, sumInt_const]; omega
          rw [hz, h1]; omega
      let a2 : Int := sumInt A (fun x => sA x y2)
      have hP2 : sumInt A (fun x => sP x y2) = (A : Int) - a2 := by
        have hpt : ∀ x, x < A → sP x y2 = 1 - sA x y2 := by
          intro x hx; have := hpart x y2 hx hy2; have := hSl2_M x hx; omega
        rw [sumInt_congr hpt, sumInt_sub, sumInt_const]; dsimp only [a2]; omega
      have hA3 : sumInt A (fun x => sA x y3) = (A : Int) := by
        rw [sumInt_congr (fun x hx => hSl3_A x hx), sumInt_const]; omega
      have hP3 : sumInt A (fun x => sP x y3) = 0 := by
        rw [sumInt_congr (fun x hx => hSl3_P x hx), sumInt_const]; omega
      rw [hA0, hP0, h1sum, hP2, hA3, hP3] at h2F
      -- Now pure integer arithmetic mod 4: `2 ∣ A`, `s0 % 2 = 1`, `a2 % 2 = 1`!
      rcases hA2 with ⟨hA, hhA⟩
      have hs0_eq : s0 = 2 * ((s0 - 1) / 2) + 1 := by dsimp only [s0, A] at *; omega
      have ha2_eq : a2 = 2 * ((a2 - 1) / 2) + 1 := by dsimp only [a2, A] at *; omega
      let j0 := (s0 - 1) / 2
      let j2 := (a2 - 1) / 2
      have h4 : 2 * sum_F - 2 * j0 =
          4 * (4 * hA ^ 2 - 4 * hA - 2 * hA * j0 + j0 ^ 2 + j0 - 2 * hA * j2 + 2 * j2 ^ 2 + 2 * j2 + 1) := by
        have hF' : 2 * sum_F =
            ((A : Int) - s0) * ((A : Int) - s0 - 1) + a2 * (a2 - 1) +
            ((A : Int) - a2) * ((A : Int) - a2 - 1) + 2 * ((A : Int) * ((A : Int) - 1)) := by
          dsimp only [a2] at h2F ⊢; omega
        rw [hF', hhA, hs0_eq, ha2_eq]
        exact four_dvd_slice_comb hA j0 j2
      exact ⟨4 * hA ^ 2 - 4 * hA - 2 * hA * j0 + j0 ^ 2 + j0 - 2 * hA * j2 + 2 * j2 ^ 2 + 2 * j2 + 1, by omega⟩
    -- Combine `hrt_mod2`, `hsplit_half`, `hsum_off_mod2`, `hsum_F_mod2`!
    -- Note `S - s0` is EVEN (`S` and `s0` are both ODD!), so `(s0 - 1) / 2 + (S - s0) / 2 = (S - 1) / 2`!
    have hSs0_ev : (2 : Int) ∣ (S - s0) := by
      rw [hS_split]; apply sumInt_dvd_pt; intro y hy
      by_cases hφy : φ y = 0
      · dsimp only [A]; simp [hφy]
      · simp only [hφy, ↓reduceIte]
        exact (hI_eq_cx y (φ y) hy (hφ_lt y hy) hφy rfl).2
    have hhalf_add : (s0 - 1) / 2 + (S - s0) / 2 = (S - 1) / 2 := by
      rcases hSs0_ev with ⟨q, hq⟩; omega
    rcases hrt_mod2 with ⟨q1, hq1⟩
    rcases hsum_off_mod2 with ⟨q2, hq2⟩
    rcases hsum_F_mod2 with ⟨q3, hq3⟩
    exact ⟨q1 + q2 + q3, by omega⟩
  -- Combine Step 1 + Step 2 + Step 3!
  have hstep2_sum : (2 : Int) ∣ sumInt A (fun cx => rt cx y1 + rt cx y2 + rt cx y3) := by
    apply sumInt_dvd_pt; intro cx hcx
    exact Int.dvd_add (Int.dvd_add (hstep2 y1 hy1 hφ1 hdist.1 cx hcx) (hstep2 y2 hy2 hφ2 hdist.2.1 cx hcx))
      (hstep2 y3 hy3 hφ3 hdist.2.2.1 cx hcx)
  have h12 : sumInt A (fun cx => rt cx 0 + rt cx y1 + rt cx y2 + rt cx y3) =
      sumInt A (fun cx => rt cx 0) + sumInt A (fun cx => rt cx y1 + rt cx y2 + rt cx y3) := by
    rw [← sumInt_add]; apply sumInt_congr; intro cx _; omega
  rcases hstep1 with ⟨q1, hq1⟩
  rcases hstep2_sum with ⟨q2, hq2⟩
  rcases hstep3 with ⟨q3, hq3⟩
  rw [h12] at hq1
  exact ⟨q1 + q2 + q3, by dsimp only [rt, S, A, B] at *; omega⟩

/-- **COROLLARY (`lemma_tau_prod_lhs_mod16`)**:
    Under the hypotheses of `lemma_tau_prod_rt_sum_mod2` for disjoint `{0, ±1}` functions `ap, bp, bm`,
      `32 ∣ (A4 (a+b) (ap + bp) + A4 (a+b) (ap - bp) - 2 * A4 (a+b) bm - 24)`!
    (Equivalently, `((A4(ap+bp) + A4(ap-bp) - 2*A4(bm)) / 2) % 16 = 12`!) -/
theorem lemma_tau_prod_lhs_mod16 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 3)
    (φ : Nat → Nat) (y1 y2 y3 : Nat)
    (hφ_lt : ∀ y, y < 2 ^ b → φ y < 2 ^ a)
    (hφ_xor : ∀ y y', y < 2 ^ b → y' < 2 ^ b → φ (y ^^^ y') = φ y ^^^ φ y')
    (hy1 : y1 < 2 ^ b) (hy2 : y2 < 2 ^ b) (hy3 : y3 < 2 ^ b)
    (hdist : y1 ≠ 0 ∧ y2 ≠ 0 ∧ y3 ≠ 0 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3)
    (hker : ∀ y, y < 2 ^ b → (φ y = 0 ↔ y = 0 ∨ y = y1 ∨ y = y2 ∨ y = y3))
    (hfib : ∀ u, u < 2 ^ a → sumInt (2 ^ b) (fun y => if φ y = u then 1 else 0) = 4)
    (ap bp bm : Nat → Nat → Int)
    (hap : ∀ x y, x < 2 ^ a → y < 2 ^ b → ap x y = 0 ∨ ap x y = 1 ∨ ap x y = -1)
    (hbp : ∀ x y, x < 2 ^ a → y < 2 ^ b → bp x y = 0 ∨ bp x y = 1 ∨ bp x y = -1)
    (hbm : ∀ x y, x < 2 ^ a → y < 2 ^ b → bm x y = 0 ∨ bm x y = 1 ∨ bm x y = -1)
    (hpart : ∀ x y, x < 2 ^ a → y < 2 ^ b → ap x y * ap x y + bp x y * bp x y + bm x y * bm x y = 1)
    (hτA : ∀ x y, x < 2 ^ a → y < 2 ^ b → ap (x ^^^ φ y) y * ap (x ^^^ φ y) y = ap x y * ap x y)
    (hτP : ∀ x y, x < 2 ^ a → y < 2 ^ b → bp (x ^^^ φ y) y * bp (x ^^^ φ y) y = bp x y * bp x y)
    (hτM : ∀ x y, x < 2 ^ a → y < 2 ^ b → bm (x ^^^ φ y) y * bm (x ^^^ φ y) y = bm x y * bm x y)
    (hSl0_P : ∀ x, x < 2 ^ a → bp x 0 = 0)
    (hSl0_Modd : sumInt (2 ^ a) (fun x => bm x 0 * bm x 0) % 2 = 1)
    (hSl1_M : ∀ x, x < 2 ^ a → bm x y1 = 0)
    (hSl1_hom : (∀ x, x < 2 ^ a → ap x y1 = 0) ∨ (∀ x, x < 2 ^ a → bp x y1 = 0))
    (hSl2_M : ∀ x, x < 2 ^ a → bm x y2 = 0)
    (hSl2_Aodd : sumInt (2 ^ a) (fun x => ap x y2 * ap x y2) % 2 = 1)
    (hSl3_A : ∀ x, x < 2 ^ a → ap x y3 * ap x y3 = 1) :
    (32 : Int) ∣
      (A4 (a + b) (pack2D_ab a (fun x y => ap x y + bp x y)) +
       A4 (a + b) (pack2D_ab a (fun x y => ap x y - bp x y)) -
       2 * A4 (a + b) (pack2D_ab a bm) - 24) := by
  let sA : Nat → Nat → Int := fun x y => ap x y * ap x y
  let sP : Nat → Nat → Int := fun x y => bp x y * bp x y
  let sM : Nat → Nat → Int := fun x y => bm x y * bm x y
  have hlt_xy : ∀ z, z < 2 ^ (a + b) → z % 2 ^ a < 2 ^ a ∧ z / 2 ^ a < 2 ^ b := by
    intro z hz; refine ⟨Nat.mod_lt _ (Nat.two_pow_pos a), ?_⟩
    rw [Nat.pow_add] at hz; exact Nat.div_lt_of_lt_mul hz
  have h32 := lemma_pair_sign_A4_mod32 (a + b) (by omega) (pack2D_ab a ap) (pack2D_ab a bp) (pack2D_ab a bm)
    (fun z hz => hap _ _ (hlt_xy z hz).1 (hlt_xy z hz).2)
    (fun z hz => hbp _ _ (hlt_xy z hz).1 (hlt_xy z hz).2)
    (fun z hz => hbm _ _ (hlt_xy z hz).1 (hlt_xy z hz).2)
    (fun z hz => hpart _ _ (hlt_xy z hz).1 (hlt_xy z hz).2)
  dsimp only at h32
  have hpack_add : A4 (a + b) (fun z => pack2D_ab a ap z + pack2D_ab a bp z) =
      A4 (a + b) (pack2D_ab a (fun x y => ap x y + bp x y)) := rfl
  have hpack_sub : A4 (a + b) (fun z => pack2D_ab a ap z - pack2D_ab a bp z) =
      A4 (a + b) (pack2D_ab a (fun x y => ap x y - bp x y)) := rfl
  have hS_eq : sumInt (2 ^ (a + b)) (fun z => pack2D_ab a bm z * pack2D_ab a bm z) =
      sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => sM x y)) :=
    sumInt_pack2D_ab a b sM
  have hrt_eq : sumInt (2 ^ (a + b)) (fun c => if c = 0 then 0 else
        ((auto1D (a + b) (fun z => pack2D_ab a ap z * pack2D_ab a ap z) c +
          auto1D (a + b) (fun z => pack2D_ab a bp z * pack2D_ab a bp z) c) / 2) *
         cross1D (a + b) (fun z => pack2D_ab a ap z * pack2D_ab a ap z)
           (fun z => pack2D_ab a bp z * pack2D_ab a bp z) c) =
      sumInt (2 ^ a) (fun cx => sumInt (2 ^ b) (fun cy =>
        if cx = 0 ∧ cy = 0 then 0 else
          ((auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) / 2) * cross2D_ab a b sA sP cx cy)) := by
    have h1 := sumInt_pack2D_ab a b (fun cx cy =>
      if cx = 0 ∧ cy = 0 then 0 else
        ((auto2D_ab a b sA cx cy + auto2D_ab a b sP cx cy) / 2) * cross2D_ab a b sA sP cx cy)
    rw [← h1]; apply sumInt_congr; intro c hc
    have ⟨hcx, hcy⟩ := hlt_xy c hc
    unfold pack2D_ab
    have hc_eq : c = c % 2 ^ a + 2 ^ a * (c / 2 ^ a) := by
      have := Nat.div_add_mod c (2 ^ a); omega
    have h0iff : c = 0 ↔ (c % 2 ^ a = 0 ∧ c / 2 ^ a = 0) := by
      have h2a := Nat.two_pow_pos a
      constructor
      · rintro rfl; exact ⟨Nat.zero_mod _, Nat.zero_div _⟩
      · rintro ⟨hm, hd⟩; rw [hc_eq, hm, hd, Nat.mul_zero]
    by_cases hc0 : c = 0
    · simp [hc0]
    · have h0' : ¬ (c % 2 ^ a = 0 ∧ c / 2 ^ a = 0) := fun h => hc0 (h0iff.mpr h)
      simp only [hc0, h0', ↓reduceIte]
      have ha1 : auto1D (a + b) (fun z => ap (z % 2 ^ a) (z / 2 ^ a) * ap (z % 2 ^ a) (z / 2 ^ a)) c =
          auto2D_ab a b sA (c % 2 ^ a) (c / 2 ^ a) := by
        conv => lhs; rw [hc_eq]
        exact auto1D_pack2D_ab a b sA (c % 2 ^ a) (c / 2 ^ a) hcx
      have ha2 : auto1D (a + b) (fun z => bp (z % 2 ^ a) (z / 2 ^ a) * bp (z % 2 ^ a) (z / 2 ^ a)) c =
          auto2D_ab a b sP (c % 2 ^ a) (c / 2 ^ a) := by
        conv => lhs; rw [hc_eq]
        exact auto1D_pack2D_ab a b sP (c % 2 ^ a) (c / 2 ^ a) hcx
      have hcr : cross1D (a + b) (fun z => ap (z % 2 ^ a) (z / 2 ^ a) * ap (z % 2 ^ a) (z / 2 ^ a))
          (fun z => bp (z % 2 ^ a) (z / 2 ^ a) * bp (z % 2 ^ a) (z / 2 ^ a)) c =
          cross2D_ab a b sA sP (c % 2 ^ a) (c / 2 ^ a) := by
        conv => lhs; rw [hc_eq]
        exact cross1D_pack2D_ab a b sA sP (c % 2 ^ a) (c / 2 ^ a) hcx
      rw [ha1, ha2, hcr]
  rw [hpack_add, hpack_sub, hS_eq, hrt_eq] at h32
  have hrt := lemma_tau_prod_rt_sum_mod2 a b ha hb φ y1 y2 y3 hφ_lt hφ_xor hy1 hy2 hy3 hdist hker hfib
    sA sP sM
    (fun x y hx hy => by dsimp only [sA]; rcases hap x y hx hy with h | h | h <;> simp [h])
    (fun x y hx hy => by dsimp only [sP]; rcases hbp x y hx hy with h | h | h <;> simp [h])
    (fun x y hx hy => by dsimp only [sM]; rcases hbm x y hx hy with h | h | h <;> simp [h])
    hpart hτA hτP hτM
    (fun x hx => by dsimp only [sP]; rw [hSl0_P x hx]; decide)
    hSl0_Modd
    (fun x hx => by dsimp only [sM]; rw [hSl1_M x hx]; decide)
    (by rcases hSl1_hom with h | h
        · left; intro x hx; dsimp only [sA]; rw [h x hx]; decide
        · right; intro x hx; dsimp only [sP]; rw [h x hx]; decide)
    (fun x hx => by dsimp only [sM]; rw [hSl2_M x hx]; decide)
    hSl2_Aodd hSl3_A
  dsimp only at hrt
  let S := sumInt (2 ^ a) (fun x => sumInt (2 ^ b) (fun y => sM x y))
  -- Show `S` is ODD (`S % 2 = 1`)!
  have hS_odd : S % 2 = 1 := by
    have h2S : (2 : Int) ∣ (S - sumInt (2 ^ a) (fun x => sM x 0)) := by
      dsimp only [S]; rw [sumInt_swap]
      have hkerM : sumInt (2 ^ b) (fun y => if φ y = 0 then sumInt (2 ^ a) (fun x => sM x y) else 0) =
          sumInt (2 ^ a) (fun x => sM x 0) := by
        have hpt : ∀ y, y < 2 ^ b → (if φ y = 0 then sumInt (2 ^ a) (fun x => sM x y) else 0) =
            if y = 0 then sumInt (2 ^ a) (fun x => sM x 0) else 0 := by
          intro y hy
          by_cases h0 : y = 0
          · subst h0; have hφ0 : φ 0 = 0 := (hker 0 (Nat.two_pow_pos b)).mpr (Or.inl rfl); simp [hφ0]
          · by_cases hφy : φ y = 0
            · rcases (hker y hy).mp hφy with h | h1 | h2 | h3
              · exact absurd h h0
              · subst h1; simp only [hφy, h0, ↓reduceIte]
                have hpt0 : ∀ x, x < 2 ^ a → sM x y = (0 : Int) := fun x hx => by
                  dsimp only [sM]; rw [hSl1_M x hx]; decide
                rw [sumInt_congr hpt0, sumInt_const]; omega
              · subst h2; simp only [hφy, h0, ↓reduceIte]
                have hpt0 : ∀ x, x < 2 ^ a → sM x y = (0 : Int) := fun x hx => by
                  dsimp only [sM]; rw [hSl2_M x hx]; decide
                rw [sumInt_congr hpt0, sumInt_const]; omega
              · subst h3; simp only [hφy, h0, ↓reduceIte]
                have hpt0 : ∀ x, x < 2 ^ a → sM x y = (0 : Int) := fun x hx => by
                  have hp := hpart x y hx hy; have hA' := hSl3_A x hx
                  dsimp only [sM]
                  rcases hbp x y hx hy with hb1 | hb1 | hb1 <;> rcases hbm x y hx hy with hm1 | hm1 | hm1 <;>
                    simp [hb1, hm1] at hp ⊢; all_goals omega
                rw [sumInt_congr hpt0, sumInt_const]; omega
            · simp [hφy, h0]
        rw [sumInt_congr hpt, sumInt_single (2 ^ b) 0 (Nat.two_pow_pos b)]
      rw [← hkerM, ← sumInt_sub]; apply sumInt_dvd_pt; intro y hy
      by_cases hφy : φ y = 0
      · simp [hφy]
      · simp only [hφy, ↓reduceIte, Int.sub_zero]
        exact two_dvd_sumInt_involution (2 ^ a) (fun x => x ^^^ φ y) (fun x => sM x y)
          (fun x hx => xor_lt_two_pow hx (hφ_lt y hy))
          (fun x _ => xor_cancel_right x (φ y))
          (fun x _ h1 => hφy ((xor_eq_zero_iff x (x ^^^ φ y)).mpr h1.symm |> fun h2 => by
            have : x ^^^ (x ^^^ φ y) = φ y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [this] at h2; exact h2))
          (fun x hx => hτM x y hx hy)
    rcases h2S with ⟨q, hq⟩; dsimp only [sM] at hq; omega
  rcases h32 with ⟨u1, hu1⟩
  rcases hrt with ⟨u2, hu2⟩
  let j := (S - 1) / 2
  have hSj : S = 2 * j + 1 := by omega
  have hcub : -8 * S ^ 3 + 16 * j - 24 = 32 * (-2 * j ^ 3 - 3 * j ^ 2 - j - 1) := by
    rw [hSj]; grind
  exact ⟨u1 + u2 + (-2 * j ^ 3 - 3 * j ^ 2 - j - 1), by dsimp only [S, j] at *; omega⟩

-- Tiny zero-context algebraic helpers (zero ∀-hypotheses → 1ms compile!)
private theorem ring_sq_sub1_sq (x : Int) : (x ^ 2 - 1) ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by grind
private theorem int_pow2 (x : Int) : x ^ 2 = x * x := by grind
private theorem chi_cases (r a b : Nat) : chi r a b = 1 ∨ chi r a b = -1 := signBit_cases _
private theorem ring_neg_sq (x : Int) : (-x) ^ 2 = x ^ 2 := by grind
private theorem ring_neg_pow4 (x : Int) : (-x) ^ 4 = x ^ 4 := by grind
private theorem ring_neg_sq_sub1_sq (x : Int) : ((-x) ^ 2 - 1) ^ 2 = (x ^ 2 - 1) ^ 2 := by grind
private theorem ring_64_sq (q : Int) : 64 * q ^ 2 = (8 * q) ^ 2 := by grind
private theorem ring_64_sq_add (a b : Int) : 64 * (a ^ 2 + b ^ 2) = (8 * a) ^ 2 + (8 * b) ^ 2 := by grind
private theorem ring_64_Msq (M : Int) : 64 * (M * M) = 8 * M * (8 * M) := by grind
private theorem ring_16_pow4 (q : Int) : 16 * q ^ 4 = (2 * q) ^ 4 := by grind
private theorem ring_16_2_pow4 (q : Int) : 16 * (2 * q ^ 4) = 2 * (2 * q) ^ 4 := by grind
private theorem ring_4_sq (q : Int) : 4 * q ^ 2 = (2 * q) ^ 2 := by grind
private theorem ring_four_sq (q : Int) : (4 * q) ^ 2 = 16 * (q * q) := by grind
private theorem ring_neg_mul3 (a b c : Int) : -(a * b * c) = (-a) * b * c := by grind
private theorem ring_2_quad (X Y M : Int) :
    2 * (X + Y - 4 * M * M + 4 * M) =
    (X - 2 * M * M + 2 * M) + (Y - 2 * M * M + 2 * M) + (Y - 2 * M * M + 2 * M) + (X - 2 * M * M + 2 * M) := by grind
private theorem ring_2_sqQ (X Y M : Int) :
    2 * (X - 2 * M * M + 2 * M + (Y - 2 * M * M + 2 * M)) = 2 * (X + Y - 4 * M * M + 4 * M) := by grind
private theorem mul_pm1_pm1 (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
private theorem div2_mul_sign (s a b : Int) (hs : s = 1 ∨ s = -1)
    (ha : 2 * (a / 2) = a) (hb : 2 * (b / 2) = b) (heq : a = s * b) :
    a / 2 = s * (b / 2) := by
  rcases hs with rfl | rfl <;> omega
private theorem div2_mul_sign2 (s p a b : Int) (hs : s = 1 ∨ s = -1) (hp : p = 1 ∨ p = -1)
    (ha : 2 * (a / 2) = a) (hb : 2 * (b / 2) = b) (heq : a = s * p * b) :
    a / 2 = s * (p * (b / 2)) := by
  rcases hs with rfl | rfl <;> rcases hp with rfl | rfl <;> omega

theorem G8_shifts_props (m d : Nat) (hm : m ≥ 3) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ m - 2) :
    let H := 2 ^ m
    let s1 := H - 1; let s2 := H * (H - 1); let s3 := d + H * d
    s1 < 2 ^ (2 * m) ∧ s2 < 2 ^ (2 * m) ∧ s3 < 2 ^ (2 * m) ∧
    s1 ≠ 0 ∧ (s2 ≠ 0 ∧ s2 ≠ s1) ∧ (s3 ≠ 0 ∧ s3 ≠ s1 ∧ s3 ≠ s2 ∧ s3 ≠ s1 ^^^ s2) := by
  dsimp only
  let H := 2 ^ m
  have hH8 : H ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hHpos : 0 < H := by omega
  have hK : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hH_le : H ≤ H * H := Nat.le_mul_of_pos_left H hHpos
  have hH_mul_le : H ≤ H * (H - 1) := by have := Nat.mul_le_mul_left H (by omega : 1 ≤ H - 1); omega
  have hs2_lt : H * (H - 1) < H * H := by
    have : H * (H - 1) + H = H * H := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hs3_lt : d + H * d < H * H := by
    have hle : H * (d + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have h12 : (H - 1) ^^^ (H * (H - 1)) = (H - 1) + H * (H - 1) := by
    have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 0) (a2 := 0) (b2 := H - 1) (by omega) hHpos
    simpa [H] using this
  have hs3_ne_s1 : d + H * d ≠ H - 1 := by
    have : H * 1 ≤ H * d := Nat.mul_le_mul_left H hd1
    omega
  have hs3_ne_s2 : d + H * d ≠ H * (H - 1) := by
    intro h
    have hm1 : (d + H * d) % H = (H * (H - 1)) % H := by rw [h]
    rw [add_mul_pow_mod (r := m) (by show d < 2 ^ m; omega)] at hm1
    have hm2 : (H * (H - 1)) % H = 0 := Nat.mul_mod_right H (H - 1)
    omega
  have hs3_ne_s12 : d + H * d ≠ (H - 1) ^^^ (H * (H - 1)) := by
    rw [h12]; intro h
    have hm1 : (d + H * d) % H = ((H - 1) + H * (H - 1)) % H := by rw [h]
    rw [add_mul_pow_mod (r := m) (by show d < 2 ^ m; omega),
        add_mul_pow_mod (r := m) (by show H - 1 < 2 ^ m; omega)] at hm1
    omega
  have hs1_lt : H - 1 < H * H := by omega
  have hs1_ne0 : H - 1 ≠ 0 := by omega
  have hs2_ne0 : H * (H - 1) ≠ 0 := by omega
  have hs2_ne1 : H * (H - 1) ≠ H - 1 := by omega
  have hs3_ne0 : d + H * d ≠ 0 := by omega
  rw [hK]
  exact ⟨hs1_lt, hs2_lt, hs3_lt, hs1_ne0, ⟨hs2_ne0, hs2_ne1⟩, ⟨hs3_ne0, hs3_ne_s1, hs3_ne_s2, hs3_ne_s12⟩⟩
private theorem ring_neg_sign_mul (s1 s2 a : Int) : -(s1 * s2 * a) = -(s1 * s2) * a := by grind
private theorem ring_wht_neg_sign (a b c d e : Int) : -(a * b * c) * d * e = -(c * (d * a) * (e * b)) := by grind
private theorem ring_j_flip (s1 s2 j c1 c2 : Int) : -(s1 * s2) * j * c1 * c2 = -(j * (s1 * c1) * (s2 * c2)) := by grind
private theorem ring_neg_mul_eq (a b : Int) : (-a) * b = -1 * (a * b) := by grind
private theorem ring_neg_eq_mul_neg (a b c : Int) : a * (-b) * c = -(a * b * c) := by grind
private theorem ring_mul_neg_mid (a b c : Int) : (-a) * b * c = -(a * b * c) := by grind
private theorem ring_mul_neg_neg (a b c : Int) : a * (-b) * (-c) = a * b * c := by grind
private theorem ring_s_neg1_p (s p : Int) : s * -1 * p = -s * p := by grind
private theorem ring_split_1 (p s c1 c2 : Int) : p * s * c1 * c2 + p * (1 - s) * c1 * c2 = p * c1 * c2 := by grind
private theorem ring_prod3 (e1 e2 e3 c1 c2 c3 : Int) :
    (1 + e1 * c1) * (1 + e2 * c2) * (1 + e3 * c3) =
    1 + e1 * c1 + e2 * c2 + e3 * c3 + (e1 * e2) * (c1 * c2) + (e1 * e3) * (c1 * c3) +
    (e2 * e3) * (c2 * c3) + (e1 * e2 * e3) * ((c1 * c2) * c3) := by grind
private theorem ring_two_sub1_prod (a b : Int) : (2 * a - 1) * (2 * b - 1) = 1 - 2 * a - 2 * b + 4 * (a * b) := by grind
private theorem ring_dc_pow4 (qM w0 : Int) :
    (16 * qM - w0) ^ 4 + (16 * qM + w0) ^ 4 - 2 * w0 ^ 4 =
    32 * (32 * qM) * (128 * qM ^ 3 + 3 * qM * w0 ^ 2) := by grind
private theorem ring_pair_sum (M a0 b0 a1 b1 pa0 pb0 pa1 pb1 : Int) :
    2 * (M * (a0 + b0) + M * (a1 + b1) - 4 * M * M + 4 * M) +
    2 * (M * (pb0 + pa0) + M * (pa1 + pb1) - 4 * M * M + 4 * M) =
    2 * M * ((a0 + pa0) + (b0 + pb0) + (a1 + pa1) + (b1 + pb1)) - 16 * M * M + 16 * M := by grind
private theorem ring_pair_SA (M a0 b0 a1 b1 pa0 pb0 pa1 pb1 o00 : Int)
    (hP : 2 * (M * (pa0 + pb0) + M * (pa1 + pb1) - 4 * M * M + 4 * M) = o00) :
    2 * M * ((a0 + pa0) + (b0 + pb0) + (a1 + pa1) + (b1 + pb1)) - 16 * M * M + 16 * M =
    2 * (M * (a0 + b0) + M * (a1 + b1)) + o00 - 8 * M * M + 8 * M := by grind
private theorem ring_pair_diff (M X1 X2 X3 X4 Y1 Y2 Y3 Y4 c1 c2 c3 c4 : Int)
    (h1 : Y1 - X1 = 32 * c1) (h2 : Y2 - X2 = 32 * c2) (h3 : Y3 - X3 = 32 * c3) (h4 : Y4 - X4 = 32 * c4) :
    2 * M * (X1 + X2 + X3 + X4) - 16 * M * M + 16 * M =
    2 * M * (Y1 + Y2 + Y3 + Y4) - 16 * M * M + 16 * M - 64 * M * (c1 + c2 + c3 + c4) := by grind
private theorem ring_pair_final (M u0 u1 d1 d2 d00 qM c1 c2 c3 c4 : Int) :
    2 * ((2 * u0 + 32 * M * d1) + (2 * u1 + 32 * M * d2)) + 64 * M * d00 - 64 * M * (4 * qM) + 8 * M -
    64 * M * (c1 + c2 + c3 + c4) - 4 * (u0 + u1 + 2 * M) =
    64 * M * (d1 + d2 + d00 - 4 * qM - (c1 + c2 + c3 + c4)) := by grind
private theorem ring_pair_rel (M qd qdp v0 v1 q64 : Int)
    (h : 4 * (8 * M) * qd + 4 * (8 * M) * qdp - 4 * (M * v0 + M * v1 + 2 * M) = 64 * M * q64) :
    4 * M * (8 * (qd + qdp) - (v0 + v1 + 2)) = 4 * M * (16 * q64) := by grind
private theorem ring_u_Q2_sq (u Q2 P : Nat) (h1 : 4 * Q2 = P) :
    (2 * (u + Q2) + 1) * (2 * (u + Q2) + 1) = (2 * u + 1) * (2 * u + 1) + P * ((2 * u + 1) + Q2) := by grind
private theorem ring_8_32 (a b : Int) : 8 * a * (32 * b) = 64 * a * (4 * b) := by grind
private theorem ring_8_8 (a b : Int) : 8 * (8 * a) * b = 64 * a * b := by grind
private theorem ring_mid_rel (M v qM qs : Int) (h : M * v - M * (16 * qM) + M = 8 * M * qs) :
    M * (v - 16 * qM + 1) = M * (8 * qs) := by grind

private theorem ind3_eq_prod (x1 x2 x3 x4 e1 e2 e3 : Int)
    (hx1 : x1 = 1 ∨ x1 = -1) (hx2 : x2 = 1 ∨ x2 = -1) (hx3 : x3 = 1 ∨ x3 = -1) (hx4 : x4 = 1 ∨ x4 = -1)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) :
    8 * (if x1 = e1 ∧ x2 = e2 ∧ x3 * x4 = e3 then (1 : Int) else 0) =
    (1 + e1 * x1) * (1 + e2 * x2) * (1 + e3 * (x3 * x4)) := by
  have h1 : (if x1 = e1 then (2 : Int) else 0) = 1 + e1 * x1 := by rcases hx1 with rfl | rfl <;> rcases he1 with rfl | rfl <;> decide
  have h2 : (if x2 = e2 then (2 : Int) else 0) = 1 + e2 * x2 := by rcases hx2 with rfl | rfl <;> rcases he2 with rfl | rfl <;> decide
  have h34 : x3 * x4 = 1 ∨ x3 * x4 = -1 := by rcases hx3 with rfl | rfl <;> rcases hx4 with rfl | rfl <;> decide
  have h3 : (if x3 * x4 = e3 then (2 : Int) else 0) = 1 + e3 * (x3 * x4) := by
    rcases h34 with h | h <;> rcases he3 with rfl | rfl <;> rw [h] <;> decide
  rw [← h1, ← h2, ← h3]; by_cases a : x1 = e1 <;> by_cases b : x2 = e2 <;> by_cases c : x3 * x4 = e3 <;> simp [a, b, c]

private theorem xor_mod2_dsq (a d : Nat) : (a ^^^ d) % 2 = (a % 2 + d % 2) % 2 := by
  have h1 := xor_mod4_eq_xor2 a d
  have h2 : (a ^^^ d) % 2 = (a ^^^ d) % 4 % 2 := by omega
  rw [h2, h1]; unfold xor2; omega

private theorem xor_bit1_eq (a d : Nat) : ((a ^^^ d) / 2) % 2 = ((a / 2) % 2 + (d / 2) % 2) % 2 := by
  have h1 := xor_mod4_eq_xor2 a d
  have h2 : (a ^^^ d) / 2 % 2 = (a ^^^ d) % 4 / 2 := by omega
  rw [h2, h1]; unfold xor2
  have ha : a / 2 % 2 = a % 4 / 2 := by omega
  have hd : d / 2 % 2 = d % 4 / 2 := by omega
  rw [ha, hd]
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha' | ha' | ha' | ha' <;>
  rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with hd' | hd' | hd' | hd' <;>
    simp [ha', hd']

private theorem j_sq_eq_of_sign (s a b : Int) (hs : s = 1 ∨ s = -1)
    (ha : a = 0 ∨ a = 2 ∨ a = -2) (hb : b = 0 ∨ b = 2 ∨ b = -2) (heq : a = s * b) :
    (a / 2) * (a / 2) = (b / 2) * (b / 2) := by
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

-- ============================================================================
-- SECTION 2: `G_8`-TRANSVERSAL REDUCTION `{d, d ^^^ (H-1)}` → `pair_sq4_eq_uns2`
-- ============================================================================

/-- `θ_{00}(k, u, v)` bit on `[0, H)^2` (`H = 2^(k-3)`). -/
@[inline] def th00_bit (k u v : Nat) : Nat :=
  (((1 + u % 2 + v % 2) % 2) * multBit (k - 2) u v + multBit (k - 1) u v) % 2

/-- `θ_{01}(k, u, v)` bit on `[0, H)^2` (`H = 2^(k-3)`). -/
@[inline] def th01_bit (k u v : Nat) : Nat :=
  (((u % 2 + v % 2) % 2) * multBit (k - 2) u v + multBit (k - 1) u v) % 2

/-- `d`-independent `±1` ratio `P_{00}` between `Jmode(d)` and `Jmode(d ^^^ (H-1))` (`ay = 0`). -/
@[inline] def P00_fn (k u v : Nat) : Int :=
  signBit ((u % 2) * (v % 2) + (u / 2) % 2 + (v / 2) % 2 + th00_bit k u v)

/-- `d`-independent `±1` ratio `P_{01}` between `Jmode(d)` and `Jmode(d ^^^ (H-1))` (`ay = 1`). -/
@[inline] def P01_fn (k u v : Nat) : Int :=
  signBit (u % 2 + v % 2 + (u % 2) * (v % 2) + (u / 2) % 2 + (v / 2) % 2 + th01_bit k u v)

/-- Support indicator bit of `Jmode k d d 0 (1 - d%2) 0 0` on `[0, H)^2`. -/
@[inline] def ind00_bit (k d u v : Nat) : Nat :=
  (th00_bit k u v + th00_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (u % 2 + v % 2)) % 2

/-- Support indicator bit of `Jmode k d d 0 (1 - d%2) 0 1` on `[0, H)^2`. -/
@[inline] def ind01_bit (k d u v : Nat) : Nat :=
  (th01_bit k u v + th01_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (1 + u % 2 + v % 2)) % 2

/-- Signed `±1` support-difference function `g_{00}(k, d)` on `[0, H)^2`. -/
@[inline] def g00_fn (k d u v : Nat) : Int := signBit (ind00_bit k d u v)

/-- Signed `±1` support-difference function `g_{01}(k, d)` on `[0, H)^2`. -/
@[inline] def g01_fn (k d u v : Nat) : Int := signBit (ind01_bit k d u v)

/-- 4th-moment sum `u00_sum k d = ∑_{bu, bv < H} (wht2D (k-3) (g00_fn k d) bu bv / 16)^4`. -/
def u00_sum (k d : Nat) : Int :=
  sumInt (2 ^ (k - 3)) (fun bu => sumInt (2 ^ (k - 3)) (fun bv => (wht2D (k - 3) (g00_fn k d) bu bv / 16) ^ 4))

/-- 4th-moment sum `u01_sum k d = ∑_{bu, bv < H} (wht2D (k-3) (g01_fn k d) bu bv / 16)^4`. -/
def u01_sum (k d : Nat) : Int :=
  sumInt (2 ^ (k - 3)) (fun bu => sumInt (2 ^ (k - 3)) (fun bv => (wht2D (k - 3) (g01_fn k d) bu bv / 16) ^ 4))

/-- Normalized 4th moment `u00_val k d = u00_sum k d / M` (`M = 2^(2k - 9)`). -/
def u00_val (k d : Nat) : Int := u00_sum k d / (2 : Int) ^ (2 * k - 9)

/-- Normalized 4th moment `u01_val k d = u01_sum k d / M` (`M = 2^(2k - 9)`). -/
def u01_val (k d : Nat) : Int := u01_sum k d / (2 : Int) ^ (2 * k - 9)

-- ----------------------------------------------------------------------------
-- 2.1: Exact pointwise `P00/P01` ratio `Jmode_comp_P_ratio` (ALL `k ≥ 6`, `d < H`)
-- ----------------------------------------------------------------------------

/-- Helper: `J4sum` with `ax = 0` equals `JsumGen`! -/
private theorem J4sum_eq_JsumGen (P0 P1 u4 v4 ap4 aq4 sig t ay : Nat) (hay : ay < 2) :
    J4sum P0 P1 u4 v4 ap4 aq4 sig t 0 ay =
    JsumGen (P0 % 8) (P1 % 8) (1 + 2 * v4) (1 + 2 * u4)
      (1 + 2 * xor2 v4 aq4) (1 + 2 * xor2 u4 ap4) sig t ay := by
  unfold J4sum JsumGen
  dsimp only
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero, Nat.zero_add]
  have h0 : pm1 0 = 1 := rfl
  have hm1 : ∀ a, a % 8 % 8 = a % 8 := fun a => by omega
  have hm2 : ∀ a b, (a % 8 + b) % 8 = (a + b) % 8 := fun a b => by omega
  have hm3 : ∀ a b c, (a % 8 + b + c) % 8 = (a + b + c) % 8 := fun a b c => by omega
  rw [h0, Int.one_mul]
  rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
  · simp only [Nat.zero_mul, h0, Int.one_mul, hm1, hm2, hm3]
  · simp only [Nat.mul_one, Int.one_mul, hm1, hm2, hm3]

/-- Helper: `(8 - (1 + 2 * x)) % 8 = 1 + 2 * xor2 x 3` for `x < 4`! -/
private theorem neg_odd_mod8_eq_xor3 (x : Nat) (hx : x < 4) :
    (8 - (1 + 2 * x)) % 8 = 1 + 2 * xor2 x 3 := by
  unfold xor2; rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide

private theorem xor2_assoc_3 (x d4 : Nat) (hx : x < 4) (hd : d4 < 4) :
    xor2 x (xor2 d4 3) = xor2 (xor2 x d4) 3 := by
  unfold xor2
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : d4 = 0 ∨ d4 = 1 ∨ d4 = 2 ∨ d4 = 3) with rfl | rfl | rfl | rfl <;> decide

private theorem hm1_mod4 (k : Nat) (hk : k ≥ 5) : (2 ^ (k - 3) - 1) % 4 = 3 := by
  have h4 : 4 ∣ 2 ^ (k - 3) := by
    refine ⟨2 ^ (k - 5), ?_⟩
    have h : k - 3 = 2 + (k - 5) := by omega
    rw [h, Nat.pow_add]
  rcases h4 with ⟨q, hq⟩
  have hpos : 0 < 2 ^ (k - 3) := Nat.two_pow_pos _
  omega

private theorem xor2_lt4_dsq (a b : Nat) : xor2 a b < 4 := by
  unfold xor2; omega

/-- Zero-context wrapper for `thm_G_L3b_P_ratio`! -/
private theorem L3b_ratio_apply (d0 d1 u4 v4 s0 s1 : Nat)
    (hd0 : d0 < 2) (hd1 : d1 < 2) (hu4 : u4 < 4) (hv4 : v4 < 4) :
    let d4 := d0 + 2 * d1
    let a0 := 1 + 2 * v4; let b0 := 1 + 2 * u4
    let a1 := 1 + 2 * xor2 v4 d4; let b1 := 1 + 2 * xor2 u4 d4
    let a2 := (8 - a1) % 8; let b2 := (8 - b1) % 8
    let p1 := u4 % 2; let p2 := (u4 / 2) % 2
    let q1 := v4 % 2; let q2 := (v4 / 2) % 2
    let th00 := (((1 + p1 + q1) % 2) * (s0 % 2) + (s0 / 2) % 2) % 2
    let th01 := (((p1 + q1) % 2) * (s0 % 2) + (s0 / 2) % 2) % 2
    let p00 := signBit (p1 * q1 + p2 + q2 + th00)
    let p01 := signBit (p1 + q1 + p1 * q1 + p2 + q2 + th01)
    let sgn00 := signBit (1 - d0)
    let s1c := (s1 + 16 - a1 - b1) % 8
    JsumGen s0 s1c a0 b0 a2 b2 0 d0       0 = sgn00 * p00 * JsumGen s0 s1 a0 b0 a1 b1 1 d0       0 ∧
    JsumGen s0 s1c a0 b0 a2 b2 1 (1 - d0) 0 = -sgn00 * p00 * JsumGen s0 s1 a0 b0 a1 b1 0 (1 - d0) 0 ∧
    JsumGen s0 s1c a0 b0 a2 b2 0 d0       1 = p01 * JsumGen s0 s1 a0 b0 a1 b1 0 (1 - d0) 1 ∧
    JsumGen s0 s1c a0 b0 a2 b2 1 (1 - d0) 1 = p01 * JsumGen s0 s1 a0 b0 a1 b1 1 d0       1 := by
  have h := thm_G_L3b_P_ratio d0 d1 u4 v4 s0 s1 hd0 hd1 hu4 hv4
  simpa only [signBit_eq_pm1] using h

/-- **EXACT POINTWISE `P00/P01` RATIO BETWEEN `d` AND `d' = d ^^^ (H - 1)` (ALL `k ≥ 6`, ALL `d, u0, v0 < H`)**:
    Used BOTH in Section 2 (at level `k`) AND in Section 4 Part (B) (at level `k - 1`)! -/
theorem Jmode_comp_P_ratio (k d u0 v0 : Nat) (hk : k ≥ 6)
    (hd : d < 2 ^ (k - 3)) (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) :
    let H := 2 ^ (k - 3)
    let d' := d ^^^ (H - 1)
    let d0 := d % 2
    let sgn00 := signBit (1 - d0)
    Jmode k d' d' 0 d0       0 0 u0 v0 = sgn00 * P00_fn k u0 v0 * Jmode k d d 1 d0       0 0 u0 v0 ∧
    Jmode k d' d' 1 (1 - d0) 0 0 u0 v0 = -sgn00 * P00_fn k u0 v0 * Jmode k d d 0 (1 - d0) 0 0 u0 v0 ∧
    Jmode k d' d' 0 d0       0 1 u0 v0 = P01_fn k u0 v0 * Jmode k d d 0 (1 - d0) 0 1 u0 v0 ∧
    Jmode k d' d' 1 (1 - d0) 0 1 u0 v0 = P01_fn k u0 v0 * Jmode k d d 1 d0       0 1 u0 v0 := by
  dsimp only
  let H := 2 ^ (k - 3)
  let d' := d ^^^ (H - 1)
  have hHpos : 0 < H := Nat.two_pow_pos (k - 3)
  have hHm1 : H - 1 < H := by omega
  have hd' : d' < H := xor_lt_two_pow hd hHm1
  have hu_d : u0 ^^^ d < H := xor_lt_two_pow hu0 hd
  have hv_d : v0 ^^^ d < H := xor_lt_two_pow hv0 hd
  have hu_d' : u0 ^^^ d' = (u0 ^^^ d) ^^^ (H - 1) := (Nat.xor_assoc u0 d (H - 1)).symm
  have hv_d' : v0 ^^^ d' = (v0 ^^^ d) ^^^ (H - 1) := (Nat.xor_assoc v0 d (H - 1)).symm
  have hP_comp : P_val k (u0 ^^^ d') (v0 ^^^ d') % 8 =
      (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 + 16 - (1 + 2 * ((v0 ^^^ d) % 4)) - (1 + 2 * ((u0 ^^^ d) % 4))) % 8 := by
    rw [hu_d', hv_d']
    have h0 := P_val_xor_Hm1_Hm1 k (u0 ^^^ d) (v0 ^^^ d) 0 0 (by omega) hu_d hv_d (by decide) (by decide)
    dsimp only at h0; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.sub_zero] at h0
    rw [h0]
    have ha : (u0 ^^^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hb : (v0 ^^^ d) % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  have hd4_eq : d % 4 = d % 2 + 2 * (d / 2 % 2) := by omega
  have hd'4_eq : d' % 4 = xor2 (d % 4) 3 := by
    dsimp only [d']; rw [xor_mod4_eq_xor2, hm1_mod4 k (by omega)]
  have hx_u : xor2 (u0 % 4) (d' % 4) = xor2 (xor2 (u0 % 4) (d % 4)) 3 := by
    rw [hd'4_eq]; exact xor2_assoc_3 (u0 % 4) (d % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hx_v : xor2 (v0 % 4) (d' % 4) = xor2 (xor2 (v0 % 4) (d % 4)) 3 := by
    rw [hd'4_eq]; exact xor2_assoc_3 (v0 % 4) (d % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have ha2 : 1 + 2 * xor2 (v0 % 4) (d' % 4) = (8 - (1 + 2 * xor2 (v0 % 4) (d % 4))) % 8 := by
    rw [hx_v]; exact (neg_odd_mod8_eq_xor3 _ (xor2_lt4_dsq _ _)).symm
  have hb2 : 1 + 2 * xor2 (u0 % 4) (d' % 4) = (8 - (1 + 2 * xor2 (u0 % 4) (d % 4))) % 8 := by
    rw [hx_u]; exact (neg_odd_mod8_eq_xor3 _ (xor2_lt4_dsq _ _)).symm
  have hP00_eq : P00_fn k u0 v0 =
      signBit ((u0 % 4 % 2) * (v0 % 4 % 2) + (u0 % 4 / 2) % 2 + (v0 % 4 / 2) % 2 +
        (((1 + u0 % 4 % 2 + v0 % 4 % 2) % 2) * (P_val k u0 v0 % 8 % 2) + (P_val k u0 v0 % 8 / 2) % 2) % 2) := by
    unfold P00_fn th00_bit
    rw [← P_val_mod2 k u0 v0, ← P_val_div2_mod2 k u0 v0 (by omega),
        show u0 % 4 % 2 = u0 % 2 by omega, show v0 % 4 % 2 = v0 % 2 by omega,
        show u0 % 4 / 2 % 2 = u0 / 2 % 2 by omega, show v0 % 4 / 2 % 2 = v0 / 2 % 2 by omega,
        show P_val k u0 v0 % 8 % 2 = P_val k u0 v0 % 2 by omega,
        show P_val k u0 v0 % 8 / 2 % 2 = P_val k u0 v0 / 2 % 2 by omega]
  have hP01_eq : P01_fn k u0 v0 =
      signBit (u0 % 4 % 2 + v0 % 4 % 2 + (u0 % 4 % 2) * (v0 % 4 % 2) + (u0 % 4 / 2) % 2 + (v0 % 4 / 2) % 2 +
        (((u0 % 4 % 2 + v0 % 4 % 2) % 2) * (P_val k u0 v0 % 8 % 2) + (P_val k u0 v0 % 8 / 2) % 2) % 2) := by
    unfold P01_fn th01_bit
    rw [← P_val_mod2 k u0 v0, ← P_val_div2_mod2 k u0 v0 (by omega),
        show u0 % 4 % 2 = u0 % 2 by omega, show v0 % 4 % 2 = v0 % 2 by omega,
        show u0 % 4 / 2 % 2 = u0 / 2 % 2 by omega, show v0 % 4 / 2 % 2 = v0 / 2 % 2 by omega,
        show P_val k u0 v0 % 8 % 2 = P_val k u0 v0 % 2 by omega,
        show P_val k u0 v0 % 8 / 2 % 2 = P_val k u0 v0 / 2 % 2 by omega]
  have hL := L3b_ratio_apply (d % 2) (d / 2 % 2) (u0 % 4) (v0 % 4)
    (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  dsimp only at hL
  rw [← hd4_eq, ← ha2, ← hb2, ← xor_mod4_eq_xor2 v0 d, ← xor_mod4_eq_xor2 u0 d,
      ← hP_comp, ← hP00_eq, ← hP01_eq] at hL
  have hrew : ∀ s t ay, ay < 2 →
      Jmode k d' d' s t 0 ay u0 v0 =
      JsumGen (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d') (v0 ^^^ d') % 8)
        (1 + 2 * (v0 % 4)) (1 + 2 * (u0 % 4))
        (1 + 2 * xor2 (v0 % 4) (d' % 4)) (1 + 2 * xor2 (u0 % 4) (d' % 4)) s t ay := fun s t ay hay => by
    rw [Jmode_eq_J4sum k d' d' s t 0 ay u0 v0 (by omega) hd' hd' hu0 hv0,
        J4sum_eq_JsumGen _ _ _ _ _ _ s t ay hay]
    simp only [Nat.mod_mod]
  have hrew_d : ∀ s t ay, ay < 2 →
      Jmode k d d s t 0 ay u0 v0 =
      JsumGen (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
        (1 + 2 * (v0 % 4)) (1 + 2 * (u0 % 4))
        (1 + 2 * xor2 (v0 % 4) (d % 4)) (1 + 2 * xor2 (u0 % 4) (d % 4)) s t ay := fun s t ay hay => by
    rw [Jmode_eq_J4sum k d d s t 0 ay u0 v0 (by omega) hd hd hu0 hv0,
        J4sum_eq_JsumGen _ _ _ _ _ _ s t ay hay]
    simp only [Nat.mod_mod]
  rw [hrew 0 (d % 2) 0 (by decide), hrew 1 (1 - d % 2) 0 (by decide),
      hrew 0 (d % 2) 1 (by decide), hrew 1 (1 - d % 2) 1 (by decide),
      hrew_d 1 (d % 2) 0 (by decide), hrew_d 0 (1 - d % 2) 0 (by decide),
      hrew_d 0 (1 - d % 2) 1 (by decide), hrew_d 1 (d % 2) 1 (by decide)]
  rw [xor_mod4_eq_xor2 v0 d, xor_mod4_eq_xor2 u0 d] at hL
  exact hL

-- ----------------------------------------------------------------------------
-- 2.2: Exact support indicators `(Jmode k d d 0 (1-d0) 0 ay / 2)^2 = ind_ay`
-- ----------------------------------------------------------------------------

/-- 256-state pure-kernel `rfl` check for `|Jmode k d d 0 (1-d0) 0 1| = 2 * ind01_bit`! -/
def check_J01_f3_diag_state (d0 d1 p1 q1 P0 P1 : Nat) : Bool :=
  let d4 := d0 + 2 * d1
  let a0 := 1 + 2 * q1; let b0 := 1 + 2 * p1
  let a1 := 1 + 2 * xor2 q1 d4; let b1 := 1 + 2 * xor2 p1 d4
  let m00 := modeNat8 P0 P1 0 (1 - d0)
  let m10 := modeNat8 ((P0 + a0) % 8) ((P1 + a1) % 8) 0 (1 - d0)
  let m01 := modeNat8 ((P0 + b0) % 8) ((P1 + b1) % 8) 0 (1 - d0)
  let m11 := modeNat8 ((P0 + a0 + b0) % 8) ((P1 + a1 + b1) % 8) 0 (1 - d0)
  let s := m00 + m10 + 4 - m01 - m11
  let absJ := if s ≥ 4 then s - 4 else 4 - s
  let th0 := (((p1 + q1) % 2) * (P0 % 2) + (P0 / 2) % 2) % 2
  let th1 := (((p1 + q1) % 2) * (P1 % 2) + (P1 / 2) % 2) % 2
  let pred := (th0 + th1 + d0 * (1 + p1 + q1)) % 2
  absJ == 2 * pred

def check_J01_f3_diag_all : Bool :=
  all1 fun d0 => all1 fun d1 => all1 fun p1 => all1 fun q1 =>
  all2 fun P0 => all2 fun P1 => check_J01_f3_diag_state d0 d1 p1 q1 P0 P1

theorem check_J01_f3_diag_all_true : check_J01_f3_diag_all = true := rfl

private theorem all1_d {p : Nat → Bool} (h : all1 p = true) {x : Nat} (hx : x < 2) : p x = true := by
  unfold all1 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl; exact h.1; exact h.2

private theorem all2_d {p : Nat → Bool} (h : all2 p = true) {x : Nat} (hx : x < 4) : p x = true := by
  unfold all2 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- Exact `|Jmode k d d 0 (1 - d%2) 0 1|` formula on `[0, H)^2` (ALL `k ≥ 5`). -/
private theorem thm_J01_f3_diag_abs (d0 d1 u4 v4 P0 P1 : Nat) (hd0 : d0 < 2) (hd1 : d1 < 2) :
    let d4 := d0 + 2 * d1
    let p1 := u4 % 2; let q1 := v4 % 2
    let th0 := (((p1 + q1) % 2) * (P0 % 2) + (P0 / 2) % 2) % 2
    let th1 := (((p1 + q1) % 2) * (P1 % 2) + (P1 / 2) % 2) % 2
    (J4sum P0 P1 u4 v4 d4 d4 0 (1 - d0) 0 1).natAbs =
      2 * ((th0 + th1 + d0 * (1 + p1 + q1)) % 2) := by
  dsimp only
  rw [J4sum_reduce P0 P1 u4 v4 _ _ 0 (1 - d0) 0 1]
  have hpm_abs : ∀ s (x : Int), (pm1 s * x).natAbs = x.natAbs := by
    intro s x; unfold pm1; split <;> simp
  rw [hpm_abs]
  have hst := check_J01_f3_diag_all_true; unfold check_J01_f3_diag_all at hst
  have hst := all1_d hst hd0; have hst := all1_d hst hd1
  have hst := all1_d hst (Nat.mod_lt u4 (by decide))
  have hst := all1_d hst (Nat.mod_lt v4 (by decide))
  have hst := all2_d hst (Nat.mod_lt P0 (by decide))
  have hst := all2_d hst (Nat.mod_lt P1 (by decide))
  unfold check_J01_f3_diag_state at hst; dsimp only at hst
  have hEq := beq_iff_eq.mp hst
  have hp08 : P0 % 4 % 8 = P0 % 4 := by omega
  have hp18 : P1 % 4 % 8 = P1 % 4 := by omega
  have habs : ∀ s : Nat, (((s : Int) - 4).natAbs : Nat) = if s ≥ 4 then s - 4 else 4 - s := by
    intro s; by_cases h : s ≥ 4 <;> simp [h] <;> omega
  have hm_le : ∀ a b s t, modeNat8 a b s t ≤ 2 := by
    intro a b s t; dsimp only [modeNat8]; split <;> (try split) <;> omega
  let sNat := modeNat8 (P0 % 4) (P1 % 4) 0 (1 - d0) +
      modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * d1))) % 8) 0 (1 - d0) +
      4 -
      modeNat8 ((P0 % 4 + (1 + 2 * (u4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * d1))) % 8) 0 (1 - d0) -
      modeNat8 ((P0 % 4 + (1 + 2 * (v4 % 2)) + (1 + 2 * (u4 % 2))) % 8)
               ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * d1)) + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * d1))) % 8) 0 (1 - d0)
  have hJ : (J4sum (P0 % 4) (P1 % 4) (u4 % 2) (v4 % 2) (d0 + 2 * d1) (d0 + 2 * d1) 0 (1 - d0) 0 1).natAbs =
      if sNat ≥ 4 then sNat - 4 else 4 - sNat := by
    rw [← habs]; congr 1
    unfold J4sum pm1
    simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add,
      Nat.zero_mod, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, Int.one_mul, modeVal8_eq_nat, hp08, hp18]
    have hle1 := hm_le ((P0 % 4 + (1 + 2 * (u4 % 2))) % 8) ((P1 % 4 + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * d1))) % 8) 0 (1 - d0)
    have hle2 := hm_le ((P0 % 4 + (1 + 2 * (v4 % 2)) + (1 + 2 * (u4 % 2))) % 8)
                       ((P1 % 4 + (1 + 2 * xor2 (v4 % 2) (d0 + 2 * d1)) + (1 + 2 * xor2 (u4 % 2) (d0 + 2 * d1))) % 8) 0 (1 - d0)
    have hsub : ∀ a b c d : Nat, c ≤ 2 → d ≤ 2 →
        ((a : Int) - 1) + ((b : Int) - 1) + (-1 * ((c : Int) - 1)) + (-1 * ((d : Int) - 1)) =
        (((a + b + 4 - c - d : Nat) : Int) - 4) := fun a b c d hc hd => by omega
    exact hsub _ _ _ _ hle1 hle2
  rw [hJ]; change (if sNat ≥ 4 then sNat - 4 else 4 - sNat) = _ at hEq ⊢; rw [hEq]
  have hm0 : P0 % 4 % 2 = P0 % 2 := by omega
  have hm1 : P1 % 4 % 2 = P1 % 2 := by omega
  have hd0' : P0 % 4 / 2 % 2 = P0 / 2 % 2 := by omega
  have hd1' : P1 % 4 / 2 % 2 = P1 / 2 % 2 := by omega
  rw [hm0, hm1, hd0', hd1']

private theorem j00_abs_to_ind (x : Int) (d0 d1 p1 q1 dCh dAh : Nat)
    (hx : x = 0 ∨ x = 2 ∨ x = -2) (hd0 : d0 < 2) (hdCh : dCh < 2) (hdAh : dAh < 2)
    (ha : (x.natAbs : Int) - 1 =
      if dCh = 0 then signBit (1 + d0 * (d1 + d1) + dAh + d0 * (p1 + q1))
      else signBit ((1 - d0) * (d1 + d1) + dAh + (1 - d0) * (p1 + q1))) :
    (x / 2) * (x / 2) = (((1 + (p1 + q1)) % 2 * dCh + dAh + d0 * (p1 + q1)) % 2 : Nat) := by
  have hsq : (x / 2) * (x / 2) = (x.natAbs : Int) / 2 := by rcases hx with rfl | rfl | rfl <;> decide
  rw [hsq]; unfold signBit at ha
  rcases (by omega : d0 = 0 ∨ d0 = 1) with rfl | rfl <;>
  rcases (by omega : dCh = 0 ∨ dCh = 1) with rfl | rfl <;>
  simp only [Nat.zero_mul, Nat.one_mul, Nat.sub_zero, Nat.sub_self, ↓reduceIte] at ha ⊢ <;>
  split at ha <;> omega

private theorem ind00_bit_combine (p q d0 m0 m1 c0 c1 : Nat) :
    ((((1 + p + q) % 2 * m0 + c0) % 2 + ((1 + p + q) % 2 * m1 + c1) % 2 + d0 * (p + q)) % 2) =
    (((1 + (p + q)) % 2 * ((m0 + m1) % 2) + (c0 + c1) % 2 + d0 * (p + q)) % 2) := by
  have hp : (1 + p + q) % 2 = 0 ∨ (1 + p + q) % 2 = 1 := by omega
  have hpar : (1 + (p + q)) % 2 = (1 + p + q) % 2 := by omega
  rw [hpar]; rcases hp with h | h <;> rw [h] <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] <;> omega

private theorem j_pair_sq_one (a b : Int) (ha : a = 0 ∨ a = 2 ∨ a = -2) (hb : b = 0 ∨ b = 2 ∨ b = -2)
    (h : a.natAbs + b.natAbs = 2) : (a / 2) * (a / 2) + (b / 2) * (b / 2) = 1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- Exact indicator squares `(Jmode k d d 0 (1 - d%2) 0 ay / 2)^2 = ind_ay` on `[0, H)^2`! -/
theorem Jmode_diag_sq_eq_ind (k d u0 v0 : Nat) (hk : k ≥ 6)
    (hd : d < 2 ^ (k - 3)) (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) :
    let fA0 := Jmode k d d 0 (1 - d % 2) 0 0 u0 v0 / 2
    let fB0 := Jmode k d d 1 (d % 2)     0 0 u0 v0 / 2
    let fA1 := Jmode k d d 0 (1 - d % 2) 0 1 u0 v0 / 2
    let fB1 := Jmode k d d 1 (d % 2)     0 1 u0 v0 / 2
    (fA0 * fA0 = (ind00_bit k d u0 v0 : Int) ∧ fB0 * fB0 = 1 - (ind00_bit k d u0 v0 : Int) ∧
     fB0 * fB0 - fA0 * fA0 = g00_fn k d u0 v0) ∧
    (fA1 * fA1 = (ind01_bit k d u0 v0 : Int) ∧ fB1 * fB1 = 1 - (ind01_bit k d u0 v0 : Int) ∧
     fB1 * fB1 - fA1 * fA1 = g01_fn k d u0 v0) := by
  dsimp only
  have ⟨hL1a, hJval⟩ := family3_Jdom_props k d d hk hd hd rfl
  dsimp only at hL1a hJval
  have hA0_v := hJval 0 0 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
  have hB0_v := hJval 1 0 0 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
  have hA1_v := hJval 0 0 1 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
  have hB1_v := hJval 1 0 1 (by decide) (by decide) (by decide) u0 v0 hu0 hv0
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hA0_v hB0_v hA1_v hB1_v
  have hsum_abs := hL1a u0 v0 hu0 hv0
  have hd4_eq : d % 4 = d % 2 + 2 * (d / 2 % 2) := by omega
  have hpar_uv : ((u0 ^^^ d) % 2 + (v0 ^^^ d) % 2) % 2 = (u0 % 2 + v0 % 2) % 2 := by
    rw [xor_mod2_dsq u0 d, xor_mod2_dsq v0 d]; omega
  have hsq0 : (Jmode k d d 0 (1 - d % 2) 0 0 u0 v0 / 2) * (Jmode k d d 0 (1 - d % 2) 0 0 u0 v0 / 2) =
      (ind00_bit k d u0 v0 : Int) := by
    have hJ := Jmode_eq_J4sum k d d 0 (1 - d % 2) 0 0 u0 v0 (by omega) hd hd hu0 hv0
    have ha := thm_J00_f3_abs (d % 2) (d / 2 % 2) (d / 2 % 2) (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    dsimp only at ha; rw [← hd4_eq, ← hJ] at ha
    have hm0 : P_val k u0 v0 % 8 % 2 = multBit (k - 2) u0 v0 := by
      rw [← P_val_mod2 k u0 v0]; omega
    have hm1 : P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 % 2 = multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d) := by
      rw [← P_val_mod2 k (u0 ^^^ d) (v0 ^^^ d)]; omega
    have hd0' : P_val k u0 v0 % 8 / 2 % 2 = multBit (k - 1) u0 v0 := by
      rw [← P_val_div2_mod2 k u0 v0 (by omega)]; omega
    have hd1' : P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2 = multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d) := by
      rw [← P_val_div2_mod2 k (u0 ^^^ d) (v0 ^^^ d) (by omega)]; omega
    have hu42 : u0 % 4 % 2 = u0 % 2 := by omega
    have hv42 : v0 % 4 % 2 = v0 % 2 := by omega
    rw [hm0, hm1, hd0', hd1', hu42, hv42] at ha
    have hind_eq : ind00_bit k d u0 v0 =
        ((1 + (u0 % 2 + v0 % 2)) % 2 * ((multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2) +
         (multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 +
         (d % 2) * (u0 % 2 + v0 % 2)) % 2 := by
      unfold ind00_bit th00_bit
      have h1 : (1 + (u0 ^^^ d) % 2 + (v0 ^^^ d) % 2) % 2 = (1 + u0 % 2 + v0 % 2) % 2 := by omega
      rw [h1]; exact ind00_bit_combine (u0 % 2) (v0 % 2) (d % 2) _ _ _ _
    rw [hind_eq]
    exact j00_abs_to_ind _ (d % 2) (d / 2 % 2) (u0 % 2) (v0 % 2)
      ((multBit (k - 2) u0 v0 + multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d)) % 2)
      ((multBit (k - 1) u0 v0 + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2)
      hA0_v (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ha
  have hsq1 : (Jmode k d d 0 (1 - d % 2) 0 1 u0 v0 / 2) * (Jmode k d d 0 (1 - d % 2) 0 1 u0 v0 / 2) =
      (ind01_bit k d u0 v0 : Int) := by
    have hJ := Jmode_eq_J4sum k d d 0 (1 - d % 2) 0 1 u0 v0 (by omega) hd hd hu0 hv0
    have ha := thm_J01_f3_diag_abs (d % 2) (d / 2 % 2) (u0 % 4) (v0 % 4)
      (P_val k u0 v0 % 8) (P_val k (u0 ^^^ d) (v0 ^^^ d) % 8)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    dsimp only at ha; rw [← hd4_eq, ← hJ] at ha
    have hm0 : P_val k u0 v0 % 8 % 2 = multBit (k - 2) u0 v0 := by rw [← P_val_mod2 k u0 v0]; omega
    have hm1 : P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 % 2 = multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d) := by
      rw [← P_val_mod2 k (u0 ^^^ d) (v0 ^^^ d)]; omega
    have hd0' : P_val k u0 v0 % 8 / 2 % 2 = multBit (k - 1) u0 v0 := by
      rw [← P_val_div2_mod2 k u0 v0 (by omega)]; omega
    have hd1' : P_val k (u0 ^^^ d) (v0 ^^^ d) % 8 / 2 % 2 = multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d) := by
      rw [← P_val_div2_mod2 k (u0 ^^^ d) (v0 ^^^ d) (by omega)]; omega
    rw [hm0, hm1, hd0', hd1'] at ha
    have hind_eq : ind01_bit k d u0 v0 =
        ((((u0 % 4 % 2 + v0 % 4 % 2) % 2 * multBit (k - 2) u0 v0 + multBit (k - 1) u0 v0) % 2 +
          ((u0 % 4 % 2 + v0 % 4 % 2) % 2 * multBit (k - 2) (u0 ^^^ d) (v0 ^^^ d) + multBit (k - 1) (u0 ^^^ d) (v0 ^^^ d)) % 2 +
          (d % 2) * (1 + u0 % 4 % 2 + v0 % 4 % 2)) % 2) := by
      unfold ind01_bit th01_bit
      have hu42 : u0 % 4 % 2 = u0 % 2 := by omega
      have hv42 : v0 % 4 % 2 = v0 % 2 := by omega
      rw [hpar_uv, hu42, hv42]
    rw [hind_eq]
    have hsq_nat : ∀ x : Int, (x = 0 ∨ x = 2 ∨ x = -2) → (x / 2) * (x / 2) = (x.natAbs : Int) / 2 := by
      intro x hx; rcases hx with rfl | rfl | rfl <;> decide
    rw [hsq_nat _ hA1_v, ha]; omega
  have hpart0 : (Jmode k d d 0 (1 - d % 2) 0 0 u0 v0 / 2) * (Jmode k d d 0 (1 - d % 2) 0 0 u0 v0 / 2) +
      (Jmode k d d 1 (d % 2) 0 0 u0 v0 / 2) * (Jmode k d d 1 (d % 2) 0 0 u0 v0 / 2) = 1 :=
    j_pair_sq_one _ _ hA0_v hB0_v hsum_abs.2.2.2.2.1
  have hpart1 : (Jmode k d d 0 (1 - d % 2) 0 1 u0 v0 / 2) * (Jmode k d d 0 (1 - d % 2) 0 1 u0 v0 / 2) +
      (Jmode k d d 1 (d % 2) 0 1 u0 v0 / 2) * (Jmode k d d 1 (d % 2) 0 1 u0 v0 / 2) = 1 :=
    j_pair_sq_one _ _ hA1_v hB1_v hsum_abs.2.2.2.2.2
  have hg0 : 1 - 2 * (ind00_bit k d u0 v0 : Int) = g00_fn k d u0 v0 := by
    unfold g00_fn signBit
    have hlt : ind00_bit k d u0 v0 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : ind00_bit k d u0 v0 = 0 ∨ ind00_bit k d u0 v0 = 1) with h | h <;> simp [h]
  have hg1 : 1 - 2 * (ind01_bit k d u0 v0 : Int) = g01_fn k d u0 v0 := by
    unfold g01_fn signBit
    have hlt : ind01_bit k d u0 v0 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : ind01_bit k d u0 v0 = 0 ∨ ind01_bit k d u0 v0 = 1) with h | h <;> simp [h]
  exact ⟨⟨hsq0, by omega, by omega⟩, ⟨hsq1, by omega, by omega⟩⟩

-- ----------------------------------------------------------------------------
-- 2.3: Exact `P00, P01` collapse to `odd_sqdiff_00 k`
-- ----------------------------------------------------------------------------

private theorem chi_two_left (m x : Nat) (hm : m ≥ 2) : chi m 2 x = signBit ((x / 2) % 2) := by
  have hm2 : m = (m - 2) + 1 + 1 := by omega
  have hdot : ∀ r a, dot2 r 0 a = 0 := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ k ih => intro a; simp [dot2, ih]
  rw [hm2]; unfold chi; simp only [dot2, hdot]; apply signBit_eq_of_mod2; omega

private theorem chi_three_left (m x : Nat) (hm : m ≥ 2) : chi m 3 x = signBit (x % 2 + (x / 2) % 2) := by
  have h3 : (3 : Nat) = 1 ^^^ 2 := rfl
  rw [h3, chi_xor_left, chi_one_left m x (by omega), chi_two_left m x hm, ← signBit_add]

/-- Exact `P00, P01` frequency-shift link to `Jmode k 0 0 1 0 0 ay / 2`! -/
private theorem P00_P01_eq_chi_J00 (k u0 v0 : Nat) (hk : k ≥ 6)
    (hu0 : u0 < 2 ^ (k - 3)) (hv0 : v0 < 2 ^ (k - 3)) :
    let m := k - 3
    P00_fn k u0 v0 = chi m 2 u0 * chi m 2 v0 * (Jmode k 0 0 1 0 0 0 u0 v0 / 2) ∧
    P01_fn k u0 v0 = chi m 3 u0 * chi m 2 v0 * (Jmode k 0 0 1 0 0 1 u0 v0 / 2) := by
  dsimp only
  have hm : k - 3 ≥ 2 := by omega
  have hJ0 := Jmode_00_10_eq k 0 0 u0 v0 (by omega) hu0 hv0 (by decide) (by decide)
  have hJ1 := Jmode_00_10_eq k 0 1 u0 v0 (by omega) hu0 hv0 (by decide) (by decide)
  rw [hJ0, hJ1]
  have hdiv2 : ∀ x : Int, 2 * x / 2 = x := fun x => by omega
  rw [hdiv2, hdiv2, chi_two_left (k - 3) u0 hm, chi_two_left (k - 3) v0 hm, chi_three_left (k - 3) u0 hm]
  unfold P00_fn P01_fn th00_bit th01_bit
  rw [← signBit_add, ← signBit_add, ← signBit_add, ← signBit_add]
  have hp : u0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hq : v0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hs0 : multBit (k - 2) u0 v0 < 2 := Nat.mod_lt _ (by decide)
  have hs1 : multBit (k - 1) u0 v0 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · apply signBit_eq_of_mod2
    rcases (by omega : u0 % 2 = 0 ∨ u0 % 2 = 1) with hp0 | hp0 <;>
    rcases (by omega : v0 % 2 = 0 ∨ v0 % 2 = 1) with hq0 | hq0 <;>
    rcases (by omega : multBit (k - 2) u0 v0 = 0 ∨ multBit (k - 2) u0 v0 = 1) with hs | hs <;>
    simp only [hp0, hq0, hs] <;> omega
  · apply signBit_eq_of_mod2
    rcases (by omega : u0 % 2 = 0 ∨ u0 % 2 = 1) with hp0 | hp0 <;>
    rcases (by omega : v0 % 2 = 0 ∨ v0 % 2 = 1) with hq0 | hq0 <;>
    rcases (by omega : multBit (k - 2) u0 v0 = 0 ∨ multBit (k - 2) u0 v0 = 1) with hs | hs <;>
    simp only [hp0, hq0, hs] <;> omega

/-- **EXACT `P00, P01` 4TH-MOMENT COLLAPSE TO `odd_sqdiff_00 k` (ALL `k ≥ 7`)**:
    `2 * (∑ (wht2D (k-3) P00 / 8)^4 + ∑ (wht2D (k-3) P01 / 8)^4 - 4*M^2 + 4*M) = odd_sqdiff_00 k`! -/
theorem P00_P01_collapse_eq_odd_sqdiff_00 (k : Nat) (hk : k ≥ 7) :
    let m := k - 3; let H := 2 ^ m; let M : Int := (2 : Int) ^ (2 * k - 9)
    2 * (sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P00_fn k) bu bv / 8) ^ 4)) +
         sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P01_fn k) bu bv / 8) ^ 4)) -
         4 * M * M + 4 * M) = odd_sqdiff_00 k := by
  dsimp only
  let m := k - 3; let r := k - 2; let H := 2 ^ m; let R := 2 ^ r
  let Q2 := 2 ^ (k - 4); let M : Int := (2 : Int) ^ (2 * k - 9)
  have hm3 : m ≥ 4 := by omega
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have h2lt : 2 < H := by have : 2 ^ 4 ≤ H := Nat.pow_le_pow_right (by decide : 0 < 2) hm3; omega
  have h3lt : 3 < H := by have : 2 ^ 4 ≤ H := Nat.pow_le_pow_right (by decide : 0 < 2) hm3; omega
  have hHsq : (H : Int) * (H : Int) = 8 * M := by
    dsimp only [H, M]; push_cast; rw [← Int.pow_add]
    have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h8, ← Int.pow_add]; congr 1; omega
  have hQ2sq : (Q2 : Int) * (Q2 : Int) = 2 * M := by
    dsimp only [Q2, M]; push_cast
    rw [← Int.pow_add, show (k - 4) + (k - 4) = (2 * k - 9) + 1 by omega, Int.pow_succ, Int.mul_comm]
  -- Helper: WHT of `chi m a u * chi m b v * f u v` is `wht2D m f (bu ^^^ a) (bv ^^^ b)`!
  have hwht_shift : ∀ (a b : Nat) (f : Nat → Nat → Int) (bu bv : Nat),
      wht2D m (fun u v => chi m a u * chi m b v * f u v) bu bv = wht2D m f (bu ^^^ a) (bv ^^^ b) := by
    intro a b f bu bv; unfold wht2D
    apply sumInt_congr; intro u _; apply sumInt_congr; intro v _
    dsimp only; rw [chi_xor_left, chi_xor_left]; ac_rfl
  -- Step 1: Identify `∑ (wht2D m P0_ay / 8)^4 = ∑ (Wmode k 0 0 1 0 bu (bv + H*ay) / 16)^4`!
  have hW_P00 : sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P00_fn k) bu bv / 8) ^ 4)) =
      sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 bu bv / 16) ^ 4)) := by
    have hpt : ∀ bu bv, bu < H → bv < H →
        wht2D m (P00_fn k) bu bv / 8 = Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ 2) / 16 := by
      intro bu bv hbu hbv
      have hc : wht2D m (P00_fn k) bu bv = wht2D m (fun u v => Jmode k 0 0 1 0 0 0 u v / 2) (bu ^^^ 2) (bv ^^^ 2) := by
        rw [← hwht_shift 2 2]; exact wht2D_congr (fun u v hu hv => (P00_P01_eq_chi_J00 k u v (by omega) hu hv).1) bu bv
      have htop := Wmode_topbit_split k 0 0 1 0 (bu ^^^ 2) (bv ^^^ 2) 0 0 (by omega)
        (xor_lt_two_pow hbu h2lt) (xor_lt_two_pow hbv h2lt)
      simp only [Nat.mul_zero, Nat.add_zero] at htop
      have hJ2 : wht2D m (Jmode k 0 0 1 0 0 0) (bu ^^^ 2) (bv ^^^ 2) =
          2 * wht2D m (fun u v => Jmode k 0 0 1 0 0 0 u v / 2) (bu ^^^ 2) (bv ^^^ 2) := by
        rw [← wht2D_mul_const]; apply wht2D_congr; intro u v hu hv
        rw [Jmode_00_10_eq k 0 0 u v (by omega) hu hv (by decide) (by decide)]; omega
      rw [hc, htop, hJ2]; omega
    rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => by rw [hpt bu bv hbu hbv]))]
    show sumInt (2 ^ m) (fun bu => sumInt (2 ^ m) (fun bv => (Wmode k 0 0 1 0 (bu ^^^ 2) (bv ^^^ 2) / 16) ^ 4)) = _
    rw [sumInt_xor_reindex m 2 h2lt (fun bu => sumInt (2 ^ m) (fun bv => (Wmode k 0 0 1 0 bu (bv ^^^ 2) / 16) ^ 4))]
    apply sumInt_congr; intro bu _; exact sumInt_xor_reindex m 2 h2lt (fun bv => (Wmode k 0 0 1 0 bu bv / 16) ^ 4)
  have hW_P01 : sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P01_fn k) bu bv / 8) ^ 4)) =
      sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 bu (bv + H) / 16) ^ 4)) := by
    have hpt : ∀ bu bv, bu < H → bv < H →
        wht2D m (P01_fn k) bu bv / 8 = Wmode k 0 0 1 0 (bu ^^^ 3) ((bv ^^^ 2) + H) / 16 := by
      intro bu bv hbu hbv
      have hc : wht2D m (P01_fn k) bu bv = wht2D m (fun u v => Jmode k 0 0 1 0 0 1 u v / 2) (bu ^^^ 3) (bv ^^^ 2) := by
        rw [← hwht_shift 3 2]; exact wht2D_congr (fun u v hu hv => (P00_P01_eq_chi_J00 k u v (by omega) hu hv).2) bu bv
      have htop := Wmode_topbit_split k 0 0 1 0 (bu ^^^ 3) (bv ^^^ 2) 0 1 (by omega)
        (xor_lt_two_pow hbu h3lt) (xor_lt_two_pow hbv h2lt)
      simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at htop
      have hJ2 : wht2D m (Jmode k 0 0 1 0 0 1) (bu ^^^ 3) (bv ^^^ 2) =
          2 * wht2D m (fun u v => Jmode k 0 0 1 0 0 1 u v / 2) (bu ^^^ 3) (bv ^^^ 2) := by
        rw [← wht2D_mul_const]; apply wht2D_congr; intro u v hu hv
        rw [Jmode_00_10_eq k 0 1 u v (by omega) hu hv (by decide) (by decide)]; omega
      rw [hc, htop, hJ2]; omega
    rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => by rw [hpt bu bv hbu hbv]))]
    show sumInt (2 ^ m) (fun bu => sumInt (2 ^ m) (fun bv => (Wmode k 0 0 1 0 (bu ^^^ 3) ((bv ^^^ 2) + H) / 16) ^ 4)) = _
    rw [sumInt_xor_reindex m 3 h3lt (fun bu => sumInt (2 ^ m) (fun bv => (Wmode k 0 0 1 0 bu ((bv ^^^ 2) + H) / 16) ^ 4))]
    apply sumInt_congr; intro bu _; exact sumInt_xor_reindex m 2 h2lt (fun bv => (Wmode k 0 0 1 0 bu (bv + H) / 16) ^ 4)
  -- Step 2: Expand `odd_sqdiff_00 k = 2 * (sqQ 0 0 + sqQ 0 1)` using `Wmode_00_structure`!
  have h00 := Wmode_00_structure k (by omega)
  dsimp only at h00
  have hdvd16 := (Wmode_00_moments k (by omega)).1
  -- Show for `ay ∈ {0, 1}`:
  --   `sum_{bu, bv < H} (if isSurvG8 then ((W/16)^2 - 1)^2 else 0) = sum (W/16)^4 - 2*M^2 + 2*M`!
  have hquad_exp : ∀ ax ay, ax < 2 → ay < 2 →
      sumInt H (fun bu => sumInt H (fun bv =>
        if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then
          ((Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2 - 1) ^ 2
        else 0)) =
      sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 4)) -
      2 * M * M + 2 * M := by
    intro ax ay hax hay
    -- On non-surviving freqs `W = 0` (`W/16 = 0`); on surviving freqs `((W/16)^2 - 1)^2 = (W/16)^4 - 2*(W/16)^2 + 1`!
    have hsplit : sumInt H (fun bu => sumInt H (fun bv =>
          if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then
            ((Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2 - 1) ^ 2
          else 0)) =
        sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 4)) -
        2 * sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2)) +
        sumInt H (fun bu => sumInt H (fun bv =>
          if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then (1 : Int) else 0)) := by
      rw [← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bu hbu
      rw [← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bv hbv
      have hbuR : bu + H * ax < R := by rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;> omega
      have hbvR : bv + H * ay < R := by rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
      have hs := h00.1 (bu + H * ax) (bv + H * ay) hbuR hbvR
      by_cases hS : isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay)
      · simp only [hS, ↓reduceIte]; exact ring_sq_sub1_sq _
      · simp only [hS, ↓reduceIte] at hs ⊢; rw [hs]; decide
    -- Parseval on `Jmode k 0 0 1 0 ax ay / 2` (pure ±1 on `[0, H)^2`):
    -- `sum (W / 16)^2 = (1/64) * sum (wht2D m (J/2))^2 = (1/64) * H^4 = M^2`!
    have hsq2 : sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2)) =
        M * M := by
      let fq : Nat → Nat → Int := fun u0 v0 => Jmode k 0 0 1 0 ax ay u0 v0 / 2
      have hfq_pm1 : ∀ u0 v0, u0 < H → v0 < H → fq u0 v0 * fq u0 v0 = 1 := by
        intro u0 v0 hu0 hv0; dsimp only [fq]
        rw [Jmode_00_10_eq k ax ay u0 v0 (by omega) hu0 hv0 hax hay]
        have hdiv : ∀ x : Int, 2 * x / 2 = x := fun x => by omega
        rw [hdiv]; exact signBit_sq _
      have hW_eq : ∀ bu bv, bu < H → bv < H →
          Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) = 2 * wht2D m fq bu bv := by
        intro bu bv hbu hbv
        rw [Wmode_topbit_split k 0 0 1 0 bu bv ax ay (by omega) hbu hbv, ← wht2D_mul_const]
        apply wht2D_congr; intro u0 v0 hu0 hv0; dsimp only [fq]
        rw [Jmode_00_10_eq k ax ay u0 v0 (by omega) hu0 hv0 hax hay]; omega
      have h64 : 64 * sumInt H (fun bu => sumInt H (fun bv => (Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2)) =
          sumInt H (fun bu => sumInt H (fun bv => wht2D m fq bu bv ^ 2)) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bu hbu
        rw [← sumInt_mul_left]; apply sumInt_congr; intro bv hbv
        have hbuR : bu + H * ax < R := by rcases (by omega : ax = 0 ∨ ax = 1) with rfl | rfl <;> omega
        have hbvR : bv + H * ay < R := by rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
        rcases hdvd16 1 0 (bu + H * ax) (bv + H * ay) (by decide) (by decide) hbuR hbvR with ⟨q, hq⟩
        have hW := hW_eq bu bv hbu hbv; rw [hq] at hW ⊢
        have hdiv : 16 * q / 16 = q := by omega
        have hwf : wht2D m fq bu bv = 8 * q := by omega
        rw [hdiv, hwf]; exact ring_64_sq q
      have hP := sum_wht2D_sq m fq
      have hfq_sum : sumInt (2 ^ m) (fun u0 => sumInt (2 ^ m) (fun v0 => fq u0 v0 * fq u0 v0)) = (H : Int) * (H : Int) := by
        rw [sumInt_congr (fun u0 hu0 => sumInt_congr (fun v0 hv0 => hfq_pm1 u0 v0 hu0 hv0)),
            sumInt_congr (fun _ _ => sumInt_const H 1), sumInt_const, Int.mul_one]
      have h2m : (2 : Int) ^ (2 * m) = (H : Int) * (H : Int) := by
        dsimp only [H]; push_cast; rw [Nat.two_mul, Int.pow_add]
      have hPsq : sumInt H (fun bu => sumInt H (fun bv => wht2D m fq bu bv ^ 2)) =
          ((H : Int) * (H : Int)) * ((H : Int) * (H : Int)) := by
        rw [sumInt_congr (fun bu _ => sumInt_congr (fun bv _ => int_pow2 _))]
        show sumInt (2 ^ m) (fun bu => sumInt (2 ^ m) (fun bv => wht2D m fq bu bv * wht2D m fq bu bv)) = _
        rw [hP, hfq_sum, h2m]
      have h64M : 64 * (M * M) = ((H : Int) * (H : Int)) * ((H : Int) * (H : Int)) := by
        rw [hHsq]; exact ring_64_Msq M
      omega
    -- Count surviving freqs in quadrant `(ax, ay)`: exactly `Q2 * Q2 = 2 * M`!
    have hcnt : sumInt H (fun bu => sumInt H (fun bv =>
          if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then (1 : Int) else 0)) = 2 * M := by
      have hiff : ∀ bu bv, bu < H → bv < H →
          (isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) ↔
           chi m bu (H - 1) = signBit ax ∧ chi m bv (H - 1) = signBit ay) := by
        intro bu bv hbu hbv
        have h' := isSurvG8_topbit_iff k 0 0 1 0 bu bv ax ay (by omega)
          (Nat.two_pow_pos _) (Nat.two_pow_pos _) hbu hbv hax hay
        simp only [Nat.zero_add, Nat.zero_mod, chi_zero_right,
          show signBit 0 = 1 from rfl, Int.mul_one, and_true] at h'
        exact h'
      have hpt : ∀ bu bv, bu < H → bv < H →
          (if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then (1 : Int) else 0) =
          (if chi m bu (H - 1) = signBit ax then (1 : Int) else 0) *
          (if chi m bv (H - 1) = signBit ay then (1 : Int) else 0) := by
        intro bu bv hbu hbv
        have hif := hiff bu bv hbu hbv
        by_cases h1 : chi m bu (H - 1) = signBit ax <;> by_cases h2 : chi m bv (H - 1) = signBit ay
        · have hs : isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) := hif.mpr ⟨h1, h2⟩
          simp [hs, h1, h2]
        · have hs : ¬ isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) := fun h => h2 (hif.mp h).2
          simp [hs, h1, h2]
        · have hs : ¬ isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) := fun h => h1 (hif.mp h).1
          simp [hs, h1, h2]
        · have hs : ¬ isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) := fun h => h1 (hif.mp h).1
          simp [hs, h1, h2]
      have h1d : ∀ e : Int, (e = 1 ∨ e = -1) →
          sumInt H (fun b => if chi m b (H - 1) = e then (1 : Int) else 0) = (Q2 : Int) := by
        intro e he
        have h1 : sumInt H (fun b => (if chi m b (H - 1) = e then (1 : Int) else 0) +
            (if chi m b (H - 1) = -e then (1 : Int) else 0)) = (H : Int) := by
          have hpt1 : ∀ b, b < H → ((if chi m b (H - 1) = e then (1 : Int) else 0) +
              (if chi m b (H - 1) = -e then (1 : Int) else 0)) = 1 := by
            intro b _; rcases chi_cases m b (H - 1) with hc | hc <;> rcases he with rfl | rfl <;> simp [hc]
          rw [sumInt_congr hpt1, sumInt_const]; omega
        have heq_flip : sumInt H (fun b => if chi m b (H - 1) = -e then (1 : Int) else 0) =
            sumInt H (fun b => if chi m b (H - 1) = e then (1 : Int) else 0) := by
          have h1lt : 1 < H := by omega
          show sumInt (2 ^ m) _ = sumInt (2 ^ m) _
          rw [← sumInt_xor_reindex m 1 h1lt (fun b => if chi m b (H - 1) = -e then (1 : Int) else 0)]
          apply sumInt_congr; intro b _
          have hc1 : chi m (b ^^^ 1) (H - 1) = -chi m b (H - 1) := by
            rw [chi_xor_left, chi_one_left m (H - 1) (by omega)]
            have hodd : (H - 1) % 2 = 1 := by
              have h2H : 2 ∣ H := ⟨Q2, hH2Q⟩; omega
            rw [hodd]; unfold signBit; simp
          rw [hc1]
          rcases chi_cases m b (H - 1) with hc | hc <;> rcases he with rfl | rfl <;> simp [hc]
        rw [sumInt_add, heq_flip] at h1; omega
      rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
      rw [sumInt_congr (fun bu _ => sumInt_mul_left H _ _),
          sumInt_mul_right, h1d _ (signBit_cases ax), h1d _ (signBit_cases ay), hQ2sq]
    rw [hsplit, hsq2, hcnt, Int.mul_assoc]
  -- Step 3: Quadrant symmetry `sqQ 1 1 = sqQ 0 0` and `sqQ 1 0 = sqQ 0 1`!
  let Q00 (ax ay : Nat) : Int :=
    sumInt H (fun bu => sumInt H (fun bv =>
      if isSurvG8 k 0 0 1 0 (bu + H * ax) (bv + H * ay) then
        ((Wmode k 0 0 1 0 (bu + H * ax) (bv + H * ay) / 16) ^ 2 - 1) ^ 2
      else 0))
  have hodd_4 : odd_sqdiff_00 k = Q00 0 0 + Q00 1 0 + Q00 0 1 + Q00 1 1 := by
    unfold odd_sqdiff_00
    change sumInt R (fun bu => sumInt R (fun bv =>
      if isSurvG8 k 0 0 1 0 bu bv then ((Wmode k 0 0 1 0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = _
    rw [hR2H, sumInt2D_topbit H]
    dsimp only [Q00]; simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, sumInt_add]
  have hQ10 : Q00 1 0 = Q00 0 1 := by
    dsimp only [Q00]; rw [sumInt_swap]
    apply sumInt_congr; intro bv hbv; apply sumInt_congr; intro bu hbu
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Wmode_swap, isSurvG8_swap]
  have hQ11 : Q00 1 1 = Q00 0 0 := by
    dsimp only [Q00]
    have h1lt : 1 < H := by omega
    show sumInt (2 ^ m) _ = sumInt (2 ^ m) _
    rw [← sumInt_xor_reindex m 1 h1lt (fun bu => sumInt H (fun bv =>
      if isSurvG8 k 0 0 1 0 (bu + H * 0) (bv + H * 0) then
        ((Wmode k 0 0 1 0 (bu + H * 0) (bv + H * 0) / 16) ^ 2 - 1) ^ 2 else 0))]
    apply sumInt_congr; intro bu hbu
    show sumInt (2 ^ m) _ = sumInt (2 ^ m) _
    rw [← sumInt_xor_reindex m 1 h1lt (fun bv =>
      if isSurvG8 k 0 0 1 0 ((bu ^^^ 1) + H * 0) (bv + H * 0) then
        ((Wmode k 0 0 1 0 ((bu ^^^ 1) + H * 0) (bv + H * 0) / 16) ^ 2 - 1) ^ 2 else 0)]
    apply sumInt_congr; intro bv hbv
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    have hW11 : Wmode k 0 0 1 0 (bu + H) (bv + H) = -Wmode k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1) := by
      have htop1 := Wmode_topbit_split k 0 0 1 0 bu bv 1 1 (by omega) hbu hbv
      have htop0 := Wmode_topbit_split k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1) 0 0 (by omega)
        (xor_lt_two_pow hbu h1lt) (xor_lt_two_pow hbv h1lt)
      simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at htop1 htop0
      rw [htop1, htop0, ← hwht_shift 1 1]
      have hneg : -wht2D m (fun u v => chi m 1 u * chi m 1 v * Jmode k 0 0 1 0 0 0 u v) bu bv =
          wht2D m (fun u v => -(chi m 1 u * chi m 1 v * Jmode k 0 0 1 0 0 0 u v)) bu bv := by
        unfold wht2D; rw [← sumInt_neg_dsq]; apply sumInt_congr; intro u _
        rw [← sumInt_neg_dsq]; apply sumInt_congr; intro v _
        dsimp only; exact ring_neg_mul3 _ _ _
      rw [hneg]; apply wht2D_congr; intro u v hu hv
      rw [Jmode_00_10_mod_11 k u v (by omega) hu hv]
      exact (ring_neg_sign_mul _ _ _).symm
    have hbu1 := xor_lt_two_pow hbu h1lt; have hbv1 := xor_lt_two_pow hbv h1lt
    have hs1 := h00.1 (bu + H) (bv + H) (by show _ < R; omega) (by show _ < R; omega)
    have hs0 := h00.1 (bu ^^^ 1) (bv ^^^ 1) (by show _ < R; omega) (by show _ < R; omega)
    rcases hdvd16 1 0 (bu ^^^ 1) (bv ^^^ 1) (by decide) (by decide) (by show _ < R; omega) (by show _ < R; omega) with ⟨q, hq⟩
    have hdiv1 : Wmode k 0 0 1 0 (bu + H) (bv + H) / 16 = -q := by rw [hW11, hq]; omega
    have hdiv0 : Wmode k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1) / 16 = q := by rw [hq]; omega
    by_cases hS1 : isSurvG8 k 0 0 1 0 (bu + H) (bv + H)
    · by_cases hS0 : isSurvG8 k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1)
      · simp only [hS1, hS0, ↓reduceIte, hdiv1, hdiv0]; exact ring_neg_sq_sub1_sq q
      · simp only [hS1, hS0, ↓reduceIte] at hs1 hs0; rw [hs0] at hW11; rw [hW11] at hs1; simp at hs1
    · by_cases hS0 : isSurvG8 k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1)
      · simp only [hS1, hS0, ↓reduceIte] at hs1 hs0; rw [hs1] at hW11
        have h0' : Wmode k 0 0 1 0 (bu ^^^ 1) (bv ^^^ 1) = 0 := by omega
        rw [h0'] at hs0; simp at hs0
      · simp [hS1, hS0]
  have he0 := hquad_exp 0 0 (by decide) (by decide)
  have he1 := hquad_exp 0 1 (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at he0 he1
  rw [hodd_4, hQ10, hQ11]
  dsimp only [Q00] at he0 he1 ⊢
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
  rw [hW_P00, hW_P01, he0, he1]; exact ring_2_quad _ _ M

-- ----------------------------------------------------------------------------
-- 2.4: `pair_sq4_eq_uns2` (ALL `k ≥ 7`, ALL `1 ≤ d ≤ H - 2`)
-- ----------------------------------------------------------------------------

/-- Exact `sqQ d ay` representation of `odd_sqdiff_sub k d d` in terms of `Jmode / 2`! -/
private theorem odd_sqdiff_diag_eq_2_Jsum (k d : Nat) (hk : k ≥ 7)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) :
    let m := k - 3; let H := 2 ^ m; let d0 := d % 2
    let fA := fun ay u0 v0 => Jmode k d d 0 (1 - d0) 0 ay u0 v0 / 2
    let fB := fun ay u0 v0 => Jmode k d d 1 d0       0 ay u0 v0 / 2
    let M : Int := (2 : Int) ^ (2 * k - 9)
    odd_sqdiff_sub k d d =
      2 * (sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fA 0) bu bv / 8) ^ 4 + (wht2D m (fB 0) bu bv / 8) ^ 4)) +
           sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fA 1) bu bv / 8) ^ 4 + (wht2D m (fB 1) bu bv / 8) ^ 4)) -
           4 * M * M + 4 * M) := by
  dsimp only
  let m := k - 3; let r := k - 2; let H := 2 ^ m; let R := 2 ^ r
  let d0 := d % 2; let d1 := d / 2 % 2; let M : Int := (2 : Int) ^ (2 * k - 9)
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hH16 : H ≥ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m)
  have hd2' : d ≤ H - 2 := hd2
  have hd : d < H := by omega
  have hR2H : R = 2 * H := by
    show 2 ^ (k - 2) = 2 * 2 ^ (k - 3); have h : k - 2 = (k - 3) + 1 := by omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hdR : d < R := by omega
  have hHsq : (H : Int) * (H : Int) = 8 * M := by
    dsimp only [H, M]; push_cast; rw [← Int.pow_add]
    have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h8, ← Int.pow_add]; congr 1; omega
  have hIH := indHyp_all k (by omega)
  have hdvd16 : ∀ sig t bu bv, sig < 2 → t < 2 → bu < R → bv < R → (16 : Int) ∣ Wmode k d d sig t bu bv :=
    fun sig t bu bv hs ht hbu hbv => hIH.1 d d sig t bu bv hdR hdR hs ht hbu hbv
  have hnc : ¬ ((d = 0 ∨ d = R - 1) ∧ (d = 0 ∨ d = R - 1)) := by omega
  have hHasDom : HasDom k d d (1 - d0) := by
    rcases hIH.2.1 d d hdR hdR hnc with ⟨dom, hdom_lt, hdom⟩
    have hcal := hIH.2.2.1 d hd1 hd2
    have hdom_eq : dom = 1 - d0 := by
      have h00 := hdom 0 d0 0 0 (by decide) (by omega) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hS00 : isSurvG8 k d d 0 d0 0 0 := by
        unfold isSurvG8
        have h1 : (d0 + d % 2) % 2 = 0 := by dsimp only [d0]; omega
        simp [chi_zero_left, signBit, h1]
      by_cases he : (0 + d0) % 2 = dom
      · simp only [he, hS00, and_self, ↓reduceIte] at h00
        rcases hcal with ⟨q, hq⟩; rw [hq] at h00; omega
      · omega
    subst hdom_eq; exact ⟨hdom_lt, hdom⟩
  have ⟨hL1a, hJval⟩ := family3_Jdom_props k d d (by omega) hd hd rfl
  dsimp only at hL1a hJval
  let fA : Nat → Nat → Nat → Int := fun ay u0 v0 => Jmode k d d 0 (1 - d0) 0 ay u0 v0 / 2
  let fB : Nat → Nat → Nat → Int := fun ay u0 v0 => Jmode k d d 1 d0 0 ay u0 v0 / 2
  let sqQ : Nat → Nat → Int := fun ax ay =>
    sumInt H (fun bu0 => sumInt H (fun bv0 =>
      (if (Wmode k d d 0 (1 - d0) (bu0 + H * ax) (bv0 + H * ay) / 16) % 2 ≠ 0 then
        ((Wmode k d d 0 (1 - d0) (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) +
      (if (Wmode k d d 1 d0 (bu0 + H * ax) (bv0 + H * ay) / 16) % 2 ≠ 0 then
        ((Wmode k d d 1 d0 (bu0 + H * ax) (bv0 + H * ay) / 16) ^ 2 - 1) ^ 2 else 0)))
  -- Reuse exact quadrant doubling `odd_sqdiff_sub = 2 * (sqQ 0 0 + sqQ 0 1)`!
  have h1lt : 1 < H := by omega
  have hsq11 : sqQ 1 1 = sqQ 0 0 := by
    have hWrel : ∀ sig, sig < 2 →
        let t := if sig = 0 then 1 - d0 else d0
        ∀ bu0 bv0, bu0 < H → bv0 < H →
          Wmode k d d sig t (bu0 + H) (bv0 + H) = -Wmode k d d sig t (bu0 ^^^ 1) (bv0 ^^^ 1) := by
      intro sig hsig t bu0 bv0 hbu0 hbv0
      have htop1 := Wmode_topbit_split k d d sig t bu0 bv0 1 1 (by omega) hbu0 hbv0
      have htop0 := Wmode_topbit_split k d d sig t (bu0 ^^^ 1) (bv0 ^^^ 1) 0 0 (by omega)
        (xor_lt_two_pow hbu0 h1lt) (xor_lt_two_pow hbv0 h1lt)
      simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at htop1 htop0
      rw [htop1, htop0]; unfold wht2D; rw [← sumInt_neg_dsq]
      apply sumInt_congr; intro u0 hu0; rw [← sumInt_neg_dsq]; apply sumInt_congr; intro v0 hv0
      have hL := hL1a u0 v0 hu0 hv0
      have hchi1 : chi m (bu0 ^^^ 1) u0 = signBit (u0 % 2) * chi m bu0 u0 := by
        rw [chi_xor_left, chi_one_left m u0 (by omega), Int.mul_comm]
      have hchi2 : chi m (bv0 ^^^ 1) v0 = signBit (v0 % 2) * chi m bv0 v0 := by
        rw [chi_xor_left, chi_one_left m v0 (by omega), Int.mul_comm]
      have hs_eq : signBit (d1 + d1 + u0 % 2 + v0 % 2) = signBit (u0 % 2) * signBit (v0 % 2) := by
        rw [← signBit_add]; apply signBit_eq_of_mod2; omega
      rcases (by omega : sig = 0 ∨ sig = 1) with rfl | rfl
      · dsimp only [t]; simp only [↓reduceIte]; rw [hL.1, hchi1, hchi2, hs_eq]; exact ring_j_flip _ _ _ _ _
      · dsimp only [t]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hL.2.1, hchi1, hchi2, hs_eq]; exact ring_j_flip _ _ _ _ _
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
    rcases hdvd16 0 (1 - d0) (bu0 ^^^ 1) (bv0 ^^^ 1) (by decide) (by omega) (by omega) (by omega) with ⟨qA, hqA⟩
    rcases hdvd16 1 d0 (bu0 ^^^ 1) (bv0 ^^^ 1) (by decide) (by omega) (by omega) (by omega) with ⟨qB, hqB⟩
    rw [hA, hB, hqA, hqB]
    have h1 : (-(16 * qA)) / 16 = -qA := by omega
    have h2 : (-(16 * qB)) / 16 = -qB := by omega
    have h3 : (16 * qA) / 16 = qA := by omega
    have h4 : (16 * qB) / 16 = qB := by omega
    rw [h1, h2, h3, h4]
    have hpA : ((-qA) % 2 ≠ 0) ↔ (qA % 2 ≠ 0) := by omega
    have hpB : ((-qB) % 2 ≠ 0) ↔ (qB % 2 ≠ 0) := by omega
    have hsqA : (-qA) ^ 2 = qA ^ 2 := ring_neg_sq qA
    have hsqB : (-qB) ^ 2 = qB ^ 2 := ring_neg_sq qB
    simp only [hpA, hpB, hsqA, hsqB]
  have hsq10 : sqQ 1 0 = sqQ 0 1 := by
    dsimp only [sqQ]; rw [sumInt_swap]
    apply sumInt_congr; intro bv0 _; apply sumInt_congr; intro bu0 _
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Wmode_swap]
  have hodd_split : odd_sqdiff_sub k d d = 2 * (sqQ 0 0 + sqQ 0 1) := by
    have hzero_sec : ∀ bu bv, bu < R → bv < R →
        (if (Wmode k d d 0 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 0 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0) = 0 ∧
        (if (Wmode k d d 1 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 1 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0) = 0 := by
      intro bu bv hbu hbv
      have h0A := hHasDom.2 0 d0 bu bv (by decide) (by omega) hbu hbv
      have h0B := hHasDom.2 1 (1 - d0) bu bv (by decide) (by omega) hbu hbv
      have hneA : ¬ ((0 + d0) % 2 = 1 - d0) := by dsimp only [d0]; omega
      have hneB : ¬ ((1 + (1 - d0)) % 2 = 1 - d0) := by dsimp only [d0]; omega
      constructor
      · by_cases hS : isSurvG8 k d d 0 d0 bu bv
        · simp only [hneA, hS, false_and, ↓reduceIte] at h0A; rcases h0A with ⟨q, hq⟩; rw [hq]
          simp [show (32 * q / 16) % 2 = 0 by omega]
        · simp only [hS, and_false, ↓reduceIte] at h0A; rw [h0A]; decide
      · by_cases hS : isSurvG8 k d d 1 (1 - d0) bu bv
        · simp only [hneB, hS, false_and, ↓reduceIte] at h0B; rcases h0B with ⟨q, hq⟩; rw [hq]
          simp [show (32 * q / 16) % 2 = 0 by omega]
        · simp only [hS, and_false, ↓reduceIte] at h0B; rw [h0B]; decide
    have hdom_sum : odd_sqdiff_sub k d d =
        sumInt R (fun bu => sumInt R (fun bv =>
          (if (Wmode k d d 0 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 0 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0) +
          (if (Wmode k d d 1 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 1 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0))) := by
      unfold odd_sqdiff_sub; simp only [sumInt, Int.zero_add]
      have hzA : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k d d 0 d0 bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 0 d0 bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = 0 := by
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => (hzero_sec bu bv hbu hbv).1)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      have hzB : sumInt R (fun bu => sumInt R (fun bv =>
          if (Wmode k d d 1 (1 - d0) bu bv / 16) % 2 ≠ 0 then ((Wmode k d d 1 (1 - d0) bu bv / 16) ^ 2 - 1) ^ 2 else 0)) = 0 := by
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => (hzero_sec bu bv hbu hbv).2)),
            sumInt_congr (fun _ _ => by simpa using sumInt_const R 0)]; simpa using sumInt_const R 0
      rcases (by omega : d0 = 0 ∨ d0 = 1) with hd0' | hd0'
      · simp only [hd0', show 1 - 0 = 1 by rfl] at hzA hzB ⊢
        rw [hzA, hzB, Int.zero_add, Int.add_zero, ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
      · simp only [hd0', show 1 - 1 = 0 by rfl] at hzA hzB ⊢
        rw [hzA, hzB, Int.zero_add, Int.add_zero, ← sumInt_add, sumInt_congr (fun bu _ => (sumInt_add R _ _).symm)]
    rw [hdom_sum, hR2H, sumInt2D_topbit H]
    have h4split : sumInt H (fun bu0 => sumInt H (fun bv0 =>
        ((if (Wmode k d d 0 (1 - d0) bu0 bv0 / 16) % 2 ≠ 0 then ((Wmode k d d 0 (1 - d0) bu0 bv0 / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k d d 1 d0 bu0 bv0 / 16) % 2 ≠ 0 then ((Wmode k d d 1 d0 bu0 bv0 / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k d d 0 (1 - d0) (bu0 + H) bv0 / 16) % 2 ≠ 0 then ((Wmode k d d 0 (1 - d0) (bu0 + H) bv0 / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k d d 1 d0 (bu0 + H) bv0 / 16) % 2 ≠ 0 then ((Wmode k d d 1 d0 (bu0 + H) bv0 / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k d d 0 (1 - d0) bu0 (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k d d 0 (1 - d0) bu0 (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k d d 1 d0 bu0 (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k d d 1 d0 bu0 (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0)) +
        ((if (Wmode k d d 0 (1 - d0) (bu0 + H) (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k d d 0 (1 - d0) (bu0 + H) (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0) +
         (if (Wmode k d d 1 d0 (bu0 + H) (bv0 + H) / 16) % 2 ≠ 0 then ((Wmode k d d 1 d0 (bu0 + H) (bv0 + H) / 16) ^ 2 - 1) ^ 2 else 0)))) =
        sqQ 0 0 + sqQ 1 0 + sqQ 0 1 + sqQ 1 1 := by
      dsimp only [sqQ]; simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, sumInt_add]
    rw [h4split, hsq11, hsq10]; omega
  -- Evaluate `sqQ 0 ay` for `ay ∈ {0, 1}`!
  have hsqQ_eval : ∀ ay, ay < 2 →
      sqQ 0 ay = sumInt H (fun bu => sumInt H (fun bv =>
        (wht2D m (fA ay) bu bv / 8) ^ 4 + (wht2D m (fB ay) bu bv / 8) ^ 4)) - 2 * M * M + 2 * M := by
    intro ay hay
    have hW1 : ∀ bu bv, bu < H → bv < H → Wmode k d d 0 (1 - d0) bu (bv + H * ay) = 2 * wht2D m (fA ay) bu bv := by
      intro bu bv hbu hbv
      have htop := Wmode_topbit_split k d d 0 (1 - d0) bu bv 0 ay (by omega) hbu hbv
      simp only [Nat.mul_zero, Nat.add_zero] at htop; rw [htop, ← wht2D_mul_const]
      apply wht2D_congr; intro u0 v0 hu0 hv0; dsimp only [fA]
      have hv := hJval 0 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      simp only [↓reduceIte] at hv; rcases hv with h | h | h <;> rw [h] <;> decide
    have hW2 : ∀ bu bv, bu < H → bv < H → Wmode k d d 1 d0 bu (bv + H * ay) = 2 * wht2D m (fB ay) bu bv := by
      intro bu bv hbu hbv
      have htop := Wmode_topbit_split k d d 1 d0 bu bv 0 ay (by omega) hbu hbv
      simp only [Nat.mul_zero, Nat.add_zero] at htop; rw [htop, ← wht2D_mul_const]
      apply wht2D_congr; intro u0 v0 hu0 hv0; dsimp only [fB]
      have hv := hJval 1 0 ay (by decide) (by decide) hay u0 v0 hu0 hv0
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hv; rcases hv with h | h | h <;> rw [h] <;> decide
    -- On EVERY `(bu, bv) < H`: `W_A/16` is odd ↔ `isSurvG8(0, 1-d0)`, `0` otherwise; same for `W_B/16`!
    -- Expand `((w)^2 - 1)^2 = w^4 - 2*w^2 + 1` on surviving freqs!
    have hsplit : sqQ 0 ay =
        sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fA ay) bu bv / 8) ^ 4 + (wht2D m (fB ay) bu bv / 8) ^ 4)) -
        2 * sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fA ay) bu bv / 8) ^ 2 + (wht2D m (fB ay) bu bv / 8) ^ 2)) +
        sumInt H (fun bu => sumInt H (fun bv =>
          (if isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay) then (1 : Int) else 0) +
          (if isSurvG8 k d d 1 d0 bu (bv + H * ay) then (1 : Int) else 0))) := by
      dsimp only [sqQ]; simp only [Nat.mul_zero, Nat.add_zero]
      rw [← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bu hbu
      rw [← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro bv hbv
      have hbvR : bv + H * ay < R := by rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
      have hbuR : bu < R := by omega
      have hA_d := hHasDom.2 0 (1 - d0) bu (bv + H * ay) (by decide) (by omega) hbuR hbvR
      have hB_d := hHasDom.2 1 d0 bu (bv + H * ay) (by decide) (by omega) hbuR hbvR
      have hparA : (0 + (1 - d0)) % 2 = 1 - d0 := by dsimp only [d0]; omega
      have hparB : (1 + d0) % 2 = 1 - d0 := by dsimp only [d0]; omega
      have hdivA : Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16 = wht2D m (fA ay) bu bv / 8 := by
        rw [hW1 bu bv hbu hbv]; omega
      have hdivB : Wmode k d d 1 d0 bu (bv + H * ay) / 16 = wht2D m (fB ay) bu bv / 8 := by
        rw [hW2 bu bv hbu hbv]; omega
      have h1 : (if (Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16) % 2 ≠ 0 then
          ((Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) =
          (wht2D m (fA ay) bu bv / 8) ^ 4 - 2 * (wht2D m (fA ay) bu bv / 8) ^ 2 +
          (if isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay) then 1 else 0) := by
        by_cases hS : isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay)
        · simp only [hparA, hS, and_self, ↓reduceIte] at hA_d ⊢
          have hite : (if (Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16) % 2 ≠ 0 then
              ((Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) =
              ((Wmode k d d 0 (1 - d0) bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 := by split; rfl; contradiction
          rw [hite, hdivA]; exact ring_sq_sub1_sq _
        · simp only [hS, and_false, ↓reduceIte] at hA_d ⊢
          rw [hA_d] at hdivA ⊢; have hz : wht2D m (fA ay) bu bv / 8 = 0 := by omega
          rw [hz]; decide
      have h2 : (if (Wmode k d d 1 d0 bu (bv + H * ay) / 16) % 2 ≠ 0 then
          ((Wmode k d d 1 d0 bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) =
          (wht2D m (fB ay) bu bv / 8) ^ 4 - 2 * (wht2D m (fB ay) bu bv / 8) ^ 2 +
          (if isSurvG8 k d d 1 d0 bu (bv + H * ay) then 1 else 0) := by
        by_cases hS : isSurvG8 k d d 1 d0 bu (bv + H * ay)
        · simp only [hparB, hS, and_self, ↓reduceIte] at hB_d ⊢
          have hite : (if (Wmode k d d 1 d0 bu (bv + H * ay) / 16) % 2 ≠ 0 then
              ((Wmode k d d 1 d0 bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 else 0) =
              ((Wmode k d d 1 d0 bu (bv + H * ay) / 16) ^ 2 - 1) ^ 2 := by split; rfl; contradiction
          rw [hite, hdivB]; exact ring_sq_sub1_sq _
        · simp only [hS, and_false, ↓reduceIte] at hB_d ⊢
          rw [hB_d] at hdivB ⊢; have hz : wht2D m (fB ay) bu bv / 8 = 0 := by omega
          rw [hz]; decide
      rw [h1, h2]; omega
    -- Parseval on `fA ay` and `fB ay`: `fA^2 + fB^2 = 1` → `sum (wht2D(fA)/8)^2 + (wht2D(fB)/8)^2 = M^2`!
    have hsq2 : sumInt H (fun bu => sumInt H (fun bv =>
        (wht2D m (fA ay) bu bv / 8) ^ 2 + (wht2D m (fB ay) bu bv / 8) ^ 2)) = M * M := by
      have h64 : 64 * sumInt H (fun bu => sumInt H (fun bv =>
            (wht2D m (fA ay) bu bv / 8) ^ 2 + (wht2D m (fB ay) bu bv / 8) ^ 2)) =
          sumInt H (fun bu => sumInt H (fun bv => wht2D m (fA ay) bu bv ^ 2)) +
          sumInt H (fun bu => sumInt H (fun bv => wht2D m (fB ay) bu bv ^ 2)) := by
        rw [← sumInt_mul_left, ← sumInt_add]; apply sumInt_congr; intro bu hbu
        rw [← sumInt_mul_left, ← sumInt_add]; apply sumInt_congr; intro bv hbv
        have hbvR : bv + H * ay < R := by rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl <;> omega
        have hbuR : bu < R := by omega
        rcases hdvd16 0 (1 - d0) bu (bv + H * ay) (by decide) (by omega) hbuR hbvR with ⟨qA, hqA⟩
        rcases hdvd16 1 d0 bu (bv + H * ay) (by decide) (by omega) hbuR hbvR with ⟨qB, hqB⟩
        have hwA : wht2D m (fA ay) bu bv = 8 * qA := by have := hW1 bu bv hbu hbv; omega
        have hwB : wht2D m (fB ay) bu bv = 8 * qB := by have := hW2 bu bv hbu hbv; omega
        rw [hwA, hwB]
        have h1 : 8 * qA / 8 = qA := by omega
        have h2 : 8 * qB / 8 = qB := by omega
        rw [h1, h2]; exact ring_64_sq_add qA qB
      have hPA := sum_wht2D_sq m (fA ay)
      have hPB := sum_wht2D_sq m (fB ay)
      have hsum1 : sumInt (2 ^ m) (fun u0 => sumInt (2 ^ m) (fun v0 => fA ay u0 v0 * fA ay u0 v0)) +
          sumInt (2 ^ m) (fun u0 => sumInt (2 ^ m) (fun v0 => fB ay u0 v0 * fB ay u0 v0)) = (H : Int) * (H : Int) := by
        rw [← sumInt_add]
        have hpt : ∀ u0 v0, u0 < H → v0 < H → fA ay u0 v0 * fA ay u0 v0 + fB ay u0 v0 * fB ay u0 v0 = 1 := by
          intro u0 v0 hu0 hv0
          have hind := Jmode_diag_sq_eq_ind k d u0 v0 (by omega) hd hu0 hv0
          rcases (by omega : ay = 0 ∨ ay = 1) with rfl | rfl
          · have h1 := hind.1.1; have h2 := hind.1.2.1; dsimp only [fA, fB, d0]; omega
          · have h1 := hind.2.1; have h2 := hind.2.2.1; dsimp only [fA, fB, d0]; omega
        have hrow : ∀ u0, u0 < 2 ^ m →
            sumInt (2 ^ m) (fun v0 => fA ay u0 v0 * fA ay u0 v0) +
            sumInt (2 ^ m) (fun v0 => fB ay u0 v0 * fB ay u0 v0) = (H : Int) := fun u0 hu0 => by
          rw [← sumInt_add, sumInt_congr (fun v0 hv0 => hpt u0 v0 hu0 hv0), sumInt_const, Int.mul_one]
        rw [sumInt_congr hrow, sumInt_const]
      have h2m : (2 : Int) ^ (2 * m) = (H : Int) * (H : Int) := by
        dsimp only [H]; push_cast; rw [Nat.two_mul, Int.pow_add]
      have hPsq : sumInt H (fun bu => sumInt H (fun bv => wht2D m (fA ay) bu bv ^ 2)) +
          sumInt H (fun bu => sumInt H (fun bv => wht2D m (fB ay) bu bv ^ 2)) =
          ((H : Int) * (H : Int)) * ((H : Int) * (H : Int)) := by
        rw [sumInt_congr (fun bu _ => sumInt_congr (fun bv _ => int_pow2 _)),
            sumInt_congr (fun bu _ => sumInt_congr (fun bv _ => int_pow2 _))]
        show sumInt (2 ^ m) (fun bu => sumInt (2 ^ m) (fun bv => wht2D m (fA ay) bu bv * wht2D m (fA ay) bu bv)) +
             sumInt (2 ^ m) (fun bu => sumInt (2 ^ m) (fun bv => wht2D m (fB ay) bu bv * wht2D m (fB ay) bu bv)) = _
        rw [hPA, hPB, ← Int.mul_add, hsum1, h2m]
      have h64M : 64 * (M * M) = ((H : Int) * (H : Int)) * ((H : Int) * (H : Int)) := by rw [hHsq]; exact ring_64_Msq M
      omega
    -- Count surviving freqs: `M` for `fA` + `M` for `fB` = `2 * M`!
    -- Use `wht_three_symm_transversal` on `G_8 = <(H-1,0), (0,H-1), (d,d)>` to count directly!
    have hcnt : sumInt H (fun bu => sumInt H (fun bv =>
          (if isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay) then (1 : Int) else 0) +
          (if isSurvG8 k d d 1 d0 bu (bv + H * ay) then (1 : Int) else 0))) = 2 * M := by
      let s1 : Nat := H - 1
      let s2 : Nat := H * (H - 1)
      let s3 : Nat := d + H * d
      have hG8p := G8_shifts_props m d (by omega) hd1 hd2
      dsimp only at hG8p
      have hs_lt : s1 < 2 ^ (2 * m) ∧ s2 < 2 ^ (2 * m) ∧ s3 < 2 ^ (2 * m) := ⟨hG8p.1, hG8p.2.1, hG8p.2.2.1⟩
      have hcnt_G8 : ∀ e1 e2 e3 : Int, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
          sumInt H (fun bu => sumInt H (fun bv =>
            if chi m bu (H - 1) = e1 ∧ chi m bv (H - 1) = e2 ∧ chi m bu d * chi m bv d = e3
            then (1 : Int) else 0)) = M := by
        intro e1 e2 e3 he1 he2 he3
        -- Pack into `2 * m` bits and evaluate via `sumInt_chi_orthog` on `(1 + e1*chi s1)*(1 + e2*chi s2)*(1 + e3*chi s3)`!
        have h8 : 8 * sumInt H (fun bu => sumInt H (fun bv =>
              if chi m bu (H - 1) = e1 ∧ chi m bv (H - 1) = e2 ∧ chi m bu d * chi m bv d = e3
              then (1 : Int) else 0)) =
            sumInt (2 ^ (2 * m)) (fun z =>
              (1 + e1 * chi (2 * m) z s1) * (1 + e2 * chi (2 * m) z s2) * (1 + e3 * chi (2 * m) z s3)) := by
          have hK : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
          conv => rhs; rw [hK, sumInt_mul_split H H, sumInt_swap]
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro bu hbu; rw [← sumInt_mul_left]; apply sumInt_congr; intro bv hbv
          have hchi_pack : ∀ a b, a < H → b < H →
              chi (2 * m) (bu + H * bv) (a + H * b) = chi m bu a * chi m bv b := by
            intro a b ha hb
            exact chi_pack2D m a b bu bv ha hbu
          have hc1 : chi (2 * m) (bu + H * bv) s1 = chi m bu (H - 1) := by
            have := hchi_pack (H - 1) 0 (by omega) hHpos
            simp only [Nat.mul_zero, Nat.add_zero, chi_zero_right, Int.mul_one] at this; exact this
          have hc2 : chi (2 * m) (bu + H * bv) s2 = chi m bv (H - 1) := by
            have := hchi_pack 0 (H - 1) hHpos (by omega)
            simp only [Nat.zero_add, chi_zero_right, Int.one_mul] at this; exact this
          have hc3 : chi (2 * m) (bu + H * bv) s3 = chi m bu d * chi m bv d := hchi_pack d d hd hd
          rw [hc1, hc2, hc3]
          exact ind3_eq_prod _ _ _ _ e1 e2 e3 (chi_cases m bu (H - 1)) (chi_cases m bv (H - 1))
            (chi_cases m bu d) (chi_cases m bv d) he1 he2 he3
        -- All 7 nontrivial products of `{s1, s2, s3}` are nonzero (< 2^(2m)), so by `sumInt_chi_orthog` only `1` survives!
        have hnz : s1 ≠ 0 ∧ s2 ≠ 0 ∧ s3 ≠ 0 ∧ s1 ^^^ s2 ≠ 0 ∧ s1 ^^^ s3 ≠ 0 ∧ s2 ^^^ s3 ≠ 0 ∧ (s1 ^^^ s2) ^^^ s3 ≠ 0 := by
          have h12 : s1 ^^^ s2 = (H - 1) + H * (H - 1) := by
            have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 0) (a2 := 0) (b2 := H - 1) (by omega) hHpos
            simpa [s1, s2, H] using this
          have h13 : s1 ^^^ s3 = (d ^^^ (H - 1)) + H * d := by
            have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := 0) (a2 := d) (b2 := d) (by omega) hd
            rw [Nat.xor_comm (H - 1) d] at this; simpa [s1, s3, H] using this
          have h23 : s2 ^^^ s3 = d + H * (d ^^^ (H - 1)) := by
            have := xor_add_mul_pow (r := m) (a1 := 0) (b1 := H - 1) (a2 := d) (b2 := d) hHpos hd
            rw [Nat.xor_comm (H - 1) d] at this; simpa [s2, s3, H] using this
          have h123 : (s1 ^^^ s2) ^^^ s3 = (d ^^^ (H - 1)) + H * (d ^^^ (H - 1)) := by
            rw [h12]
            have := xor_add_mul_pow (r := m) (a1 := H - 1) (b1 := H - 1) (a2 := d) (b2 := d) (by omega) hd
            rw [Nat.xor_comm (H - 1) d] at this; simpa [s3, H] using this
          have hd_ne : d ^^^ (H - 1) ≠ 0 := by
            intro h; have := (xor_eq_zero_iff d (H - 1)).mp h; omega
          refine ⟨hG8p.2.2.2.1, hG8p.2.2.2.2.1.1, hG8p.2.2.2.2.2.1,
            by rw [h12]; omega, by rw [h13]; omega, by rw [h23]; omega, by rw [h123]; omega⟩
        have hch0 : ∀ t, t < 2 ^ (2 * m) → t ≠ 0 → sumInt (2 ^ (2 * m)) (fun z => chi (2 * m) z t) = 0 := by
          intro t ht hne; rw [sumInt_chi_orthog (2 * m) t ht]; simp [hne]
        have hexp : sumInt (2 ^ (2 * m)) (fun z =>
              (1 + e1 * chi (2 * m) z s1) * (1 + e2 * chi (2 * m) z s2) * (1 + e3 * chi (2 * m) z s3)) =
            (2 : Int) ^ (2 * m) := by
          have hpt : ∀ z, z < 2 ^ (2 * m) →
              (1 + e1 * chi (2 * m) z s1) * (1 + e2 * chi (2 * m) z s2) * (1 + e3 * chi (2 * m) z s3) =
              1 + e1 * chi (2 * m) z s1 + e2 * chi (2 * m) z s2 + e3 * chi (2 * m) z s3 +
              (e1 * e2) * chi (2 * m) z (s1 ^^^ s2) + (e1 * e3) * chi (2 * m) z (s1 ^^^ s3) +
              (e2 * e3) * chi (2 * m) z (s2 ^^^ s3) + (e1 * e2 * e3) * chi (2 * m) z ((s1 ^^^ s2) ^^^ s3) := by
            intro z _; simp only [chi_xor_right]; exact ring_prod3 _ _ _ _ _ _
          rw [sumInt_congr hpt, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add,
              sumInt_const, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left,
              sumInt_mul_left, sumInt_mul_left, sumInt_mul_left,
              hch0 s1 hs_lt.1 hnz.1, hch0 s2 hs_lt.2.1 hnz.2.1, hch0 s3 hs_lt.2.2 hnz.2.2.1,
              hch0 _ (xor_lt_two_pow hs_lt.1 hs_lt.2.1) hnz.2.2.2.1,
              hch0 _ (xor_lt_two_pow hs_lt.1 hs_lt.2.2) hnz.2.2.2.2.1,
              hch0 _ (xor_lt_two_pow hs_lt.2.1 hs_lt.2.2) hnz.2.2.2.2.2.1,
              hch0 _ (xor_lt_two_pow (xor_lt_two_pow hs_lt.1 hs_lt.2.1) hs_lt.2.2) hnz.2.2.2.2.2.2]
          push_cast; omega
        rw [hexp] at h8
        have h2m : (2 : Int) ^ (2 * m) = 8 * M := by rw [← hHsq]; dsimp only [H]; push_cast; rw [Nat.two_mul, Int.pow_add]
        omega
      rw [sumInt_congr (fun bu _ => sumInt_add H _ _), sumInt_add]
      have h_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
          (if P then (1 : Int) else 0) = (if Q then (1 : Int) else 0) := fun P Q _ _ h => by
        by_cases hp : P
        · have hq := h.mp hp; simp only [hp, hq, ↓reduceIte]
        · have hq : ¬ Q := fun q => hp (h.mpr q); simp only [hp, hq, ↓reduceIte]
      have h1 : sumInt H (fun bu => sumInt H (fun bv => if isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay) then (1 : Int) else 0)) = M := by
        have hpt1 : ∀ bu bv, bu < H → bv < H →
            (if isSurvG8 k d d 0 (1 - d0) bu (bv + H * ay) then (1 : Int) else 0) =
            (if chi m bu (H - 1) = signBit (1 - d0 + d % 2) ∧
                chi m bv (H - 1) = signBit (1 - d0 + d % 2 + ay) ∧
                chi m bu d * chi m bv d = signBit 0 then (1 : Int) else 0) := fun bu bv hbu hbv => by
          have h := isSurvG8_topbit_iff k d d 0 (1 - d0) bu bv 0 ay (by omega) hd hd hbu hbv (by decide) hay
          simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h
          exact h_ite _ _ h
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt1 bu bv hbu hbv))]
        exact hcnt_G8 _ _ _ (signBit_cases _) (signBit_cases _) (signBit_cases _)
      have h2 : sumInt H (fun bu => sumInt H (fun bv => if isSurvG8 k d d 1 d0 bu (bv + H * ay) then (1 : Int) else 0)) = M := by
        have hpt2 : ∀ bu bv, bu < H → bv < H →
            (if isSurvG8 k d d 1 d0 bu (bv + H * ay) then (1 : Int) else 0) =
            (if chi m bu (H - 1) = signBit (d0 + d % 2) ∧
                chi m bv (H - 1) = signBit (d0 + d % 2 + ay) ∧
                chi m bu d * chi m bv d = signBit d0 then (1 : Int) else 0) := fun bu bv hbu hbv => by
          have h := isSurvG8_topbit_iff k d d 1 d0 bu bv 0 ay (by omega) hd hd hbu hbv (by decide) hay
          simp only [Nat.mul_zero, Nat.one_mul, Nat.add_zero] at h
          exact h_ite _ _ h
        rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt2 bu bv hbu hbv))]
        exact hcnt_G8 _ _ _ (signBit_cases _) (signBit_cases _) (signBit_cases _)
      rw [h1, h2]; omega
    rw [hsplit, hsq2, hcnt, Int.mul_assoc]
  rw [hodd_split, hsqQ_eval 0 (by decide), hsqQ_eval 1 (by decide)]; exact ring_2_sqQ _ _ M

/-- Helper: `(H - 1, 0)` and `(0, H - 1)` symmetries of `P00_fn` and `P01_fn` (`k ≥ 6`). -/
theorem P00_P01_sym_hbar (k u v : Nat) (hk : k ≥ 6)
    (hu : u < 2 ^ (k - 3)) (hv : v < 2 ^ (k - 3)) :
    let H := 2 ^ (k - 3)
    (P00_fn k (u ^^^ (H - 1)) v = -P00_fn k u v ∧ P00_fn k u (v ^^^ (H - 1)) = -P00_fn k u v) ∧
    (P01_fn k (u ^^^ (H - 1)) v = P01_fn k u v ∧ P01_fn k u (v ^^^ (H - 1)) = P01_fn k u v) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m
  have hm3 : m ≥ 3 := by omega
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hH8 : H ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hm3
  have hHm1_lt : H - 1 < H := by omega
  have h2H : 2 ∣ H := ⟨2 ^ (m - 1), by
    show 2 ^ m = 2 * 2 ^ (m - 1)
    have h : m = (m - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]⟩
  have h4H : 4 ∣ H := ⟨2 ^ (m - 2), by
    show 2 ^ m = 4 * 2 ^ (m - 2)
    have h : m = 2 + (m - 2) := by omega
    conv => lhs; rw [h, Nat.pow_add]; rfl⟩
  have h1' : (H - 1) % 2 = 1 := by rcases h2H with ⟨q2, hq2⟩; omega
  have h2' : (H - 1) / 2 % 2 = 1 := by rcases h4H with ⟨q4, hq4⟩; omega
  have h1 := P00_P01_eq_chi_J00 k u v (by omega) hu hv
  have h2 := P00_P01_eq_chi_J00 k (u ^^^ (H - 1)) v (by omega) (xor_lt_two_pow hu hHm1_lt) hv
  have h3 := P00_P01_eq_chi_J00 k u (v ^^^ (H - 1)) (by omega) hu (xor_lt_two_pow hv hHm1_lt)
  dsimp only at h1 h2 h3
  have hc2u : chi m 2 (u ^^^ (H - 1)) = -chi m 2 u := by
    rw [chi_xor_right, chi_two_left m (H - 1) (by omega), h2']; unfold signBit; simp
  have hc2v : chi m 2 (v ^^^ (H - 1)) = -chi m 2 v := by
    rw [chi_xor_right, chi_two_left m (H - 1) (by omega), h2']; unfold signBit; simp
  have hc3u : chi m 3 (u ^^^ (H - 1)) = chi m 3 u := by
    rw [chi_xor_right, chi_three_left m (H - 1) (by omega), h1', h2']; unfold signBit; simp
  constructor
  · have hJu := Jmode_symm_ubar k 0 0 1 0 0 0 u v (by omega) hHpos hu (by decide)
    have hJv := Jmode_symm_vbar k 0 0 1 0 0 0 u v (by omega) hHpos hv (by decide)
    simp only [Nat.zero_add, Nat.zero_mod, signBit, ↓reduceIte, Int.one_mul] at hJu hJv
    exact ⟨by rw [h2.1, h1.1, hc2u, hJu]; exact ring_mul_neg_mid _ _ _,
           by rw [h3.1, h1.1, hc2v, hJv]; exact ring_neg_eq_mul_neg _ _ _⟩
  · have hJu := Jmode_symm_ubar k 0 0 1 0 0 1 u v (by omega) hHpos hu (by decide)
    simp only [Nat.zero_add, Nat.zero_mod, signBit, ↓reduceIte, Int.one_mul] at hJu
    have hJv : Jmode k 0 0 1 0 0 1 u (v ^^^ (H - 1)) = -1 * Jmode k 0 0 1 0 0 1 u v := by
      have h := Jmode_symm_vbar k 0 0 1 0 0 1 u v (by omega) hHpos hv (by decide)
      simpa only [Nat.zero_add, Nat.zero_mod, signBit, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] using h
    have hJ1_ev : 2 * (Jmode k 0 0 1 0 0 1 u v / 2) = Jmode k 0 0 1 0 0 1 u v := by
      rw [Jmode_00_10_eq k 0 1 u v (by omega) hu hv (by decide) (by decide)]; omega
    have hJ1_ev' : 2 * (Jmode k 0 0 1 0 0 1 u (v ^^^ (H - 1)) / 2) = Jmode k 0 0 1 0 0 1 u (v ^^^ (H - 1)) := by
      rw [Jmode_00_10_eq k 0 1 u (v ^^^ (H - 1)) (by omega) hu (xor_lt_two_pow hv hHm1_lt) (by decide) (by decide)]; omega
    have hJv_div : Jmode k 0 0 1 0 0 1 u (v ^^^ (H - 1)) / 2 = -(Jmode k 0 0 1 0 0 1 u v / 2) := by
      have := div2_mul_sign (-1) _ _ (Or.inr rfl) hJ1_ev' hJ1_ev hJv; omega
    exact ⟨by rw [h2.2, h1.2, hc3u, hJu],
           by rw [h3.2, h1.2, hc2v, hJv_div]; exact ring_mul_neg_neg _ _ _⟩

/-- Helper: vanishing of `wht2D` when `(u ^^^ d, v ^^^ d)` sign disagrees with `chi(bu, d)*chi(bv, d)`. -/
private theorem wht2D_zero_of_diag_shift (m d bu bv : Nat) (hd : d < 2 ^ m)
    (F : Nat → Nat → Int) (e : Int) (he : e = 1 ∨ e = -1)
    (hFd : ∀ u v, u < 2 ^ m → v < 2 ^ m → F (u ^^^ d) (v ^^^ d) = e * F u v)
    (hne : chi m bu d * chi m bv d ≠ e) :
    wht2D m F bu bv = 0 := by
  have hre : wht2D m F bu bv = (e * (chi m bu d * chi m bv d)) * wht2D m F bu bv := by
    unfold wht2D
    conv => lhs; rw [← sumInt_xor_reindex m d hd]
    have h1 : sumInt (2 ^ m) (fun u => sumInt (2 ^ m) (fun v => F (u ^^^ d) v * chi m bu (u ^^^ d) * chi m bv v)) =
        sumInt (2 ^ m) (fun u => sumInt (2 ^ m) (fun v => F (u ^^^ d) (v ^^^ d) * chi m bu (u ^^^ d) * chi m bv (v ^^^ d))) :=
      sumInt_congr (fun u _ => (sumInt_xor_reindex m d hd (fun v => F (u ^^^ d) v * chi m bu (u ^^^ d) * chi m bv v)).symm)
    rw [h1, ← sumInt_mul_left]; apply sumInt_congr; intro u hu
    rw [← sumInt_mul_left]; apply sumInt_congr; intro v hv
    rw [hFd u v hu hv, chi_xor_right, chi_xor_right]; ac_rfl
  rcases chi_cases m bu d with c1 | c1 <;> rcases chi_cases m bv d with c2 | c2 <;>
    rcases he with rfl | rfl <;> simp [c1, c2] at hne hre ⊢ <;> omega

/-- **SECTION 2 MASTER THEOREM (`pair_sq4_eq_uns2`, ALL `k ≥ 7`, ALL `1 ≤ d ≤ H - 2`)**:
    Reduces `sq4(d) + sq4(d ^^^ (H - 1))` mod 2 to `((u00_val k d + u01_val k d + 2) / 8) % 2`! -/
theorem pair_sq4_eq_uns2 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 3) - 2) :
    let K : Int := (2 : Int) ^ (2 * k - 6)
    let M : Int := (2 : Int) ^ (2 * k - 9)
    let d' := d ^^^ (2 ^ (k - 3) - 1)
    M ∣ u00_sum k d ∧ M ∣ u01_sum k d ∧ (8 : Int) ∣ (u00_val k d + u01_val k d + 2) ∧
    ((odd_sqdiff_sub k d d / (4 * K)) + (odd_sqdiff_sub k d' d' / (4 * K))) % 2 =
      ((u00_val k d + u01_val k d + 2) / 8) % 2 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let K : Int := (2 : Int) ^ (2 * k - 6)
  let M : Int := (2 : Int) ^ (2 * k - 9); let d' := d ^^^ (H - 1); let d0 := d % 2
  have hm4 : m ≥ 4 := by omega
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hH16 : H ≥ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) hm4
  have hd2' : d ≤ H - 2 := hd2
  have hd : d < H := by omega
  have hd'1 : 1 ≤ d' := by
    have : d' = H - 1 - d := xor_pow_sub_one_eq_sub hd; omega
  have hd'2 : d' ≤ H - 2 := by
    have : d' = H - 1 - d := xor_pow_sub_one_eq_sub hd; omega
  have hd' : d' < H := by omega
  have hHm1_lt : H - 1 < H := by omega
  have h2H : 2 ∣ H := ⟨2 ^ (m - 1), by
    show 2 ^ m = 2 * 2 ^ (m - 1)
    have h : m = (m - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]⟩
  have hd'0 : d' % 2 = 1 - d0 := by
    have : d' = H - 1 - d := xor_pow_sub_one_eq_sub hd
    rcases h2H with ⟨qH, hqH⟩; dsimp only [d0]; omega
  have hd'10 : 1 - d' % 2 = d0 := by dsimp only [d0] at hd'0 ⊢; omega
  have hK8M : K = 8 * M := by
    dsimp only [K, M]; have h8 : (8 : Int) = 2 ^ 3 := rfl
    rw [h8, ← Int.pow_add]; congr 1; omega
  have hM_pow : (2 : Int) ^ (2 * m - 3) = M := by dsimp only [M, m]; congr 1; omega
  have hM32 : (32 : Int) ∣ M := by
    refine ⟨(2 : Int) ^ (2 * k - 14), ?_⟩
    dsimp only [M]; have h32 : (32 : Int) = 2 ^ 5 := rfl
    rw [h32, ← Int.pow_add]; congr 1; omega
  have hMpos : 0 < M := by dsimp only [M]; have := Nat.two_pow_pos (2 * k - 9); exact_mod_cast this
  -- Build ONE shared `G_8`-transversal `emb : [0, M) → [0, H)^2` for `s1 = (H-1,0), s2 = (0,H-1), s3 = (d,d)`!
  let s1 : Nat := H - 1; let s2 : Nat := H * (H - 1); let s3 : Nat := d + H * d
  have hG8p := G8_shifts_props m d (by omega) hd1 hd2
  dsimp only at hG8p
  rcases wht_three_symm_transversal (2 * m) s1 s2 s3 (by omega) hG8p.1 hG8p.2.1 hG8p.2.2.1 hG8p.2.2.2.1 hG8p.2.2.2.2.1 hG8p.2.2.2.2.2 with
    ⟨emb, hemb, hspec⟩
  -- Helper: given any 2D function `F : Nat → Nat → Int` with `G_8` symmetries `(e1, e2, e3)`,
  -- `∑ (wht2D m F / 8)^4 = M * A4 (2*m - 3) (fun y => pack2D m F (emb y))`!
  have hG8_A4 : ∀ (F : Nat → Nat → Int) (e1 e2 e3 : Int),
      (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
      (∀ u v, u < H → v < H → F (u ^^^ (H - 1)) v = e1 * F u v) →
      (∀ u v, u < H → v < H → F u (v ^^^ (H - 1)) = e2 * F u v) →
      (∀ u v, u < H → v < H → F (u ^^^ d) (v ^^^ d) = e3 * F u v) →
      sumInt H (fun bu => sumInt H (fun bv => (wht2D m F bu bv / 8) ^ 4)) =
      M * A4 (2 * m - 3) (fun y => pack2D m F (emb y)) := by
    intro F e1 e2 e3 he1 he2 he3 hF1 hF2 hF3
    have hK' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
    have hpack_lt : ∀ x, x < 2 ^ (2 * m) → x % H < H ∧ x / H < H := fun x hx => by
      refine ⟨Nat.mod_lt _ hHpos, ?_⟩; rw [hK'] at hx; exact Nat.div_lt_of_lt_mul hx
    have hf1 : ∀ x, x < 2 ^ (2 * m) → pack2D m F (x ^^^ s1) = e1 * pack2D m F x := by
      intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := H - 1) (b2 := 0) hu (by omega)
        simpa [s1, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu (by omega)),
          add_mul_pow_div (xor_lt_two_pow hu (by omega))]
      exact hF1 (x % H) (x / H) hu hv
    have hf2 : ∀ x, x < 2 ^ (2 * m) → pack2D m F (x ^^^ s2) = e2 * pack2D m F x := by
      intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s2 = x % H + H * (x / H ^^^ (H - 1)) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := 0) (b2 := H - 1) hu hHpos
        simpa [s2, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod hu, add_mul_pow_div hu]
      exact hF2 (x % H) (x / H) hu hv
    have hf3 : ∀ x, x < 2 ^ (2 * m) → pack2D m F (x ^^^ s3) = e3 * pack2D m F x := by
      intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s3 = (x % H ^^^ d) + H * (x / H ^^^ d) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := d) (b2 := d) hu hd
        simpa [s3, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hd),
          add_mul_pow_div (xor_lt_two_pow hu hd)]
      exact hF3 (x % H) (x / H) hu hv
    have hsp := hspec e1 e2 e3 he1 he2 he3 (pack2D m F) hf1 hf2 hf3
    have hG := hsp.2.1 (fun w => (w / 8) ^ 4) (by decide)
    have h2d_eq : sumInt H (fun bu => sumInt H (fun bv => (wht2D m F bu bv / 8) ^ 4)) =
        sumInt (2 ^ (2 * m)) (fun z => (wht (2 * m) (pack2D m F) z / 8) ^ 4) := by
      conv => rhs; rw [hK', sumInt_mul_split H H, sumInt_swap]
      apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
      show (wht2D m F bu bv / 8) ^ 4 = (wht (2 * m) (pack2D m F) (bu + 2 ^ m * bv) / 8) ^ 4
      rw [wht2D_eq_wht m F bu bv hbu]
    rw [h2d_eq, hG]
    have h8div : ∀ b', (8 * wht (2 * m - 3) (fun y => pack2D m F (emb y)) b' / 8) ^ 4 =
        wht (2 * m - 3) (fun y => pack2D m F (emb y)) b' ^ 4 := fun b' => by
      have : 8 * wht (2 * m - 3) (fun y => pack2D m F (emb y)) b' / 8 =
          wht (2 * m - 3) (fun y => pack2D m F (emb y)) b' := by omega
      rw [this]
    rw [sumInt_congr (fun b' _ => h8div b'), sum_wht_fourth_eq_auto_sq, hM_pow]; rfl
  -- Also note `Jmode k d' d'` has `G_8` symmetries since `(d', d') = s1 ^^^ s2 ^^^ s3`!
  have hG8_J : ∀ (d_ : Nat) (hd_ : d_ < H) (sig t ay : Nat) (ht : t < 2) (hay : ay < 2),
      let f : Nat → Nat → Int := fun u v => Jmode k d_ d_ sig t 0 ay u v / 2
      (∀ u v, u < H → v < H → 2 * f u v = Jmode k d_ d_ sig t 0 ay u v) →
      (d_ = d ∨ d_ = d') →
      ∃ e1 e2 e3 : Int, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧
        (∀ u v, u < H → v < H → f (u ^^^ (H - 1)) v = e1 * f u v) ∧
        (∀ u v, u < H → v < H → f u (v ^^^ (H - 1)) = e2 * f u v) ∧
        (∀ u v, u < H → v < H → f (u ^^^ d) (v ^^^ d) = e3 * f u v) := by
    intro d_ hd_ sig t ay ht hay f hf2 hdd
    have h1 : ∀ u v, u < H → v < H → f (u ^^^ (H - 1)) v = signBit (t + d_ % 2 + 0) * f u v := by
      intro u v hu hv
      have hs : Jmode k d_ d_ sig t 0 ay (u ^^^ (H - 1)) v = signBit (t + d_ % 2 + 0) * Jmode k d_ d_ sig t 0 ay u v :=
        Jmode_symm_ubar k d_ d_ sig t 0 ay u v (by omega) hd_ hu ht
      have h2a := hf2 (u ^^^ (H - 1)) v (xor_lt_two_pow hu (by omega)) hv
      have h2b := hf2 u v hu hv
      exact div2_mul_sign _ _ _ (signBit_cases _) h2a h2b hs
    have h2 : ∀ u v, u < H → v < H → f u (v ^^^ (H - 1)) = signBit (t + d_ % 2 + ay) * f u v := by
      intro u v hu hv
      have hs : Jmode k d_ d_ sig t 0 ay u (v ^^^ (H - 1)) = signBit (t + d_ % 2 + ay) * Jmode k d_ d_ sig t 0 ay u v :=
        Jmode_symm_vbar k d_ d_ sig t 0 ay u v (by omega) hd_ hv ht
      have h2a := hf2 u (v ^^^ (H - 1)) hu (xor_lt_two_pow hv (by omega))
      have h2b := hf2 u v hu hv
      exact div2_mul_sign _ _ _ (signBit_cases _) h2a h2b hs
    have h3d_ : ∀ u v, u < H → v < H → f (u ^^^ d_) (v ^^^ d_) = signBit (sig * t) * f u v := by
      intro u v hu hv
      have hs := Jmode_symm_shift k d_ d_ sig t 0 ay u v hd_ hd_ hu hv ht
      have h2a := hf2 (u ^^^ d_) (v ^^^ d_) (xor_lt_two_pow hu hd_) (xor_lt_two_pow hv hd_)
      have h2b := hf2 u v hu hv
      exact div2_mul_sign _ _ _ (signBit_cases _) h2a h2b hs
    rcases hdd with rfl | rfl
    · exact ⟨_, _, _, signBit_cases _, signBit_cases _, signBit_cases _, h1, h2, h3d_⟩
    · refine ⟨signBit (t + d' % 2 + 0), signBit (t + d' % 2 + ay),
        signBit (t + d' % 2 + 0) * signBit (t + d' % 2 + ay) * signBit (sig * t),
        signBit_cases _, signBit_cases _,
        mul_pm1_pm1 _ _ (mul_pm1_pm1 _ _ (signBit_cases _) (signBit_cases _)) (signBit_cases _), h1, h2, ?_⟩
      · intro u v hu hv
        have hdd' : d = d' ^^^ (H - 1) := by dsimp only [d']; rw [xor_cancel_right]
        rw [hdd', ← Nat.xor_assoc u d' (H - 1), ← Nat.xor_assoc v d' (H - 1),
            h1 (u ^^^ d') ((v ^^^ d') ^^^ (H - 1)) (xor_lt_two_pow hu hd') (xor_lt_two_pow (xor_lt_two_pow hv hd') (by omega)),
            h2 (u ^^^ d') (v ^^^ d') (xor_lt_two_pow hu hd') (xor_lt_two_pow hv hd'),
            h3d_ u v hu hv]; ac_rfl
  -- Define `fA, fB, fAp, fBp` for `ay ∈ {0, 1}` and apply `hG8_A4`!
  let fA : Nat → Nat → Nat → Int := fun ay u v => Jmode k d d 0 (1 - d0) 0 ay u v / 2
  let fB : Nat → Nat → Nat → Int := fun ay u v => Jmode k d d 1 d0 0 ay u v / 2
  let fAp : Nat → Nat → Nat → Int := fun ay u v => Jmode k d' d' 0 (1 - d' % 2) 0 ay u v / 2
  let fBp : Nat → Nat → Nat → Int := fun ay u v => Jmode k d' d' 1 (d' % 2) 0 ay u v / 2
  have ⟨_, hJv_d⟩ := family3_Jdom_props k d d (by omega) hd hd rfl
  have ⟨_, hJv_dp⟩ := family3_Jdom_props k d' d' (by omega) hd' hd' rfl
  dsimp only at hJv_d hJv_dp
  have hf_val : ∀ ay, ay < 2 → ∀ u v, u < H → v < H →
      (fA ay u v = 0 ∨ fA ay u v = 1 ∨ fA ay u v = -1) ∧
      (fB ay u v = 0 ∨ fB ay u v = 1 ∨ fB ay u v = -1) ∧
      2 * fA ay u v = Jmode k d d 0 (1 - d0) 0 ay u v ∧
      2 * fB ay u v = Jmode k d d 1 d0 0 ay u v ∧
      2 * fAp ay u v = Jmode k d' d' 0 (1 - d' % 2) 0 ay u v ∧
      2 * fBp ay u v = Jmode k d' d' 1 (d' % 2) 0 ay u v := by
    intro ay hay u v hu hv
    have h1 := hJv_d 0 0 ay (by decide) (by decide) hay u v hu hv
    have h2 := hJv_d 1 0 ay (by decide) (by decide) hay u v hu hv
    have h3 := hJv_dp 0 0 ay (by decide) (by decide) hay u v hu hv
    have h4 := hJv_dp 1 0 ay (by decide) (by decide) hay u v hu hv
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at h1 h2 h3 h4
    dsimp only [fA, fB, fAp, fBp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h | h <;> rw [h] <;> decide
    · rcases h2 with h | h | h <;> rw [h] <;> decide
    · rcases h1 with h | h | h <;> rw [h] <;> decide
    · rcases h2 with h | h | h <;> rw [h] <;> decide
    · rcases h3 with h | h | h <;> rw [h] <;> decide
    · rcases h4 with h | h | h <;> rw [h] <;> decide
  have hsum_d := odd_sqdiff_diag_eq_2_Jsum k d hk hd1 hd2
  have hsum_dp := odd_sqdiff_diag_eq_2_Jsum k d' hk hd'1 hd'2
  dsimp only at hsum_d hsum_dp
  -- Convert all 8 `wht2D^4` sums to `M * A4 (2m - 3) (f_q)` via `hG8_A4`!
  have hA4_f : ∀ ay, ay < 2 →
      sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fA ay) bu bv / 8) ^ 4 + (wht2D m (fB ay) bu bv / 8) ^ 4)) =
      M * (A4 (2 * m - 3) (fun y => pack2D m (fA ay) (emb y)) + A4 (2 * m - 3) (fun y => pack2D m (fB ay) (emb y))) := by
    intro ay hay; rw [sumInt_congr (fun bu _ => sumInt_add H _ _), sumInt_add, Int.mul_add]
    rcases hG8_J d hd 0 (1 - d0) ay (by omega) hay (fun u v hu hv => (hf_val ay hay u v hu hv).2.2.1) (Or.inl rfl) with
      ⟨e1, e2, e3, he1, he2, he3, h1, h2, h3⟩
    rcases hG8_J d hd 1 d0 ay (by omega) hay (fun u v hu hv => (hf_val ay hay u v hu hv).2.2.2.1) (Or.inl rfl) with
      ⟨e1', e2', e3', he1', he2', he3', h1', h2', h3'⟩
    rw [hG8_A4 (fA ay) e1 e2 e3 he1 he2 he3 h1 h2 h3, hG8_A4 (fB ay) e1' e2' e3' he1' he2' he3' h1' h2' h3']
  have hA4_fp : ∀ ay, ay < 2 →
      sumInt H (fun bu => sumInt H (fun bv => (wht2D m (fAp ay) bu bv / 8) ^ 4 + (wht2D m (fBp ay) bu bv / 8) ^ 4)) =
      M * (A4 (2 * m - 3) (fun y => pack2D m (fAp ay) (emb y)) + A4 (2 * m - 3) (fun y => pack2D m (fBp ay) (emb y))) := by
    intro ay hay; rw [sumInt_congr (fun bu _ => sumInt_add H _ _), sumInt_add, Int.mul_add]
    rcases hG8_J d' hd' 0 (1 - d' % 2) ay (by omega) hay (fun u v hu hv => (hf_val ay hay u v hu hv).2.2.2.2.1) (Or.inr rfl) with
      ⟨e1, e2, e3, he1, he2, he3, h1, h2, h3⟩
    rcases hG8_J d' hd' 1 (d' % 2) ay (by omega) hay (fun u v hu hv => (hf_val ay hay u v hu hv).2.2.2.2.2) (Or.inr rfl) with
      ⟨e1', e2', e3', he1', he2', he3', h1', h2', h3'⟩
    rw [hG8_A4 (fAp ay) e1 e2 e3 he1 he2 he3 h1 h2 h3, hG8_A4 (fBp ay) e1' e2' e3' he1' he2' he3' h1' h2' h3']
  -- Define transversal functions on `[0, M)` (`r_q = 2 * m - 3`)!
  let rq := 2 * m - 3
  let fA0q : Nat → Int := fun y => pack2D m (fA 0) (emb y)
  let fB0q : Nat → Int := fun y => pack2D m (fB 0) (emb y)
  let fA1q : Nat → Int := fun y => pack2D m (fA 1) (emb y)
  let fB1q : Nat → Int := fun y => pack2D m (fB 1) (emb y)
  let P00q : Nat → Int := fun y => pack2D m (P00_fn k) (emb y)
  let P01q : Nat → Int := fun y => pack2D m (P01_fn k) (emb y)
  -- Relate `fAp, fBp` on `emb` to `P00q * fB0q, P00q * fA0q, P01q * fA1q, P01q * fB1q`!
  have hA4_neg : ∀ (c : Int) (h : Nat → Int), (c = 1 ∨ c = -1) → A4 rq (fun y => c * h y) = A4 rq h := by
    intro c h hc; unfold A4; apply sumInt_congr; intro z _
    congr 1; unfold auto1D; apply sumInt_congr; intro x _
    rcases hc with rfl | rfl
    · simp only [Int.one_mul]
    · simp only [Int.neg_one_mul]; exact Int.neg_mul_neg _ _
  have hfp_eq :
      A4 rq (fun y => pack2D m (fAp 0) (emb y)) = A4 rq (fun y => P00q y * fB0q y) ∧
      A4 rq (fun y => pack2D m (fBp 0) (emb y)) = A4 rq (fun y => P00q y * fA0q y) ∧
      A4 rq (fun y => pack2D m (fAp 1) (emb y)) = A4 rq (fun y => P01q y * fA1q y) ∧
      A4 rq (fun y => pack2D m (fBp 1) (emb y)) = A4 rq (fun y => P01q y * fB1q y) := by
    have hK' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
    have hpt_emb : ∀ y, y < 2 ^ rq →
        pack2D m (fAp 0) (emb y) = signBit (1 - d0) * (P00q y * fB0q y) ∧
        pack2D m (fBp 0) (emb y) = -signBit (1 - d0) * (P00q y * fA0q y) ∧
        pack2D m (fAp 1) (emb y) = P01q y * fA1q y ∧
        pack2D m (fBp 1) (emb y) = P01q y * fB1q y := by
      intro y hy
      have hx := hemb y hy
      have hu : emb y % H < H := Nat.mod_lt _ hHpos
      have hv : emb y / H < H := by rw [hK'] at hx; exact Nat.div_lt_of_lt_mul hx
      have hpr := Jmode_comp_P_ratio k d (emb y % H) (emb y / H) (by omega) hd hu hv
      dsimp only at hpr
      have hv0 := hf_val 0 (by decide) (emb y % H) (emb y / H) hu hv
      have hv1 := hf_val 1 (by decide) (emb y % H) (emb y / H) hu hv
      have hP00_pm : P00_fn k (emb y % H) (emb y / H) = 1 ∨ P00_fn k (emb y % H) (emb y / H) = -1 := signBit_cases _
      have hP01_pm : P01_fn k (emb y % H) (emb y / H) = 1 ∨ P01_fn k (emb y % H) (emb y / H) = -1 := signBit_cases _
      have hs_neg : -signBit (1 - d0) = 1 ∨ -signBit (1 - d0) = -1 := by
        rcases signBit_cases (1 - d0) with h | h <;> simp [h]
      unfold pack2D; dsimp only [fAp, fBp, fA0q, fB0q, fA1q, fB1q, P00q, P01q, fA, fB]
      rw [show 2 ^ m = H from rfl, hd'10, hd'0]
      unfold pack2D; rw [show 2 ^ m = H from rfl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h2a := hv0.2.2.2.2.1; dsimp only [fAp] at h2a; rw [hd'10] at h2a
        exact div2_mul_sign2 _ _ _ _ (signBit_cases _) hP00_pm h2a hv0.2.2.2.1 hpr.1
      · have h2a := hv0.2.2.2.2.2; dsimp only [fBp] at h2a; rw [hd'0] at h2a
        exact div2_mul_sign2 _ _ _ _ hs_neg hP00_pm h2a hv0.2.2.1 hpr.2.1
      · have h2a := hv1.2.2.2.2.1; dsimp only [fAp] at h2a; rw [hd'10] at h2a
        exact div2_mul_sign _ _ _ hP01_pm h2a hv1.2.2.1 hpr.2.2.1
      · have h2a := hv1.2.2.2.2.2; dsimp only [fBp] at h2a; rw [hd'0] at h2a
        exact div2_mul_sign _ _ _ hP01_pm h2a hv1.2.2.2.1 hpr.2.2.2
    have hA4_congr : ∀ h1 h2 : Nat → Int, (∀ y, y < 2 ^ rq → h1 y = h2 y) → A4 rq h1 = A4 rq h2 := by
      intro h1 h2 heq; unfold A4; apply sumInt_congr; intro c hc; congr 1
      unfold auto1D; apply sumInt_congr; intro x hx; rw [heq x hx, heq (x ^^^ c) (xor_lt_two_pow hx hc)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA4_congr _ _ (fun y hy => (hpt_emb y hy).1), hA4_neg _ _ (signBit_cases _)]
    · rw [hA4_congr _ _ (fun y hy => (hpt_emb y hy).2.1),
          hA4_neg _ _ (by rcases signBit_cases (1 - d0) with h | h <;> simp [h])]
    · exact hA4_congr _ _ (fun y hy => (hpt_emb y hy).2.2.1)
    · exact hA4_congr _ _ (fun y hy => (hpt_emb y hy).2.2.2)
  -- Apply `lemma_sign_cancel_mod32` on `[0, 2^rq)` to strip ALL signs from `fA0q, fB0q, fA1q, fB1q`!
  let SA0q : Nat → Int := fun y => fA0q y * fA0q y
  let SB0q : Nat → Int := fun y => fB0q y * fB0q y
  let SA1q : Nat → Int := fun y => fA1q y * fA1q y
  let SB1q : Nat → Int := fun y => fB1q y * fB1q y
  have hsc32 : ∀ (f P : Nat → Int),
      (∀ y, y < 2 ^ rq → f y = 0 ∨ f y = 1 ∨ f y = -1) →
      (∀ y, y < 2 ^ rq → P y = 1 ∨ P y = -1) →
      (32 : Int) ∣ ((A4 rq (fun y => f y * f y) + A4 rq (fun y => P y * (f y * f y))) -
                    (A4 rq f + A4 rq (fun y => P y * f y))) := by
    intro f P hf hP; unfold A4
    rw [← sumInt_add, ← sumInt_add, ← sumInt_sub]
    apply sumInt_dvd_pt; intro c hc
    exact lemma_sign_cancel_mod32 rq c hc f P hf hP
  have hK' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hemb_uv : ∀ y, y < 2 ^ rq → emb y % H < H ∧ emb y / H < H := fun y hy => by
    have hx := hemb y hy; exact ⟨Nat.mod_lt _ hHpos, by rw [hK'] at hx; exact Nat.div_lt_of_lt_mul hx⟩
  have hscA0 := hsc32 fA0q P00q
    (fun y hy => by dsimp only [fA0q]; unfold pack2D; rw [show 2 ^ m = H from rfl]; exact (hf_val 0 (by decide) _ _ (hemb_uv y hy).1 (hemb_uv y hy).2).1)
    (fun y _ => by dsimp only [P00q]; unfold pack2D P00_fn; exact signBit_cases _)
  have hscB0 := hsc32 fB0q P00q
    (fun y hy => by dsimp only [fB0q]; unfold pack2D; rw [show 2 ^ m = H from rfl]; exact (hf_val 0 (by decide) _ _ (hemb_uv y hy).1 (hemb_uv y hy).2).2.1)
    (fun y _ => by dsimp only [P00q]; unfold pack2D P00_fn; exact signBit_cases _)
  have hscA1 := hsc32 fA1q P01q
    (fun y hy => by dsimp only [fA1q]; unfold pack2D; rw [show 2 ^ m = H from rfl]; exact (hf_val 1 (by decide) _ _ (hemb_uv y hy).1 (hemb_uv y hy).2).1)
    (fun y _ => by dsimp only [P01q]; unfold pack2D P01_fn; exact signBit_cases _)
  have hscB1 := hsc32 fB1q P01q
    (fun y hy => by dsimp only [fB1q]; unfold pack2D; rw [show 2 ^ m = H from rfl]; exact (hf_val 1 (by decide) _ _ (hemb_uv y hy).1 (hemb_uv y hy).2).2.1)
    (fun y _ => by dsimp only [P01q]; unfold pack2D P01_fn; exact signBit_cases _)
  -- Step A: Collapse `M * (A4(P00q*SA0q) + A4(P00q*SB0q) + A4(P01q*SA1q) + A4(P01q*SB1q))` to `sP` → `odd_sqdiff_00 k`!
  have hP00_sym : ∀ u v, u < H → v < H →
      P00_fn k (u ^^^ (H - 1)) v = -P00_fn k u v ∧ P00_fn k u (v ^^^ (H - 1)) = -P00_fn k u v :=
    fun u v hu hv => (P00_P01_sym_hbar k u v (by omega) hu hv).1
  have hP01_sym : ∀ u v, u < H → v < H →
      P01_fn k (u ^^^ (H - 1)) v = P01_fn k u v ∧ P01_fn k u (v ^^^ (H - 1)) = P01_fn k u v :=
    fun u v hu hv => (P00_P01_sym_hbar k u v (by omega) hu hv).2
  -- `G_8` invariance of `SA0, SB0, SA1, SB1, g00, g01`, and `P00*SA0, P00*SB0, P01*SA1, P01*SB1`!
  have hSA_sym : ∀ ay, ay < 2 →
      (∀ u v, u < H → v < H → (fA ay (u ^^^ (H - 1)) v) ^ 2 = (fA ay u v) ^ 2) ∧
      (∀ u v, u < H → v < H → (fA ay u (v ^^^ (H - 1))) ^ 2 = (fA ay u v) ^ 2) ∧
      (∀ u v, u < H → v < H → (fA ay (u ^^^ d) (v ^^^ d)) ^ 2 = (fA ay u v) ^ 2) := by
    intro ay hay
    rcases hG8_J d hd 0 (1 - d0) ay (by omega) hay (fun u v hu hv => (hf_val ay hay u v hu hv).2.2.1) (Or.inl rfl) with
      ⟨e1, e2, e3, he1, he2, he3, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨fun u v hu hv => by dsimp only [fA]; rw [h1 u v hu hv]; rcases he1 with rfl | rfl; simp; rw [Int.neg_one_mul]; exact ring_neg_sq _,
            fun u v hu hv => by dsimp only [fA]; rw [h2 u v hu hv]; rcases he2 with rfl | rfl; simp; rw [Int.neg_one_mul]; exact ring_neg_sq _,
            fun u v hu hv => by dsimp only [fA]; rw [h3 u v hu hv]; rcases he3 with rfl | rfl; simp; rw [Int.neg_one_mul]; exact ring_neg_sq _⟩
  have hP00_d : ∀ u v, u < H → v < H →
      P00_fn k (u ^^^ d) (v ^^^ d) = signBit d0 * g00_fn k d u v * P00_fn k u v := by
    intro u v hu hv
    unfold P00_fn g00_fn ind00_bit
    rw [← signBit_add, ← signBit_add]
    have hx_mod2 : ∀ a, (a ^^^ d) % 2 = (a % 2 + d % 2) % 2 := fun a => xor_mod2_dsq a d
    have hx_bit1 : ∀ a, ((a ^^^ d) / 2) % 2 = ((a / 2) % 2 + (d / 2) % 2) % 2 := fun a => xor_bit1_eq a d
    apply signBit_eq_of_mod2
    rw [hx_mod2 u, hx_mod2 v, hx_bit1 u, hx_bit1 v]
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hu0 | hu0 <;>
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv0 <;>
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0' | hd0' <;>
    simp only [hu0, hv0, hd0', d0] <;> omega
  have hP01_d : ∀ u v, u < H → v < H →
      P01_fn k (u ^^^ d) (v ^^^ d) = g01_fn k d u v * P01_fn k u v := by
    intro u v hu hv
    unfold P01_fn g01_fn ind01_bit
    rw [← signBit_add]
    have hx_mod2 : ∀ a, (a ^^^ d) % 2 = (a % 2 + d % 2) % 2 := fun a => xor_mod2_dsq a d
    have hx_bit1 : ∀ a, ((a ^^^ d) / 2) % 2 = ((a / 2) % 2 + (d / 2) % 2) % 2 := fun a => xor_bit1_eq a d
    apply signBit_eq_of_mod2
    rw [hx_mod2 u, hx_mod2 v, hx_bit1 u, hx_bit1 v]
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hu0 | hu0 <;>
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv0 <;>
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0' | hd0' <;>
    simp only [hu0, hv0, hd0'] <;> omega
  -- Collapse `M * (A4(P00q*SA0q) + A4(P00q*SB0q)) = ∑ (wht2D m P00 / 8)^4` and same for `P01`!
  have hP00_collapse :
      M * (A4 rq (fun y => P00q y * SA0q y) + A4 rq (fun y => P00q y * SB0q y)) =
      sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P00_fn k) bu bv / 8) ^ 4)) := by
    let gA : Nat → Nat → Int := fun u v => P00_fn k u v * (fA 0 u v * fA 0 u v)
    let gB : Nat → Nat → Int := fun u v => P00_fn k u v * (fB 0 u v * fB 0 u v)
    have hSA0 := hSA_sym 0 (by decide)
    have hB_sq : ∀ u v, u < H → v < H → fB 0 u v * fB 0 u v = 1 - fA 0 u v * fA 0 u v := fun u v hu hv => by
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).1; dsimp only [fA, fB, d0]; omega
    have hA_d : ∀ u v, u < H → v < H → gA (u ^^^ d) (v ^^^ d) = -signBit d0 * gA u v := by
      intro u v hu hv; dsimp only [gA]
      rw [hP00_d u v hu hv]
      have hsq := hSA0.2.2 u v hu hv; rw [int_pow2, int_pow2] at hsq; rw [hsq]
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).1
      have h01 : ind00_bit k d u v = 0 ∨ ind00_bit k d u v = 1 := by
        have := Nat.mod_lt (th00_bit k u v + th00_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (u % 2 + v % 2)) (by decide : 0 < 2)
        unfold ind00_bit; omega
      dsimp only [fA, d0] at *; rw [hi.1]; unfold g00_fn signBit
      rcases h01 with h | h <;> simp [h]
    have hB_d : ∀ u v, u < H → v < H → gB (u ^^^ d) (v ^^^ d) = signBit d0 * gB u v := by
      intro u v hu hv; dsimp only [gB]
      rw [hP00_d u v hu hv, hB_sq (u ^^^ d) (v ^^^ d) (xor_lt_two_pow hu hd) (xor_lt_two_pow hv hd), hB_sq u v hu hv]
      have hsq := hSA0.2.2 u v hu hv; rw [int_pow2, int_pow2] at hsq; rw [hsq]
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).1
      have h01 : ind00_bit k d u v = 0 ∨ ind00_bit k d u v = 1 := by
        have := Nat.mod_lt (th00_bit k u v + th00_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (u % 2 + v % 2)) (by decide : 0 < 2)
        unfold ind00_bit; omega
      dsimp only [fA, d0] at *; rw [hi.1]; unfold g00_fn signBit
      rcases h01 with h | h <;> simp [h]
    have heA := hG8_A4 gA (-1) (-1) (-signBit d0) (Or.inr rfl) (Or.inr rfl)
      (by rcases signBit_cases d0 with h | h <;> simp [h])
      (fun u v hu hv => by dsimp only [gA]; rw [(hP00_sym u v hu hv).1]; have := hSA0.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; exact ring_neg_mul_eq _ _)
      (fun u v hu hv => by dsimp only [gA]; rw [(hP00_sym u v hu hv).2]; have := hSA0.2.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; exact ring_neg_mul_eq _ _)
      hA_d
    have heB := hG8_A4 gB (-1) (-1) (signBit d0) (Or.inr rfl) (Or.inr rfl) (signBit_cases d0)
      (fun u v hu hv => by dsimp only [gB]; rw [(hP00_sym u v hu hv).1, hB_sq _ _ (xor_lt_two_pow hu hHm1_lt) hv, hB_sq _ _ hu hv]; have := hSA0.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; exact ring_neg_mul_eq _ _)
      (fun u v hu hv => by dsimp only [gB]; rw [(hP00_sym u v hu hv).2, hB_sq _ _ hu (xor_lt_two_pow hv hHm1_lt), hB_sq _ _ hu hv]; have := hSA0.2.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; exact ring_neg_mul_eq _ _)
      hB_d
    show M * (A4 (2 * m - 3) (fun y => pack2D m gA (emb y)) + A4 (2 * m - 3) (fun y => pack2D m gB (emb y))) = _
    rw [Int.mul_add, ← heA, ← heB, ← sumInt_add]
    apply sumInt_congr; intro bu hbu; rw [← sumInt_add]; apply sumInt_congr; intro bv hbv
    -- `wht2D m gA` and `wht2D m gB` have disjoint supports (opposite `chi(d,d)` sign) and sum to `wht2D m P00`!
    have hsum_w : wht2D m gA bu bv + wht2D m gB bu bv = wht2D m (P00_fn k) bu bv := by
      unfold wht2D; rw [← sumInt_add]; apply sumInt_congr; intro u hu
      rw [← sumInt_add]; apply sumInt_congr; intro v hv
      dsimp only [gA, gB]; rw [hB_sq u v hu hv]; exact ring_split_1 _ _ _ _
    have hdisj : wht2D m gA bu bv = 0 ∨ wht2D m gB bu bv = 0 := by
      by_cases hc : chi m bu d * chi m bv d = signBit d0
      · left; exact wht2D_zero_of_diag_shift m d bu bv hd gA (-signBit d0)
          (by rcases signBit_cases d0 with h | h <;> simp [h]) hA_d
          (by rw [hc]; rcases signBit_cases d0 with h | h <;> simp [h])
      · right; exact wht2D_zero_of_diag_shift m d bu bv hd gB (signBit d0) (signBit_cases d0) hB_d hc
    rcases hdisj with h0 | h0 <;> rw [h0] at hsum_w ⊢ <;> simp [← hsum_w]
  have hP01_collapse :
      M * (A4 rq (fun y => P01q y * SA1q y) + A4 rq (fun y => P01q y * SB1q y)) =
      sumInt H (fun bu => sumInt H (fun bv => (wht2D m (P01_fn k) bu bv / 8) ^ 4)) := by
    let gA : Nat → Nat → Int := fun u v => P01_fn k u v * (fA 1 u v * fA 1 u v)
    let gB : Nat → Nat → Int := fun u v => P01_fn k u v * (fB 1 u v * fB 1 u v)
    have hSA1 := hSA_sym 1 (by decide)
    have hB_sq : ∀ u v, u < H → v < H → fB 1 u v * fB 1 u v = 1 - fA 1 u v * fA 1 u v := fun u v hu hv => by
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).2; dsimp only [fA, fB, d0]; omega
    have hA_d : ∀ u v, u < H → v < H → gA (u ^^^ d) (v ^^^ d) = -1 * gA u v := by
      intro u v hu hv; dsimp only [gA]
      rw [hP01_d u v hu hv]
      have hsq := hSA1.2.2 u v hu hv; rw [int_pow2, int_pow2] at hsq; rw [hsq]
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).2
      have h01 : ind01_bit k d u v = 0 ∨ ind01_bit k d u v = 1 := by
        have := Nat.mod_lt (th01_bit k u v + th01_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (1 + u % 2 + v % 2)) (by decide : 0 < 2)
        unfold ind01_bit; omega
      dsimp only [fA, d0] at *; rw [hi.1]; unfold g01_fn signBit
      rcases h01 with h | h <;> simp [h]
    have hB_d : ∀ u v, u < H → v < H → gB (u ^^^ d) (v ^^^ d) = 1 * gB u v := by
      intro u v hu hv; dsimp only [gB]
      rw [hP01_d u v hu hv, hB_sq (u ^^^ d) (v ^^^ d) (xor_lt_two_pow hu hd) (xor_lt_two_pow hv hd), hB_sq u v hu hv]
      have hsq := hSA1.2.2 u v hu hv; rw [int_pow2, int_pow2] at hsq; rw [hsq]
      have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).2
      have h01 : ind01_bit k d u v = 0 ∨ ind01_bit k d u v = 1 := by
        have := Nat.mod_lt (th01_bit k u v + th01_bit k (u ^^^ d) (v ^^^ d) + (d % 2) * (1 + u % 2 + v % 2)) (by decide : 0 < 2)
        unfold ind01_bit; omega
      dsimp only [fA, d0] at *; rw [hi.1]; unfold g01_fn signBit
      rcases h01 with h | h <;> simp [h]
    have heA := hG8_A4 gA 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      (fun u v hu hv => by dsimp only [gA]; rw [(hP01_sym u v hu hv).1]; have := hSA1.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega)
      (fun u v hu hv => by dsimp only [gA]; rw [(hP01_sym u v hu hv).2]; have := hSA1.2.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega)
      hA_d
    have heB := hG8_A4 gB 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (fun u v hu hv => by dsimp only [gB]; rw [(hP01_sym u v hu hv).1, hB_sq _ _ (xor_lt_two_pow hu hHm1_lt) hv, hB_sq _ _ hu hv]; have := hSA1.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega)
      (fun u v hu hv => by dsimp only [gB]; rw [(hP01_sym u v hu hv).2, hB_sq _ _ hu (xor_lt_two_pow hv hHm1_lt), hB_sq _ _ hu hv]; have := hSA1.2.1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega)
      hB_d
    show M * (A4 (2 * m - 3) (fun y => pack2D m gA (emb y)) + A4 (2 * m - 3) (fun y => pack2D m gB (emb y))) = _
    rw [Int.mul_add, ← heA, ← heB, ← sumInt_add]
    apply sumInt_congr; intro bu hbu; rw [← sumInt_add]; apply sumInt_congr; intro bv hbv
    have hsum_w : wht2D m gA bu bv + wht2D m gB bu bv = wht2D m (P01_fn k) bu bv := by
      unfold wht2D; rw [← sumInt_add]; apply sumInt_congr; intro u hu
      rw [← sumInt_add]; apply sumInt_congr; intro v hv
      dsimp only [gA, gB]; rw [hB_sq u v hu hv]; exact ring_split_1 _ _ _ _
    have hdisj : wht2D m gA bu bv = 0 ∨ wht2D m gB bu bv = 0 := by
      by_cases hc : chi m bu d * chi m bv d = 1
      · left; exact wht2D_zero_of_diag_shift m d bu bv hd gA (-1) (Or.inr rfl) hA_d (by rw [hc]; decide)
      · right; exact wht2D_zero_of_diag_shift m d bu bv hd gB 1 (Or.inl rfl) hB_d hc
    rcases hdisj with h0 | h0 <;> rw [h0] at hsum_w ⊢ <;> simp [← hsum_w]
  -- Step B: Relate `M * (A4(SA0q) + A4(SB0q))` to `2 * u00_sum k d` (+ DC terms div by `32*M`)!
  have hg_sym : ∀ (g : Nat → Nat → Int) (f : Nat → Nat → Int),
      (∀ u v, u < H → v < H → g u v = 1 - 2 * (f u v * f u v)) →
      (∀ u v, u < H → v < H → (f (u ^^^ (H - 1)) v) ^ 2 = (f u v) ^ 2) →
      (∀ u v, u < H → v < H → (f u (v ^^^ (H - 1))) ^ 2 = (f u v) ^ 2) →
      (∀ u v, u < H → v < H → (f (u ^^^ d) (v ^^^ d)) ^ 2 = (f u v) ^ 2) →
      (∀ u v, u < H → v < H → g (u ^^^ (H - 1)) v = 1 * g u v) ∧
      (∀ u v, u < H → v < H → g u (v ^^^ (H - 1)) = 1 * g u v) ∧
      (∀ u v, u < H → v < H → g (u ^^^ d) (v ^^^ d) = 1 * g u v) := by
    intro g f hg h1 h2 h3
    refine ⟨fun u v hu hv => by rw [hg _ _ (xor_lt_two_pow hu (by omega)) hv, hg u v hu hv]; have := h1 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega,
            fun u v hu hv => by rw [hg _ _ hu (xor_lt_two_pow hv (by omega)), hg u v hu hv]; have := h2 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega,
            fun u v hu hv => by rw [hg _ _ (xor_lt_two_pow hu hd) (xor_lt_two_pow hv hd), hg u v hu hv]; have := h3 u v hu hv; rw [int_pow2, int_pow2] at this; rw [this]; omega⟩
  have hSA_to_u : ∀ (g : Nat → Nat → Int) (SA SB : Nat → Int),
      (∀ y, y < 2 ^ rq → SA y + SB y = 1 ∧ SB y - SA y = pack2D m g (emb y)) →
      (∀ u v, u < H → v < H → g (u ^^^ (H - 1)) v = 1 * g u v) →
      (∀ u v, u < H → v < H → g u (v ^^^ (H - 1)) = 1 * g u v) →
      (∀ u v, u < H → v < H → g (u ^^^ d) (v ^^^ d) = 1 * g u v) →
      let usum := sumInt H (fun bu => sumInt H (fun bv => (wht2D m g bu bv / 16) ^ 4))
      M ∣ usum ∧ (32 * M) ∣ (M * (A4 rq SA + A4 rq SB) - 2 * usum) := by
    intro g SA SB hAB hg1 hg2 hg3 usum
    have hG8 := hG8_A4 g 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hg1 hg2 hg3
    let gq : Nat → Int := fun y => pack2D m g (emb y)
    have hsum_AB : ∀ b, b < 2 ^ rq → wht rq SA b + wht rq SB b = if b = 0 then M else 0 := by
      intro b hb; unfold wht; rw [← sumInt_add]
      have h1 : sumInt (2 ^ rq) (fun y => SA y * chi rq b y + SB y * chi rq b y) =
          sumInt (2 ^ rq) (fun y => chi rq y b) := by
        apply sumInt_congr; intro y hy; rw [chi_comm rq b y, ← Int.add_mul, (hAB y hy).1, Int.one_mul]
      rw [h1, sumInt_chi_orthog rq b hb, hM_pow]
    have hdiff_AB : ∀ b, b < 2 ^ rq → wht rq SB b - wht rq SA b = wht rq gq b := by
      intro b _; unfold wht; rw [← sumInt_sub]
      apply sumInt_congr; intro y hy; rw [← Int.sub_mul, (hAB y hy).2]
    have h2_wgq : ∀ b, b < 2 ^ rq → (2 : Int) ∣ wht rq gq b := by
      intro b hb
      have hs := hsum_AB b hb; have hd' := hdiff_AB b hb
      rcases hM32 with ⟨qM, hqM⟩
      by_cases hb0 : b = 0
      · subst hb0; simp only [↓reduceIte] at hs; exact ⟨wht rq SB 0 - 16 * qM, by omega⟩
      · simp only [hb0, ↓reduceIte] at hs; exact ⟨wht rq SB b, by omega⟩
    -- Prove `16 * usum = M * A4 rq gq`!
    have h16_u : 16 * usum = M * A4 rq gq := by
      have hG_sp : usum = sumInt (2 ^ rq) (fun b' => (wht rq gq b' / 2) ^ 4) := by
        have hK'' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
        have hpack_lt : ∀ x, x < 2 ^ (2 * m) → x % H < H ∧ x / H < H := fun x hx => by
          refine ⟨Nat.mod_lt _ hHpos, ?_⟩; rw [hK''] at hx; exact Nat.div_lt_of_lt_mul hx
        have hf1 : ∀ x, x < 2 ^ (2 * m) → pack2D m g (x ^^^ s1) = 1 * pack2D m g x := by
          intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
          have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
          have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H) := by
            conv => lhs; rw [hx_eq]
            have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := H - 1) (b2 := 0) hu (by omega)
            simpa [s1, H] using this
          rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu (by omega)),
              add_mul_pow_div (xor_lt_two_pow hu (by omega))]; exact hg1 _ _ hu hv
        have hf2 : ∀ x, x < 2 ^ (2 * m) → pack2D m g (x ^^^ s2) = 1 * pack2D m g x := by
          intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
          have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
          have hxor : x ^^^ s2 = x % H + H * (x / H ^^^ (H - 1)) := by
            conv => lhs; rw [hx_eq]
            have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := 0) (b2 := H - 1) hu hHpos
            simpa [s2, H] using this
          rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod hu, add_mul_pow_div hu]; exact hg2 _ _ hu hv
        have hf3 : ∀ x, x < 2 ^ (2 * m) → pack2D m g (x ^^^ s3) = 1 * pack2D m g x := by
          intro x hx; have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
          have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
          have hxor : x ^^^ s3 = (x % H ^^^ d) + H * (x / H ^^^ d) := by
            conv => lhs; rw [hx_eq]
            have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := d) (b2 := d) hu hd
            simpa [s3, H] using this
          rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hd),
              add_mul_pow_div (xor_lt_two_pow hu hd)]; exact hg3 _ _ hu hv
        have hsp := hspec 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (pack2D m g) hf1 hf2 hf3
        have hG := hsp.2.1 (fun w => (w / 16) ^ 4) (by decide)
        have h2d_eq : usum = sumInt (2 ^ (2 * m)) (fun z => (wht (2 * m) (pack2D m g) z / 16) ^ 4) := by
          dsimp only [usum]
          conv => rhs; rw [hK'', sumInt_mul_split H H, sumInt_swap]
          apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
          show (wht2D m g bu bv / 16) ^ 4 = (wht (2 * m) (pack2D m g) (bu + 2 ^ m * bv) / 16) ^ 4
          rw [wht2D_eq_wht m g bu bv hbu]
        rw [h2d_eq, hG]; apply sumInt_congr; intro b' _
        have h16 : 8 * wht rq gq b' / 16 = wht rq gq b' / 2 := by omega
        dsimp only [gq, rq]; rw [h16]
      rw [hG_sp, ← sumInt_mul_left]
      have h16w : sumInt (2 ^ rq) (fun b' => 16 * (wht rq gq b' / 2) ^ 4) =
          sumInt (2 ^ rq) (fun b' => wht rq gq b' ^ 4) := by
        apply sumInt_congr; intro b' hb'
        rcases h2_wgq b' hb' with ⟨q, hq⟩; rw [hq]
        have : 2 * q / 2 = q := by omega
        rw [this]; exact ring_16_pow4 q
      rw [h16w, sum_wht_fourth_eq_auto_sq, hM_pow]; rfl
    -- Prove `16 ∣ A4 rq gq` (since `gq = 2*SB - 1`, `4 ∣ auto1D rq gq c` for every `c`!) → `M ∣ usum`!
    have h16_A4 : (16 : Int) ∣ A4 rq gq := by
      unfold A4; apply sumInt_dvd_pt; intro c hc
      have h4_auto : (4 : Int) ∣ auto1D rq gq c := by
        have hsum_SB : auto1D rq gq c = M - 4 * sumInt (2 ^ rq) SB + 4 * auto1D rq SB c := by
          have hSB_sh : sumInt (2 ^ rq) (fun x => SB (x ^^^ c)) = sumInt (2 ^ rq) SB :=
            sumInt_xor_reindex rq c hc SB
          unfold auto1D
          have hpt : ∀ x, x < 2 ^ rq → gq x * gq (x ^^^ c) = 1 - 2 * SB x - 2 * SB (x ^^^ c) + 4 * (SB x * SB (x ^^^ c)) := by
            intro x hx
            have h1 := hAB x hx; have h2 := hAB (x ^^^ c) (xor_lt_two_pow hx hc)
            have hg1' : gq x = 2 * SB x - 1 := by dsimp only [gq]; omega
            have hg2' : gq (x ^^^ c) = 2 * SB (x ^^^ c) - 1 := by dsimp only [gq]; omega
            rw [hg1', hg2']; exact ring_two_sub1_prod _ _
          rw [sumInt_congr hpt, sumInt_add, sumInt_sub, sumInt_sub, sumInt_const,
              sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, hSB_sh]
          push_cast; rw [hM_pow]; omega
        rcases hM32 with ⟨qM, hqM⟩
        exact ⟨8 * qM - sumInt (2 ^ rq) SB + auto1D rq SB c, by omega⟩
      rcases h4_auto with ⟨q, hq⟩; exact ⟨q * q, by rw [hq]; exact ring_four_sq q⟩
    have hM_dvd_u : M ∣ usum := by
      rcases h16_A4 with ⟨u, hu⟩; rw [hu] at h16_u
      have : 16 * usum = 16 * (M * u) := by rw [h16_u]; ac_rfl
      exact ⟨u, by omega⟩
    -- Prove `(32 * M) ∣ (M * (A4 rq SA + A4 rq SB) - 2 * usum)`!
    have h32M : (32 * M) ∣ (M * (A4 rq SA + A4 rq SB) - 2 * usum) := by
      have hsum_w4 : M * (A4 rq SA + A4 rq SB) = sumInt (2 ^ rq) (fun b => wht rq SA b ^ 4 + wht rq SB b ^ 4) := by
        unfold A4; rw [Int.mul_add, ← hM_pow, ← sum_wht_fourth_eq_auto_sq, ← sum_wht_fourth_eq_auto_sq, ← sumInt_add]
      have h2u : 2 * usum = sumInt (2 ^ rq) (fun b => 2 * (wht rq gq b / 2) ^ 4) := by
        have h2 : sumInt (2 ^ rq) (fun b => 16 * (2 * (wht rq gq b / 2) ^ 4)) =
            2 * sumInt (2 ^ rq) (fun b => wht rq gq b ^ 4) := by
          rw [← sumInt_mul_left]; apply sumInt_congr; intro b hb
          rcases h2_wgq b hb with ⟨q, hq⟩; rw [hq]; have : 2 * q / 2 = q := by omega
          rw [this]; exact ring_16_2_pow4 q
        have hM_rq : (2 : Int) ^ rq = M := hM_pow
        have h1 : 16 * (2 * usum) = 16 * sumInt (2 ^ rq) (fun b => 2 * (wht rq gq b / 2) ^ 4) := by
          calc 16 * (2 * usum) = 2 * (16 * usum) := by omega
            _ = 2 * (M * A4 rq gq) := by rw [h16_u]
            _ = 2 * sumInt (2 ^ rq) (fun b => wht rq gq b ^ 4) := by
                unfold A4; rw [← hM_rq, ← sum_wht_fourth_eq_auto_sq]
            _ = sumInt (2 ^ rq) (fun b => 16 * (2 * (wht rq gq b / 2) ^ 4)) := h2.symm
            _ = 16 * sumInt (2 ^ rq) (fun b => 2 * (wht rq gq b / 2) ^ 4) := sumInt_mul_left _ _ _
        omega
      rw [hsum_w4, h2u, ← sumInt_sub]
      rcases hM32 with ⟨qM, hqM⟩
      rcases h2_wgq 0 (Nat.two_pow_pos rq) with ⟨w0, hw0⟩
      have hpt : ∀ b, b < 2 ^ rq →
          (wht rq SA b ^ 4 + wht rq SB b ^ 4) - 2 * (wht rq gq b / 2) ^ 4 =
          if b = 0 then (32 * M) * (128 * qM ^ 3 + 3 * qM * w0 ^ 2) else 0 := by
        intro b hb
        have hs := hsum_AB b hb; have hd' := hdiff_AB b hb
        rcases h2_wgq b hb with ⟨wb, hwb⟩
        have hdiv : wht rq gq b / 2 = wb := by rw [hwb]; omega
        rw [hdiv]
        by_cases hb0 : b = 0
        · subst hb0; simp only [↓reduceIte] at hs ⊢
          have hwb0 : wb = w0 := by omega
          have hSA0 : wht rq SA 0 = 16 * qM - w0 := by omega
          have hSB0 : wht rq SB 0 = 16 * qM + w0 := by omega
          rw [hwb0, hSA0, hSB0, hqM]; exact ring_dc_pow4 qM w0
        · simp only [hb0, ↓reduceIte] at hs ⊢
          have hSA_b : wht rq SA b = -wb := by omega
          have hSB_b : wht rq SB b = wb := by omega
          rw [hSA_b, hSB_b, ring_neg_pow4 wb]; omega
      rw [sumInt_congr hpt, sumInt_single (2 ^ rq) 0 (Nat.two_pow_pos rq)]
      exact ⟨128 * qM ^ 3 + 3 * qM * w0 ^ 2, rfl⟩
    exact ⟨hM_dvd_u, h32M⟩
  -- Instantiate `hSA_to_u` for `g00_fn k d` and `g01_fn k d`!
  have hAB0 : ∀ y, y < 2 ^ rq → SA0q y + SB0q y = 1 ∧ SB0q y - SA0q y = pack2D m (g00_fn k d) (emb y) := by
    intro y hy; have ⟨hu, hv⟩ := hemb_uv y hy
    have hi := (Jmode_diag_sq_eq_ind k d (emb y % H) (emb y / H) (by omega) hd hu hv).1
    dsimp only [SA0q, SB0q, fA0q, fB0q]; unfold pack2D; rw [show 2 ^ m = H from rfl]
    exact ⟨by dsimp only [fA, fB, d0]; omega, by dsimp only [fA, fB, d0]; exact hi.2.2⟩
  have hAB1 : ∀ y, y < 2 ^ rq → SA1q y + SB1q y = 1 ∧ SB1q y - SA1q y = pack2D m (g01_fn k d) (emb y) := by
    intro y hy; have ⟨hu, hv⟩ := hemb_uv y hy
    have hi := (Jmode_diag_sq_eq_ind k d (emb y % H) (emb y / H) (by omega) hd hu hv).2
    dsimp only [SA1q, SB1q, fA1q, fB1q]; unfold pack2D; rw [show 2 ^ m = H from rfl]
    exact ⟨by dsimp only [fA, fB, d0]; omega, by dsimp only [fA, fB, d0]; exact hi.2.2⟩
  have hg0_s := hg_sym (g00_fn k d) (fA 0)
    (fun u v hu hv => by have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).1; dsimp only [fA, d0]; omega)
    (hSA_sym 0 (by decide)).1 (hSA_sym 0 (by decide)).2.1 (hSA_sym 0 (by decide)).2.2
  have hg1_s := hg_sym (g01_fn k d) (fA 1)
    (fun u v hu hv => by have hi := (Jmode_diag_sq_eq_ind k d u v (by omega) hd hu hv).2; dsimp only [fA, d0]; omega)
    (hSA_sym 1 (by decide)).1 (hSA_sym 1 (by decide)).2.1 (hSA_sym 1 (by decide)).2.2
  have ⟨hM_u00, h32_0⟩ := hSA_to_u (g00_fn k d) SA0q SB0q hAB0 hg0_s.1 hg0_s.2.1 hg0_s.2.2
  have ⟨hM_u01, h32_1⟩ := hSA_to_u (g01_fn k d) SA1q SB1q hAB1 hg1_s.1 hg1_s.2.1 hg1_s.2.2
  -- Final assembly mod `8 * K = 64 * M`!
  have h4K_d : (4 * K) ∣ odd_sqdiff_sub k d d := (all_moments_div_4K k d d hk hd hd).1
  have h4K_dp : (4 * K) ∣ odd_sqdiff_sub k d' d' := (all_moments_div_4K k d' d' hk hd' hd').1
  have h8K_00 : (8 * K) ∣ odd_sqdiff_00 k := odd_sqdiff_00_div_8K k hk
  have hP00_01 := P00_P01_collapse_eq_odd_sqdiff_00 k hk
  dsimp only at hP00_01
  -- Combine:
  -- `odd_sqdiff_sub k d d + odd_sqdiff_sub k d' d'`
  --   `= 2 * M * (A4(fA0q)+A4(fB0q)+A4(fA1q)+A4(fB1q)+A4(P00q*fB0q)+A4(P00q*fA0q)+A4(P01q*fA1q)+A4(P01q*fB1q)) - 16*M^2 + 16*M`
  --   `≡ 2 * M * (A4(SA0q)+A4(SB0q)+A4(SA1q)+A4(SB1q)+A4(P00q*SA0q)+A4(P00q*SB0q)+A4(P01q*SA1q)+A4(P01q*SB1q)) - 16*M^2 + 16*M  (mod 64*M)`
  --   `= 2*(M*(A4(SA0q)+A4(SB0q)) + M*(A4(SA1q)+A4(SB1q)) - 4*M^2 + 4*M) + odd_sqdiff_00 k`
  --   `≡ 4*(u00_sum + u01_sum + 2*M)  (mod 64*M)`!
  have hsum_eq : odd_sqdiff_sub k d d + odd_sqdiff_sub k d' d' =
      2 * M * ((A4 rq fA0q + A4 rq (fun y => P00q y * fA0q y)) +
               (A4 rq fB0q + A4 rq (fun y => P00q y * fB0q y)) +
               (A4 rq fA1q + A4 rq (fun y => P01q y * fA1q y)) +
               (A4 rq fB1q + A4 rq (fun y => P01q y * fB1q y))) - 16 * M * M + 16 * M := by
    rw [hsum_d, hsum_dp, hA4_f 0 (by decide), hA4_f 1 (by decide), hA4_fp 0 (by decide), hA4_fp 1 (by decide),
        hfp_eq.1, hfp_eq.2.1, hfp_eq.2.2.1, hfp_eq.2.2.2]
    exact ring_pair_sum M _ _ _ _ _ _ _ _
  have hmod64M : (64 * M) ∣ (odd_sqdiff_sub k d d + odd_sqdiff_sub k d' d' - 4 * (u00_sum k d + u01_sum k d + 2 * M)) := by
    rcases hscA0 with ⟨c1, hc1⟩; rcases hscB0 with ⟨c2, hc2⟩
    rcases hscA1 with ⟨c3, hc3⟩; rcases hscB1 with ⟨c4, hc4⟩
    rcases h32_0 with ⟨d1, hd1'⟩; rcases h32_1 with ⟨d2, hd2'⟩
    rcases h8K_00 with ⟨d00, hd00⟩
    rcases hM32 with ⟨qM, hqM⟩
    have hSA_sum : 2 * M * ((A4 rq SA0q + A4 rq (fun y => P00q y * SA0q y)) +
                            (A4 rq SB0q + A4 rq (fun y => P00q y * SB0q y)) +
                            (A4 rq SA1q + A4 rq (fun y => P01q y * SA1q y)) +
                            (A4 rq SB1q + A4 rq (fun y => P01q y * SB1q y))) - 16 * M * M + 16 * M =
        2 * (M * (A4 rq SA0q + A4 rq SB0q) + M * (A4 rq SA1q + A4 rq SB1q)) + odd_sqdiff_00 k - 8 * M * M + 8 * M := by
      have hP : 2 * (M * (A4 rq (fun y => P00q y * SA0q y) + A4 rq (fun y => P00q y * SB0q y)) +
                     M * (A4 rq (fun y => P01q y * SA1q y) + A4 rq (fun y => P01q y * SB1q y)) - 4 * M * M + 4 * M) =
          odd_sqdiff_00 k := by
        rw [hP00_collapse, hP01_collapse]; exact hP00_01
      exact ring_pair_SA M _ _ _ _ _ _ _ _ _ hP
    have hdiff_sc : odd_sqdiff_sub k d d + odd_sqdiff_sub k d' d' =
        2 * (M * (A4 rq SA0q + A4 rq SB0q) + M * (A4 rq SA1q + A4 rq SB1q)) + odd_sqdiff_00 k - 8 * M * M + 8 * M -
        64 * M * (c1 + c2 + c3 + c4) := by
      rw [hsum_eq, ← hSA_sum]
      exact ring_pair_diff M _ _ _ _ _ _ _ _ c1 c2 c3 c4 hc1 hc2 hc3 hc4
    refine ⟨d1 + d2 + d00 - 4 * qM - (c1 + c2 + c3 + c4), ?_⟩
    have h8Msq : 8 * M * M = 64 * M * (4 * qM) := by
      conv => lhs; arg 2; rw [hqM]
      exact ring_8_32 M qM
    have h8Kd : odd_sqdiff_00 k = 64 * M * d00 := by
      rw [hd00, hK8M]; exact ring_8_8 M d00
    have hu0 : M * (A4 rq SA0q + A4 rq SB0q) = 2 * u00_sum k d + 32 * M * d1 := by
      unfold u00_sum; dsimp only [m, H] at hd1' ⊢; omega
    have hu1 : M * (A4 rq SA1q + A4 rq SB1q) = 2 * u01_sum k d + 32 * M * d2 := by
      unfold u01_sum; dsimp only [m, H] at hd2' ⊢; omega
    rw [hdiff_sc, hu0, hu1, h8Kd, h8Msq]
    exact ring_pair_final M _ _ d1 d2 d00 qM c1 c2 c3 c4
  -- Extract divisibility by 8 and exact mod-2 congruence!
  rcases hM_u00 with ⟨v0, hv0⟩
  rcases hM_u01 with ⟨v1, hv1⟩
  have hv0' : u00_sum k d = M * v0 := hv0
  have hv1' : u01_sum k d = M * v1 := hv1
  rcases h4K_d with ⟨qd, hqd⟩
  rcases h4K_dp with ⟨qdp, hqdp⟩
  rcases hmod64M with ⟨q64, hq64⟩
  have hv0_eq : u00_val k d = v0 := by unfold u00_val; rw [hv0']; exact Int.mul_ediv_cancel_left v0 (by omega)
  have hv1_eq : u01_val k d = v1 := by unfold u01_val; rw [hv1']; exact Int.mul_ediv_cancel_left v1 (by omega)
  have hqd_eq : odd_sqdiff_sub k d d / (4 * K) = qd := by rw [hqd]; exact Int.mul_ediv_cancel_left qd (by omega)
  have hqdp_eq : odd_sqdiff_sub k d' d' / (4 * K) = qdp := by rw [hqdp]; exact Int.mul_ediv_cancel_left qdp (by omega)
  have hrel : 4 * M * (8 * (qd + qdp) - (v0 + v1 + 2)) = 4 * M * (16 * q64) := by
    have : 4 * K * qd + 4 * K * qdp - 4 * (M * v0 + M * v1 + 2 * M) = 64 * M * q64 := by
      rw [← hqd, ← hqdp, ← hv0', ← hv1']; exact hq64
    rw [hK8M] at this; exact ring_pair_rel M qd qdp v0 v1 q64 this
  have hcancel : 8 * (qd + qdp) - (v0 + v1 + 2) = 16 * q64 :=
    Int.eq_of_mul_eq_mul_left (by omega : 4 * M ≠ 0) hrel
  refine ⟨⟨v0, hv0'⟩, ⟨v1, hv1'⟩, ⟨qd + qdp - 2 * q64, by rw [hv0_eq, hv1_eq]; omega⟩, ?_⟩
  rw [hqd_eq, hqdp_eq, hv0_eq, hv1_eq]
  have hdiv8 : (v0 + v1 + 2) / 8 = qd + qdp - 2 * q64 := by omega
  rw [hdiv8]; omega

-- ============================================================================
-- SECTION 3: MIDDLE SHIFT `d = Q2 = 2^(k-4)` (`d' = Q2 - 1`): `uns2(Q2) = 0`
-- ============================================================================

private theorem ring_1_32 (a b : Int) : a * (32 * b) = 2 * (a * (16 * b)) := by grind

/-- Exact `multBit (k - 2)` shift under `(u, v) ↦ (u ^^^ Q2, v ^^^ Q2)` via `thm_G_L3c_mid_dM2` (`k ≥ 7`)! -/
theorem multBit_xor_Q2_Q2 (k u v : Nat) (hk : k ≥ 7)
    (hu : u < 2 ^ (k - 3)) (hv : v < 2 ^ (k - 3)) :
    let Q2 := 2 ^ (k - 4)
    (multBit (k - 2) u v + multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2)) % 2 =
      (1 + u % 2 + v % 2 + bit (k - 4) u + bit (k - 4) v) % 2 := by
  dsimp only
  have hP := P_val_xor_HH (k - 1) u v (by omega) (by simpa [show k - 1 - 2 = k - 3 by omega] using hu)
    (by simpa [show k - 1 - 2 = k - 3 by omega] using hv)
  have hkm4 : k - 1 - 3 = k - 4 := by omega
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  dsimp only at hP; rw [hkm4] at hP
  have hmod4 : P_val (k - 1) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) % 4 =
      (P_val (k - 1) u v % 4 +
        (if bit (k - 4) u == 0 then 1 + 2 * (v % 2) else 4 - (1 + 2 * (v % 2))) +
        (if bit (k - 4) v == 0 then 1 + 2 * (u % 2) else 4 - (1 + 2 * (u % 2)))) % 4 := by
    have h48 : ∀ n, n % 4 = n % 8 % 4 := fun n => by omega
    rw [h48, hP]
    have hx : bit (k - 4) u = 0 ∨ bit (k - 4) u = 1 := by have := Nat.mod_lt (u / 2 ^ (k - 4)) (by decide : 0 < 2); unfold bit; omega
    have hy : bit (k - 4) v = 0 ∨ bit (k - 4) v = 1 := by have := Nat.mod_lt (v / 2 ^ (k - 4)) (by decide : 0 < 2); unfold bit; omega
    rcases hx with hx' | hx' <;> rcases hy with hy' | hy' <;> simp [hx', hy'] <;> omega
  have hm0 : multBit (k - 2) u v = (P_val (k - 1) u v % 4 / 2) % 2 := by
    have := P_val_div2_mod2 (k - 1) u v (by omega); rw [hkm2] at this; rw [← this]; omega
  have hm1 : multBit (k - 2) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) =
      (P_val (k - 1) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) % 4 / 2) % 2 := by
    have := P_val_div2_mod2 (k - 1) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) (by omega)
    rw [hkm2] at this; rw [← this]; omega
  have hL3c := thm_G_L3c_mid_dM2 (u % 2) (v % 2) (bit (k - 4) u) (bit (k - 4) v) (P_val (k - 1) u v % 4)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold check_L3c_state at hL3c; dsimp only at hL3c
  have hEq := beq_iff_eq.mp hL3c
  rw [hm0, hm1, hmod4]; exact hEq

/-- Shared `G_8` invariance of `g00_fn k Q2` under `(H-1, 0), (0, H-1), (Q2, Q2)` (ZERO `omega` on `Jmode`!). -/
private theorem g00_Q2_sym (k : Nat) (hk : k ≥ 7) :
    let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
    (∀ u v, u < H → v < H → g00_fn k Q2 (u ^^^ (H - 1)) v = 1 * g00_fn k Q2 u v) ∧
    (∀ u v, u < H → v < H → g00_fn k Q2 u (v ^^^ (H - 1)) = 1 * g00_fn k Q2 u v) ∧
    (∀ u v, u < H → v < H → g00_fn k Q2 (u ^^^ Q2) (v ^^^ Q2) = 1 * g00_fn k Q2 u v) := by
  dsimp only
  let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2_ev : Q2 % 2 = 0 := by
    have hQ2Q1 : Q2 = 2 * 2 ^ (k - 5) := by
      show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
      conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
    omega
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (k - 4)
  have hQ2lt : Q2 < H := by omega
  have hHm1_lt : H - 1 < H := by omega
  have ⟨_, hJv⟩ := family3_Jdom_props k Q2 Q2 (by omega) hQ2lt hQ2lt rfl
  dsimp only at hJv
  refine ⟨fun u v hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_⟩
  · have hu' : u ^^^ (H - 1) < H := xor_lt_two_pow hu hHm1_lt
    have hi := (Jmode_diag_sq_eq_ind k Q2 u v (by omega) hQ2lt hu hv).1
    have hi' := (Jmode_diag_sq_eq_ind k Q2 (u ^^^ (H - 1)) v (by omega) hQ2lt hu' hv).1
    have hJ1 := hJv 0 0 0 (by decide) (by decide) (by decide) u v hu hv
    have hJ2 := hJv 0 0 0 (by decide) (by decide) (by decide) (u ^^^ (H - 1)) v hu' hv
    simp only [↓reduceIte] at hJ1 hJ2
    have hs := Jmode_symm_ubar k Q2 Q2 0 (1 - Q2 % 2) 0 0 u v (by omega) hQ2lt hu (by omega)
    have hsq := j_sq_eq_of_sign _ _ _ (signBit_cases _) hJ2 hJ1 hs
    rw [hi'.1, hi.1] at hsq
    rw [← hi'.2.2, ← hi.2.2, hi'.2.1, hi.2.1, hi'.1, hi.1]; omega
  · have hv' : v ^^^ (H - 1) < H := xor_lt_two_pow hv hHm1_lt
    have hi := (Jmode_diag_sq_eq_ind k Q2 u v (by omega) hQ2lt hu hv).1
    have hi' := (Jmode_diag_sq_eq_ind k Q2 u (v ^^^ (H - 1)) (by omega) hQ2lt hu hv').1
    have hJ1 := hJv 0 0 0 (by decide) (by decide) (by decide) u v hu hv
    have hJ2 := hJv 0 0 0 (by decide) (by decide) (by decide) u (v ^^^ (H - 1)) hu hv'
    simp only [↓reduceIte] at hJ1 hJ2
    have hs := Jmode_symm_vbar k Q2 Q2 0 (1 - Q2 % 2) 0 0 u v (by omega) hQ2lt hv (by omega)
    have hsq := j_sq_eq_of_sign _ _ _ (signBit_cases _) hJ2 hJ1 hs
    rw [hi'.1, hi.1] at hsq
    rw [← hi'.2.2, ← hi.2.2, hi'.2.1, hi.2.1, hi'.1, hi.1]; omega
  · rw [Int.one_mul]; unfold g00_fn ind00_bit
    rw [hQ2_ev, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
        xor_cancel_right, xor_cancel_right, Nat.add_comm]

/-- Helper: `16 ∣ wht2D (k - 3) (g00_fn k Q2) a b` for all `a, b < H` (from `G_8` + `2 ∣ wht_q`). -/
private theorem wht2D_g00_Q2_div16 (k a b : Nat) (hk : k ≥ 7)
    (ha : a < 2 ^ (k - 3)) (hb : b < 2 ^ (k - 3)) :
    (16 : Int) ∣ wht2D (k - 3) (g00_fn k (2 ^ (k - 4))) a b := by
  let m := k - 3; let H := 2 ^ m; let Q2 := 2 ^ (k - 4)
  have hm4 : m ≥ 4 := by omega
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - 4)
  have hQ2lt : Q2 < H := by omega
  have hHm1_lt : H - 1 < H := by omega
  have hg_sym := g00_Q2_sym k hk
  dsimp only at hg_sym
  let s1 : Nat := H - 1; let s2 : Nat := H * (H - 1); let s3 : Nat := Q2 + H * Q2
  have hK' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hG8p := G8_shifts_props m Q2 (by omega) (by omega) (by omega)
  dsimp only at hG8p
  have hpack_lt : ∀ x, x < 2 ^ (2 * m) → x % H < H ∧ x / H < H := fun x hx => by
    refine ⟨Nat.mod_lt _ hHpos, ?_⟩; rw [hK'] at hx; exact Nat.div_lt_of_lt_mul hx
  rcases wht_three_symm_reduce (2 * m) s1 s2 s3 (by omega) hG8p.1 hG8p.2.1 hG8p.2.2.1
      hG8p.2.2.2.1 hG8p.2.2.2.2.1 hG8p.2.2.2.2.2
      1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (pack2D m (g00_fn k Q2))
      (fun x hx => by
        have ⟨hu', hv'⟩ := hpack_lt x hx; unfold pack2D
        have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
        have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H) := by
          conv => lhs; rw [hx_eq]
          have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := H - 1) (b2 := 0) hu' hHm1_lt
          simpa [s1, H] using this
        rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu' hHm1_lt),
            add_mul_pow_div (xor_lt_two_pow hu' hHm1_lt)]; exact hg_sym.1 _ _ hu' hv')
      (fun x hx => by
        have ⟨hu', hv'⟩ := hpack_lt x hx; unfold pack2D
        have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
        have hxor : x ^^^ s2 = x % H + H * (x / H ^^^ (H - 1)) := by
          conv => lhs; rw [hx_eq]
          have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := 0) (b2 := H - 1) hu' hHpos
          simpa [s2, H] using this
        rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod hu', add_mul_pow_div hu']; exact hg_sym.2.1 _ _ hu' hv')
      (fun x hx => by
        have ⟨hu', hv'⟩ := hpack_lt x hx; unfold pack2D
        have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
        have hxor : x ^^^ s3 = (x % H ^^^ Q2) + H * (x / H ^^^ Q2) := by
          conv => lhs; rw [hx_eq]
          have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := Q2) (b2 := Q2) hu' hQ2lt
          simpa [s3, H] using this
        rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu' hQ2lt),
            add_mul_pow_div (xor_lt_two_pow hu' hQ2lt)]; exact hg_sym.2.2 _ _ hu' hv')
    with ⟨fq, hfq_v, _, _, hpt_w⟩
  have ha' : a < H := ha
  have hb' : b < H := hb
  have hlt_ab : a + H * b < 2 ^ (2 * m) := by
    rw [hK']; have hle : H * (b + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  rw [wht2D_eq_wht m (g00_fn k Q2) a b ha]
  have hp := hpt_w (a + H * b) hlt_ab
  by_cases hcond : chi (2 * m) (a + H * b) s1 = 1 ∧ chi (2 * m) (a + H * b) s2 = 1 ∧ chi (2 * m) (a + H * b) s3 = 1
  · simp only [hcond, and_self, ↓reduceIte] at hp
    rcases hp with ⟨b', _, hwb⟩; rw [hwb]
    have h2_fq : (2 : Int) ∣ wht (2 * m - 3) fq b' := by
      have hd' := two_dvd_wht_sub_wht0 (2 * m - 3) fq b'
      have h2_0 : (2 : Int) ∣ wht (2 * m - 3) fq 0 := by
        unfold wht
        have h1' : (2 : Int) ∣ (sumInt (2 ^ (2 * m - 3)) (fun y => fq y * chi (2 * m - 3) 0 y) -
            sumInt (2 ^ (2 * m - 3)) (fun _ => (1 : Int))) := by
          rw [← sumInt_sub]; apply sumInt_dvd_pt; intro y hy
          rw [chi_zero_left, Int.mul_one]
          rcases hfq_v y hy with ⟨x, _, hfx⟩; rw [hfx]; unfold pack2D g00_fn
          rcases signBit_cases _ with h | h <;> rw [h] <;> decide
        have h2' : (2 : Int) ∣ sumInt (2 ^ (2 * m - 3)) (fun _ => (1 : Int)) := by
          rw [sumInt_const]
          refine ⟨(2 : Int) ^ (2 * m - 4), ?_⟩
          have hsub : 2 * m - 3 = 1 + (2 * m - 4) := by omega
          push_cast; rw [Int.mul_one]; conv => lhs; rw [hsub, Int.pow_add]
          rw [show (2 : Int) ^ 1 = 2 by rfl]
        rcases h1' with ⟨u1, hu1⟩; rcases h2' with ⟨u2, hu2⟩; exact ⟨u1 + u2, by omega⟩
      rcases hd' with ⟨u1, hu1⟩; rcases h2_0 with ⟨u2, hu2⟩; exact ⟨u1 + u2, by omega⟩
    rcases h2_fq with ⟨q, hq⟩; exact ⟨q, by rw [hq]; omega⟩
  · simp only [hcond, ↓reduceIte] at hp; rw [hp]; exact ⟨0, rfl⟩

/-- Helper: `u00_val k Q2 % 8 = 7` via `b_sq_odd_all` + `pm1_wht_odd_star`! -/
private theorem u00_mid_mod8 (k : Nat) (hk : k ≥ 7) :
    u00_val k (2 ^ (k - 4)) % 8 = 7 := by
  let m := k - 3; let H := 2 ^ m; let Q2 := 2 ^ (k - 4); let Q1 := 2 ^ (k - 5)
  let M : Int := (2 : Int) ^ (2 * k - 9); let rq := 2 * m - 3
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2Q1 : Q2 = 2 * Q1 := by
    show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ1ge4 : Q1 ≥ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k - 5)
  have hQ2lt : Q2 < H := by omega
  have hHm1_lt : H - 1 < H := by omega
  have hM_pow : (2 : Int) ^ rq = M := by dsimp only [M, rq, m]; congr 1; omega
  have hM32 : (32 : Int) ∣ M := by
    refine ⟨(2 : Int) ^ (2 * k - 14), ?_⟩
    dsimp only [M]; have h32 : (32 : Int) = 2 ^ 5 := rfl; rw [h32, ← Int.pow_add]; congr 1; omega
  have hMpos : 0 < M := by dsimp only [M]; have := Nat.two_pow_pos (2 * k - 9); exact_mod_cast this
  -- Step 1: `g00_fn k Q2` is `G_8`-invariant for `s1 = (H-1,0), s2 = (0,H-1), s3 = (Q2, Q2)`.
  have hg_sym := g00_Q2_sym k hk
  dsimp only at hg_sym
  -- Step 2: Prove `(sumInt H (fun u => sumInt H (fun v => (ind00_bit k Q2 u v : Int))) / 8) % 2 = 1`!
  have hQ2_ev : Q2 % 2 = 0 := by rw [hQ2Q1]; omega
  have hcnt_odd : (sumInt H (fun u => sumInt H (fun v => (ind00_bit k Q2 u v : Int))) / 8) % 2 = 1 := by
    have hind_s : ∀ u v, u < H → v < H →
        ind00_bit k Q2 u v = (th00_bit k u v + th00_bit k (u ^^^ Q2) (v ^^^ Q2)) % 2 := by
      intro u v _ _; unfold ind00_bit; rw [hQ2_ev, Nat.zero_mul, Nat.add_zero]
    have hth_sym : ∀ u v, th00_bit k v u = th00_bit k u v := by
      intro u v; unfold th00_bit
      rw [multBit_symm (k - 2) v u, multBit_symm (k - 1) v u, show 1 + v % 2 + u % 2 = 1 + u % 2 + v % 2 by omega]
    have hind_sym : ∀ u v, u < H → v < H → ind00_bit k Q2 v u = ind00_bit k Q2 u v := by
      intro u v hu hv; rw [hind_s v u hv hu, hind_s u v hu hv, hth_sym u v, hth_sym (u ^^^ Q2) (v ^^^ Q2)]
    have hind_u : ∀ u v, u < H → v < H → ind00_bit k Q2 (u ^^^ (H - 1)) v = ind00_bit k Q2 u v := by
      intro u v hu hv; have h := hg_sym.1 u v hu hv
      rw [Int.one_mul] at h; unfold g00_fn signBit at h
      change (if ind00_bit k Q2 (u ^^^ (H - 1)) v % 2 = 0 then (1 : Int) else -1) =
             (if ind00_bit k Q2 u v % 2 = 0 then (1 : Int) else -1) at h
      have h1 : ind00_bit k Q2 (u ^^^ (H - 1)) v < 2 := Nat.mod_lt _ (by decide)
      have h2 : ind00_bit k Q2 u v < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : ind00_bit k Q2 (u ^^^ (H - 1)) v = 0 ∨ ind00_bit k Q2 (u ^^^ (H - 1)) v = 1) with a | a <;>
      rcases (by omega : ind00_bit k Q2 u v = 0 ∨ ind00_bit k Q2 u v = 1) with b | b <;> simp [a, b] at h ⊢
    have hind_v : ∀ u v, u < H → v < H → ind00_bit k Q2 u (v ^^^ (H - 1)) = ind00_bit k Q2 u v := by
      intro u v hu hv; rw [← hind_sym _ _ hu (xor_lt_two_pow hv hHm1_lt), hind_u v u hv hu, hind_sym u v hu hv]
    have hind_q2 : ∀ u v, u < H → v < H → ind00_bit k Q2 (u ^^^ Q2) (v ^^^ Q2) = ind00_bit k Q2 u v := by
      intro u v hu hv; have h := hg_sym.2.2 u v hu hv
      rw [Int.one_mul] at h; unfold g00_fn signBit at h
      change (if ind00_bit k Q2 (u ^^^ Q2) (v ^^^ Q2) % 2 = 0 then (1 : Int) else -1) =
             (if ind00_bit k Q2 u v % 2 = 0 then (1 : Int) else -1) at h
      have h1 : ind00_bit k Q2 (u ^^^ Q2) (v ^^^ Q2) < 2 := Nat.mod_lt _ (by decide)
      have h2 : ind00_bit k Q2 u v < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : ind00_bit k Q2 (u ^^^ Q2) (v ^^^ Q2) = 0 ∨ ind00_bit k Q2 (u ^^^ Q2) (v ^^^ Q2) = 1) with a | a <;>
      rcases (by omega : ind00_bit k Q2 u v = 0 ∨ ind00_bit k Q2 u v = 1) with b | b <;> simp [a, b] at h ⊢
    have hfold4 : sumInt H (fun u => sumInt H (fun v => (ind00_bit k Q2 u v : Int))) =
        4 * sumInt Q2 (fun u => sumInt Q2 (fun v => (ind00_bit k Q2 u v : Int))) := by
      have hhalf : ∀ g : Nat → Int, (∀ x, x < H → g (x ^^^ (H - 1)) = g x) →
          sumInt H g = 2 * sumInt Q2 g := by
        intro g hg; rw [hH2Q, sumInt_double]
        have h1 : sumInt Q2 (fun i => g (Q2 + i)) = sumInt Q2 (fun i => g (Q2 - 1 - i)) := by
          apply sumInt_congr; intro i hi
          have hsub : (Q2 - 1 - i) ^^^ (H - 1) = Q2 + i := by rw [xor_pow_sub_one_eq_sub (by omega : Q2 - 1 - i < H)]; omega
          rw [← hsub, hg _ (by omega)]
        have h2 : sumInt Q2 (fun i => g (Q2 - 1 - i)) = sumInt Q2 g :=
          (sumInt_bij' (n := Q2) (fun i => Q2 - 1 - i) (fun i => Q2 - 1 - i)
            (fun i hi => by omega) (fun i hi => by omega)
            (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
        rw [sumInt_add, h1, h2]; omega
      rw [hhalf (fun u => sumInt H (fun v => (ind00_bit k Q2 u v : Int)))
            (fun u hu => sumInt_congr (fun v hv => congrArg (fun n : Nat => (n : Int)) (hind_u u v hu hv)))]
      rw [sumInt_congr (fun u hu => hhalf (fun v => (ind00_bit k Q2 u v : Int))
            (fun v hv => congrArg (fun n : Nat => (n : Int)) (hind_v u v (by omega) hv))), sumInt_mul_left]; omega
    have htri : sumInt Q2 (fun u => sumInt Q2 (fun v => (ind00_bit k Q2 u v : Int))) =
        sumInt Q2 (fun u => (ind00_bit k Q2 u u : Int)) +
        2 * sumInt Q2 (fun u => sumInt Q2 (fun v => if u < v then (ind00_bit k Q2 u v : Int) else 0)) := by
      have hdiag : sumInt Q2 (fun u => (ind00_bit k Q2 u u : Int)) =
          sumInt Q2 (fun u => sumInt Q2 (fun v => if u = v then (ind00_bit k Q2 u v : Int) else 0)) := by
        apply sumInt_congr; intro u hu; rw [← sumInt_single Q2 u hu (ind00_bit k Q2 u u : Int)]
        apply sumInt_congr; intro v _; by_cases h : v = u; subst h; simp; have hne : u ≠ v := Ne.symm h; simp [h, hne]
      have hlow : sumInt Q2 (fun u => sumInt Q2 (fun v => if v < u then (ind00_bit k Q2 u v : Int) else 0)) =
          sumInt Q2 (fun u => sumInt Q2 (fun v => if u < v then (ind00_bit k Q2 u v : Int) else 0)) := by
        rw [sumInt_swap]; apply sumInt_congr; intro u hu; apply sumInt_congr; intro v hv
        rw [hind_sym v u (by omega) (by omega)]
      have htot : sumInt Q2 (fun u => sumInt Q2 (fun v => (ind00_bit k Q2 u v : Int))) =
          sumInt Q2 (fun u => sumInt Q2 (fun v => if u = v then (ind00_bit k Q2 u v : Int) else 0)) +
          sumInt Q2 (fun u => sumInt Q2 (fun v => if u < v then (ind00_bit k Q2 u v : Int) else 0)) +
          sumInt Q2 (fun u => sumInt Q2 (fun v => if v < u then (ind00_bit k Q2 u v : Int) else 0)) := by
        rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro u _
        rw [← sumInt_add, ← sumInt_add]; apply sumInt_congr; intro v _
        by_cases h1 : u = v; subst h1; simp
        · by_cases h2 : u < v
          · have : ¬ (v < u) := by omega
            simp [h1, h2, this]
          · have : v < u := by omega
            simp [h1, h2, this]
      rw [htot, ← hdiag, hlow]; omega
    have hind_Q2m1 : ∀ u v, u < Q2 → v < Q2 → ind00_bit k Q2 (Q2 - 1 - u) (Q2 - 1 - v) = ind00_bit k Q2 u v := by
      intro u v hu hv
      have hu' : Q2 - 1 - u = (u ^^^ Q2) ^^^ (H - 1) := by
        rw [xor_pow_sub_one_eq_sub (xor_lt_two_pow (by omega : u < H) hQ2lt)]
        have hq : u ^^^ Q2 = u + Q2 := by
          have := xor_add_mul_pow (r := k - 4) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) hu (Nat.two_pow_pos _)
          simpa [Q2] using this
        rw [hq]; omega
      have hv' : Q2 - 1 - v = (v ^^^ Q2) ^^^ (H - 1) := by
        rw [xor_pow_sub_one_eq_sub (xor_lt_two_pow (by omega : v < H) hQ2lt)]
        have hq : v ^^^ Q2 = v + Q2 := by
          have := xor_add_mul_pow (r := k - 4) (a1 := v) (b1 := 0) (a2 := 0) (b2 := 1) hv (Nat.two_pow_pos _)
          simpa [Q2] using this
        rw [hq]; omega
      rw [hu', hv', hind_u _ _ (xor_lt_two_pow (by omega) hQ2lt) (xor_lt_two_pow (xor_lt_two_pow (by omega) hQ2lt) hHm1_lt),
          hind_v _ _ (xor_lt_two_pow (by omega) hQ2lt) (xor_lt_two_pow (by omega) hQ2lt),
          hind_q2 u v (by omega) (by omega)]
    have hoff_ev : (2 : Int) ∣ sumInt Q2 (fun u => sumInt Q2 (fun v => if u < v then (ind00_bit k Q2 u v : Int) else 0)) := by
      have hanti0 : ∀ u, u < Q2 → ind00_bit k Q2 u (Q2 - 1 - u) = 0 := by
        intro u hu
        have hv' : Q2 - 1 - u = (u ^^^ Q2) ^^^ (H - 1) := by
          rw [xor_pow_sub_one_eq_sub (xor_lt_two_pow (by omega : u < H) hQ2lt)]
          have hq : u ^^^ Q2 = u + Q2 := by
            have := xor_add_mul_pow (r := k - 4) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) hu (Nat.two_pow_pos _)
            simpa [Q2] using this
          rw [hq]; omega
        rw [hv', hind_v u (u ^^^ Q2) (by omega) (xor_lt_two_pow (by omega) hQ2lt),
            hind_s u (u ^^^ Q2) (by omega) (xor_lt_two_pow (by omega) hQ2lt),
            xor_cancel_right, hth_sym (u ^^^ Q2) u]; omega
      let g2 : Nat → Nat → Int := fun u v => if u < v then (ind00_bit k Q2 u v : Int) else 0
      have hpack : sumInt Q2 (fun u => sumInt Q2 (fun v => g2 u v)) =
          sumInt (2 ^ ((k - 4) + (k - 4))) (pack2D_ab (k - 4) g2) := (sumInt_pack2D_ab (k - 4) (k - 4) g2).symm
      rw [hpack]
      let σ : Nat → Nat := fun z => (Q2 - 1 - z / Q2) + Q2 * (Q2 - 1 - z % Q2)
      have hQ2sq : 2 ^ ((k - 4) + (k - 4)) = Q2 * Q2 := by rw [Nat.pow_add]
      have hlt_z : ∀ z, z < Q2 * Q2 → z % Q2 < Q2 ∧ z / Q2 < Q2 := fun z hz =>
        ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.div_lt_of_lt_mul hz⟩
      have hsub_lt : ∀ a b : Nat, 0 < a → a - 1 - b < a := fun a b ha => by omega
      have hQ2pos : 0 < Q2 := by omega
      have hσ_lt : ∀ z, z < 2 ^ ((k - 4) + (k - 4)) → σ z < 2 ^ ((k - 4) + (k - 4)) := by
        intro z hz; rw [hQ2sq] at hz ⊢; have ⟨hu, hv⟩ := hlt_z z hz; dsimp only [σ]
        have h1 : Q2 - 1 - z / Q2 < Q2 := hsub_lt Q2 (z / Q2) hQ2pos
        have h2 : Q2 - 1 - z % Q2 < Q2 := hsub_lt Q2 (z % Q2) hQ2pos
        have hle : Q2 * (Q2 - 1 - z % Q2 + 1) ≤ Q2 * Q2 := Nat.mul_le_mul_left Q2 (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      have hσ_inv : ∀ z, z < 2 ^ ((k - 4) + (k - 4)) → σ (σ z) = z := by
        intro z hz; rw [hQ2sq] at hz; have ⟨hu, hv⟩ := hlt_z z hz; dsimp only [σ]
        have h1lt : Q2 - 1 - z / Q2 < 2 ^ (k - 4) := hsub_lt Q2 (z / Q2) hQ2pos
        rw [add_mul_pow_mod (r := k - 4) h1lt, add_mul_pow_div (r := k - 4) h1lt]
        have h1 : Q2 - 1 - (Q2 - 1 - z % Q2) = z % Q2 := (fun a x (hx : x < a) => by omega) Q2 (z % Q2) hu
        have h2 : Q2 - 1 - (Q2 - 1 - z / Q2) = z / Q2 := (fun a x (hx : x < a) => by omega) Q2 (z / Q2) hv
        rw [h1, h2]; have := Nat.div_add_mod z Q2; omega
      have hσ_eq : ∀ z, z < 2 ^ ((k - 4) + (k - 4)) → pack2D_ab (k - 4) g2 (σ z) = pack2D_ab (k - 4) g2 z := by
        intro z hz; rw [hQ2sq] at hz; have ⟨hu, hv⟩ := hlt_z z hz; unfold pack2D_ab; dsimp only [σ, g2]
        have h1lt : Q2 - 1 - z / Q2 < 2 ^ (k - 4) := hsub_lt Q2 (z / Q2) hQ2pos
        have h2lt : Q2 - 1 - z % Q2 < Q2 := hsub_lt Q2 (z % Q2) hQ2pos
        rw [show 2 ^ (k - 4) = Q2 from rfl, add_mul_pow_mod (r := k - 4) h1lt,
            add_mul_pow_div (r := k - 4) h1lt]
        have hlt_iff : (Q2 - 1 - z / Q2 < Q2 - 1 - z % Q2) ↔ (z % Q2 < z / Q2) := by
          have : ∀ a x y : Nat, x < a → y < a → (a - 1 - y < a - 1 - x ↔ x < y) := fun a x y hx hy => by omega
          exact this Q2 (z % Q2) (z / Q2) hu hv
        by_cases h : z % Q2 < z / Q2
        · have h' := hlt_iff.mpr h; simp only [h, h', ↓reduceIte]
          rw [hind_sym _ _ (by omega) (by omega), hind_Q2m1 _ _ hu hv]
        · have h' : ¬ (Q2 - 1 - z / Q2 < Q2 - 1 - z % Q2) := fun h1 => h (hlt_iff.mp h1)
          simp [h, h']
      have h2 := sumInt_involution_mod2 _ σ (pack2D_ab (k - 4) g2) hσ_lt hσ_inv hσ_eq
      have hfix0 : sumInt (2 ^ ((k - 4) + (k - 4))) (fun z => if σ z = z then pack2D_ab (k - 4) g2 z else 0) = 0 := by
        have hpt : ∀ z, z < 2 ^ ((k - 4) + (k - 4)) → (if σ z = z then pack2D_ab (k - 4) g2 z else 0) = 0 := by
          intro z hz; by_cases hfx : σ z = z
          · simp only [hfx, ↓reduceIte]; rw [hQ2sq] at hz; have ⟨hu, hv⟩ := hlt_z z hz
            have hmod : (σ z) % Q2 = z % Q2 := by rw [hfx]
            have h1lt : Q2 - 1 - z / Q2 < 2 ^ (k - 4) := hsub_lt Q2 (z / Q2) hQ2pos
            dsimp only [σ] at hmod; rw [add_mul_pow_mod (r := k - 4) h1lt] at hmod
            have hv_eq : z / Q2 = Q2 - 1 - z % Q2 := by
              have : ∀ a x y : Nat, x < a → y < a → a - 1 - y = x → y = a - 1 - x := fun a x y hx hy h => by omega
              exact this Q2 (z % Q2) (z / Q2) hu hv hmod
            unfold pack2D_ab; dsimp only [g2]; rw [show 2 ^ (k - 4) = Q2 from rfl, hv_eq, hanti0 _ hu]; split <;> rfl
          · simp [hfx]
        rw [sumInt_congr hpt, sumInt_const]; omega
      rw [hfix0, Int.sub_zero] at h2; exact h2
    have hdiag_2 : sumInt Q2 (fun u => (ind00_bit k Q2 u u : Int)) =
        2 * sumInt Q1 (fun u => (ind00_bit k Q2 u u : Int)) := by
      conv => lhs; arg 1; rw [hQ2Q1]
      rw [sumInt_double]
      have h1 : sumInt Q1 (fun i => (ind00_bit k Q2 (Q1 + i) (Q1 + i) : Int)) =
          sumInt Q1 (fun i => (ind00_bit k Q2 (Q1 - 1 - i) (Q1 - 1 - i) : Int)) := by
        apply sumInt_congr; intro i hi
        have hsub : Q2 - 1 - (Q1 - 1 - i) = Q1 + i := by omega
        rw [← hsub, hind_Q2m1 _ _ (by omega) (by omega)]
      have h2 : sumInt Q1 (fun i => (ind00_bit k Q2 (Q1 - 1 - i) (Q1 - 1 - i) : Int)) =
          sumInt Q1 (fun i => (ind00_bit k Q2 i i : Int)) :=
        (sumInt_bij' (n := Q1) (f := fun i => (ind00_bit k Q2 i i : Int))
          (fun i => Q1 - 1 - i) (fun i => Q1 - 1 - i)
          (fun i hi => by omega) (fun i hi => by omega)
          (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
      rw [sumInt_add, h1, h2]; omega
    have hdiag_pt : ∀ u, u < Q1 → ind00_bit k Q2 u u = (1 + u % 2 + multBit (k - 2) u u) % 2 := by
      intro u hu
      rw [hind_s u u (by omega) (by omega)]
      unfold th00_bit
      have h1 : (1 + u % 2 + u % 2) % 2 = 1 := by omega
      have h2 : (1 + (u ^^^ Q2) % 2 + (u ^^^ Q2) % 2) % 2 = 1 := by omega
      rw [h1, h2, Nat.one_mul, Nat.one_mul]
      have hxq : u ^^^ Q2 = u + Q2 := by
        have := xor_add_mul_pow (r := k - 4) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) (by omega) (Nat.two_pow_pos _)
        simpa [Q2] using this
      rw [hxq]
      have hsq : (2 * (u + Q2) + 1) * (2 * (u + Q2) + 1) =
          (2 * u + 1) * (2 * u + 1) + 2 ^ (k - 2) * ((2 * u + 1) + 2 ^ (k - 4)) := by
        have h4Q : 4 * Q2 = 2 ^ (k - 2) := by
          show 4 * 2 ^ (k - 4) = 2 ^ (k - 2); have h : k - 2 = 2 + (k - 4) := by omega
          conv => rhs; rw [h, Nat.pow_add]
        exact ring_u_Q2_sq u Q2 (2 ^ (k - 2)) h4Q
      have hQ_eq : ((2 * (u + Q2) + 1) * (2 * (u + Q2) + 1)) / 2 ^ (k - 2) =
          ((2 * u + 1) * (2 * u + 1)) / 2 ^ (k - 2) + (2 * u + 1) + 2 ^ (k - 4) := by
        rw [hsq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]; omega
      have h4Q2 : 4 ∣ 2 ^ (k - 4) := by
        refine ⟨2 ^ (k - 6), ?_⟩
        have h : k - 4 = 2 + (k - 6) := by omega
        conv => lhs; rw [h, Nat.pow_add]
      have hm_k2 : multBit (k - 2) (u + Q2) (u + Q2) = (multBit (k - 2) u u + 1) % 2 := by
        unfold multBit bit; rw [hQ_eq]; rcases h4Q2 with ⟨q, hq⟩; rw [hq]; omega
      have hm_k1 : multBit (k - 1) (u + Q2) (u + Q2) =
          (multBit (k - 1) u u + u % 2 + multBit (k - 2) u u) % 2 := by
        unfold multBit bit
        have hdiv : ∀ n, n / 2 ^ (k - 1) = (n / 2 ^ (k - 2)) / 2 := fun n => by
          have : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
            have h : k - 1 = (k - 2) + 1 := by omega
            conv => lhs; rw [h, Nat.pow_succ]
          rw [this, Nat.div_div_eq_div_mul]
        rw [hdiv, hdiv, hQ_eq]; rcases h4Q2 with ⟨q, hq⟩; rw [hq]; omega
      rw [hm_k2, hm_k1]; omega
    have hdiag_odd : sumInt Q1 (fun u => (ind00_bit k Q2 u u : Int)) % 2 = 1 := by
      have hmod2 : sumInt Q1 (fun u => (ind00_bit k Q2 u u : Int)) % 2 =
          sumInt Q1 (fun u => (1 : Int) + (u % 2 : Nat) + (multBit (k - 2) u u : Int)) % 2 := by
        rw [int_sum_mod_dsq 2 Q1]; symm; rw [int_sum_mod_dsq 2 Q1]; congr 1
        apply sumInt_congr; intro u hu; rw [hdiag_pt u hu]; omega
      rw [hmod2, sumInt_add, sumInt_add, sumInt_const]
      have hQ1_4 : 4 ∣ Q1 := by
        refine ⟨2 ^ (k - 7), ?_⟩
        show 2 ^ (k - 5) = 4 * 2 ^ (k - 7); have h : k - 5 = 2 + (k - 7) := by omega
        conv => lhs; rw [h, Nat.pow_add]
      have hu2_ev : (2 : Int) ∣ sumInt Q1 (fun u => ((u % 2 : Nat) : Int)) := by
        have h1 : ∀ n : Nat, sumInt (2 * n) (fun u => ((u % 2 : Nat) : Int)) = (n : Int) := by
          intro n; induction n with
          | zero => rfl
          | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sumInt_succ, sumInt_succ, ih]
            have h0 : (2 * m) % 2 = 0 := by omega
            have h1' : (2 * m + 1) % 2 = 1 := by omega
            rw [h0, h1']; omega
        rcases hQ1_4 with ⟨q, hq⟩
        rw [show Q1 = 2 * (2 * q) by omega, h1 (2 * q)]; exact ⟨q, by omega⟩
      have hbsq : sumInt Q1 (fun u => (multBit (k - 2) u u : Int)) % 2 = 1 := by
        have hodd := b_sq_odd_all (k - 1) (by omega)
        unfold b_sq at hodd
        have hnat : sumInt Q1 (fun u => (multBit (k - 2) u u : Int)) =
            (sumNat (2 ^ (k - 1 - 4)) (fun i => bit (k - 1 - 1) ((2 * i + 1) * (2 * i + 1))) : Int) := by
          have hk14 : k - 1 - 4 = k - 5 := by omega
          have hk11 : k - 1 - 1 = k - 2 := by omega
          rw [hk14, hk11]; dsimp only [Q1]
          induction (2 ^ (k - 5)) with
          | zero => rfl
          | succ n ih => simp only [sumInt, sumNat]; rw [ih]; unfold multBit; push_cast; rfl
        rw [hnat]; omega
      have hQ1_ev : (Q1 : Int) % 2 = 0 := by rcases hQ1_4 with ⟨q1, hq1⟩; rw [hq1]; omega
      rcases hu2_ev with ⟨q2, hq2⟩; rw [hq2]; omega
    rw [hfold4, htri, hdiag_2]
    rcases hoff_ev with ⟨qo, hqo⟩; rw [hqo]
    have hdiv8 : (4 * (2 * sumInt Q1 (fun u => (ind00_bit k Q2 u u : Int)) + 2 * (2 * qo))) / 8 =
        sumInt Q1 (fun u => (ind00_bit k Q2 u u : Int)) + 2 * qo := by omega
    rw [hdiv8]; omega
  -- Step 3: Apply `wht_three_symm_transversal` + `pm1_wht_odd_star` → `8 ∣ (u00_val k Q2 + 1)`!
  let s1 : Nat := H - 1; let s2 : Nat := H * (H - 1); let s3 : Nat := Q2 + H * Q2
  have hK' : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have hG8p := G8_shifts_props m Q2 (by omega) (by omega) (by omega)
  dsimp only at hG8p
  have hpack_lt : ∀ x, x < 2 ^ (2 * m) → x % H < H ∧ x / H < H := fun x hx => by
    refine ⟨Nat.mod_lt _ hHpos, ?_⟩; rw [hK'] at hx; exact Nat.div_lt_of_lt_mul hx
  have hf_sym : (∀ x, x < 2 ^ (2 * m) → pack2D m (g00_fn k Q2) (x ^^^ s1) = 1 * pack2D m (g00_fn k Q2) x) ∧
      (∀ x, x < 2 ^ (2 * m) → pack2D m (g00_fn k Q2) (x ^^^ s2) = 1 * pack2D m (g00_fn k Q2) x) ∧
      (∀ x, x < 2 ^ (2 * m) → pack2D m (g00_fn k Q2) (x ^^^ s3) = 1 * pack2D m (g00_fn k Q2) x) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s1 = (x % H ^^^ (H - 1)) + H * (x / H) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := H - 1) (b2 := 0) hu hHm1_lt
        simpa [s1, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hHm1_lt),
          add_mul_pow_div (xor_lt_two_pow hu hHm1_lt)]; exact hg_sym.1 _ _ hu hv
    · have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s2 = x % H + H * (x / H ^^^ (H - 1)) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := 0) (b2 := H - 1) hu hHpos
        simpa [s2, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod hu, add_mul_pow_div hu]; exact hg_sym.2.1 _ _ hu hv
    · have ⟨hu, hv⟩ := hpack_lt x hx; unfold pack2D
      have hx_eq : x = x % H + H * (x / H) := by have := Nat.div_add_mod x H; omega
      have hxor : x ^^^ s3 = (x % H ^^^ Q2) + H * (x / H ^^^ Q2) := by
        conv => lhs; rw [hx_eq]
        have := xor_add_mul_pow (r := m) (a1 := x % H) (b1 := x / H) (a2 := Q2) (b2 := Q2) hu hQ2lt
        simpa [s3, H] using this
      rw [hxor, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hQ2lt),
          add_mul_pow_div (xor_lt_two_pow hu hQ2lt)]; exact hg_sym.2.2 _ _ hu hv
  rcases wht_three_symm_transversal (2 * m) s1 s2 s3 (by omega) hG8p.1 hG8p.2.1 hG8p.2.2.1 hG8p.2.2.2.1 hG8p.2.2.2.2.1 hG8p.2.2.2.2.2 with
    ⟨emb, hemb, hspec⟩
  have hsp := hspec 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (pack2D m (g00_fn k Q2)) hf_sym.1 hf_sym.2.1 hf_sym.2.2
  let fq : Nat → Int := fun y => pack2D m (g00_fn k Q2) (emb y)
  have hfq_pm1 : ∀ y, y < 2 ^ rq → fq y = 1 ∨ fq y = -1 := fun y _ => by
    dsimp only [fq]; unfold pack2D g00_fn; exact signBit_cases _
  have hneg_odd : sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0) % 2 = 1 := by
    have hsp_ind := hspec 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (fun x => if pack2D m (g00_fn k Q2) x = -1 then (1 : Int) else 0)
      (fun x hx => by rw [hf_sym.1 x hx]; simp)
      (fun x hx => by rw [hf_sym.2.1 x hx]; simp)
      (fun x hx => by rw [hf_sym.2.2 x hx]; simp)
    have hsq := hsp_ind.1
    have hL : sumInt (2 ^ (2 * m)) (fun x => (if pack2D m (g00_fn k Q2) x = -1 then (1 : Int) else 0) *
          (if pack2D m (g00_fn k Q2) x = -1 then (1 : Int) else 0)) =
        sumInt H (fun u => sumInt H (fun v => (ind00_bit k Q2 u v : Int))) := by
      conv => lhs; rw [hK', sumInt_mul_split H H, sumInt_swap]
      apply sumInt_congr; intro u hu; apply sumInt_congr; intro v hv
      unfold pack2D g00_fn signBit
      rw [show 2 ^ m = H from rfl, add_mul_pow_mod hu, add_mul_pow_div hu]
      have hlt : ind00_bit k Q2 u v < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : ind00_bit k Q2 u v = 0 ∨ ind00_bit k Q2 u v = 1) with h | h <;> simp [h]
    have hR : sumInt (2 ^ rq) (fun y => (if fq y = -1 then (1 : Int) else 0) * (if fq y = -1 then (1 : Int) else 0)) =
        sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0) := by
      apply sumInt_congr; intro y _; split <;> decide
    rw [hL] at hsq; change _ = 8 * sumInt (2 ^ rq) (fun y => (if fq y = -1 then (1 : Int) else 0) * (if fq y = -1 then (1 : Int) else 0)) at hsq
    rw [hR] at hsq; rw [hsq] at hcnt_odd
    have hdiv : (8 * sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0)) / 8 =
        sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0) := by omega
    rw [hdiv] at hcnt_odd; exact hcnt_odd
  have hstar := pm1_wht_odd_star rq (by omega) fq hfq_pm1 hneg_odd
  have hu_eq : u00_sum k Q2 = sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 4) := by
    have hG := hsp.2.1 (fun w => (w / 16) ^ 4) (by decide)
    have h2d : u00_sum k Q2 = sumInt (2 ^ (2 * m)) (fun z => (wht (2 * m) (pack2D m (g00_fn k Q2)) z / 16) ^ 4) := by
      unfold u00_sum; conv => rhs; rw [hK', sumInt_mul_split H H, sumInt_swap]
      apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
      show (wht2D m (g00_fn k Q2) bu bv / 16) ^ 4 = (wht (2 * m) (pack2D m (g00_fn k Q2)) (bu + H * bv) / 16) ^ 4
      rw [wht2D_eq_wht m (g00_fn k Q2) bu bv hbu]
    rw [h2d, hG]; apply sumInt_congr; intro b _
    have h16 : 8 * wht rq fq b / 16 = wht rq fq b / 2 := by omega
    dsimp only [fq, rq]; rw [h16]
  have hsq2 : 4 * sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 2) = M * M := by
    rw [← sumInt_mul_left]
    have h2w : ∀ b, b < 2 ^ rq → (2 : Int) ∣ wht rq fq b := by
      intro b _; have hd' := two_dvd_wht_sub_wht0 rq fq b
      have hw0 : wht rq fq 0 = M - 2 * sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0) := by
        unfold wht
        have hpt : ∀ y, y < 2 ^ rq → fq y * chi rq 0 y = 1 - 2 * (if fq y = -1 then (1 : Int) else 0) := by
          intro y hy; rw [chi_zero_left, Int.mul_one]
          rcases hfq_pm1 y hy with h | h <;> simp [h]
        rw [sumInt_congr hpt, sumInt_sub, sumInt_const, sumInt_mul_left]
        push_cast; rw [Int.mul_one, hM_pow]
      rcases hd' with ⟨q, hq⟩; rcases hM32 with ⟨qM, hqM⟩
      exact ⟨16 * qM - sumInt (2 ^ rq) (fun y => if fq y = -1 then (1 : Int) else 0) + q, by omega⟩
    have heq : sumInt (2 ^ rq) (fun b => 4 * (wht rq fq b / 2) ^ 2) = sumInt (2 ^ rq) (fun b => wht rq fq b * wht rq fq b) := by
      apply sumInt_congr; intro b hb; rcases h2w b hb with ⟨q, hq⟩; rw [hq]
      have : 2 * q / 2 = q := by omega
      rw [this, ← int_pow2]; exact ring_4_sq q
    have hpars : sumInt (2 ^ rq) (fun b => wht rq fq b * wht rq fq b) = (2 ^ rq : Int) * sumInt (2 ^ rq) (fun y => fq y * fq y) := by
      have hsc := sum_chi_wht_sq rq 0 (Nat.two_pow_pos rq) fq
      have hL : sumInt (2 ^ rq) (fun b => chi rq b 0 * (wht rq fq b * wht rq fq b)) =
          sumInt (2 ^ rq) (fun b => wht rq fq b * wht rq fq b) :=
        sumInt_congr (fun b _ => by rw [chi_zero_right, Int.one_mul])
      rw [hL] at hsc; rw [hsc]; congr 1; unfold auto1D
      apply sumInt_congr; intro y _; rw [Nat.xor_zero]
    rw [heq, hpars]
    have hsum1 : sumInt (2 ^ rq) (fun y => fq y * fq y) = M := by
      have hpt : ∀ y, y < 2 ^ rq → fq y * fq y = 1 := fun y hy => by rcases hfq_pm1 y hy with h | h <;> simp [h]
      rw [sumInt_congr hpt, sumInt_const]; push_cast; rw [Int.mul_one, hM_pow]
    rw [hsum1, hM_pow]
  have hexp : sumInt (2 ^ rq) (fun b => ((wht rq fq b / 2) ^ 2 - 1) ^ 2) =
      u00_sum k Q2 - 2 * sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 2) + M := by
    have hM_c : M = sumInt (2 ^ rq) (fun _ => (1 : Int)) := by rw [sumInt_const, Int.mul_one, ← hM_pow]; push_cast; rfl
    rw [hu_eq, hM_c, ← sumInt_mul_left, ← sumInt_sub, ← sumInt_add]
    apply sumInt_congr; intro b _; exact ring_sq_sub1_sq _
  have hQ2_ub : Q2 ≤ 2 ^ (k - 3) - 2 := by show Q2 ≤ H - 2; omega
  have hM_u : M ∣ u00_sum k Q2 := (pair_sq4_eq_uns2 k Q2 hk (by omega) hQ2_ub).1
  rcases hM_u with ⟨v, hv⟩
  rcases hstar with ⟨qs, hqs⟩
  rcases hM32 with ⟨qM, hqM⟩
  rw [hM_pow] at hqs
  have hsq2_val : 2 * sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 2) = M * (16 * qM) := by
    have : 4 * sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 2) = 2 * (M * (16 * qM)) := by
      rw [hsq2]; conv => lhs; arg 2; rw [hqM]
      exact ring_1_32 M qM
    omega
  have hrel : M * (v - 16 * qM + 1) = M * (8 * qs) := by
    have : u00_sum k Q2 - 2 * sumInt (2 ^ rq) (fun b => (wht rq fq b / 2) ^ 2) + M = 8 * M * qs := by
      rw [← hexp, hqs]
    rw [hv, hsq2_val] at this; exact ring_mid_rel M v qM qs this
  have hcancel : v - 16 * qM + 1 = 8 * qs := Int.eq_of_mul_eq_mul_left (by omega : M ≠ 0) hrel
  have hv_eq : u00_val k Q2 = v := by unfold u00_val; rw [hv]; exact Int.mul_ediv_cancel_left v (by omega)
  rw [hv_eq]; omega

/-- **SECTION 3 MASTER THEOREM (`uns2_mid_zero`, ALL `k ≥ 7`)**:
    For the middle shift `d = Q2 = 2^(k-4)` (`d' = Q2 - 1`), `((u00_val k Q2 + u01_val k Q2 + 2) / 8) % 2 = 0`! -/
theorem uns2_mid_zero (k : Nat) (hk : k ≥ 7) :
    let Q2 := 2 ^ (k - 4)
    ((u00_val k Q2 + u01_val k Q2 + 2) / 8) % 2 = 0 := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let Q2 := 2 ^ (k - 4)
  have hm4 : m ≥ 4 := by omega
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (k - 5) := by
      show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
      conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
    omega
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - 4)
  have h1Q2_lt : 1 + Q2 < H := by omega
  -- Pointwise identity: `g01_fn k Q2 u v = - chi m (1 + Q2) u * chi m (1 + Q2) v * g00_fn k Q2 u v`!
  have hg_rel : ∀ u v, u < H → v < H →
      g01_fn k Q2 u v = -(chi m (1 + Q2) u * chi m (1 + Q2) v * g00_fn k Q2 u v) := by
    intro u v hu hv
    have hchi : ∀ x, x < H → chi m (1 + Q2) x = signBit (x % 2 + bit (k - 4) x) := by
      intro x hx
      have h1q : 1 + Q2 = 1 ^^^ Q2 := by
        have := xor_add_mul_pow (r := k - 4) (a1 := 1) (b1 := 0) (a2 := 0) (b2 := 1)
          (by omega) (Nat.two_pow_pos _)
        simpa [Q2] using this.symm
      rw [h1q, chi_xor_left, chi_one_left m x (by omega)]
      have hchiQ : chi m Q2 x = signBit (bit (k - 4) x) := by
        have hdot : dot2 m Q2 x = bit (k - 4) x := by
          have hm1 : m = (k - 4) + 1 := by omega
          have htop : ∀ r a c, a < 2 ^ r → c < 2 → dot2 (r + 1) (2 ^ r) (a + 2 ^ r * c) = c := by
            intro r; induction r with
            | zero => intro a c ha hc; simp [dot2]; omega
            | succ n ih =>
              intro a c ha hc
              unfold dot2
              have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)
              have hmod : 2 ^ (n + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
              have harg : (a + 2 ^ (n + 1) * c) / 2 = a / 2 + 2 ^ n * c := by
                rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 c, ← Nat.mul_assoc,
                    Nat.add_mul_div_right _ _ (by decide)]
              rw [hdiv, hmod, Nat.zero_mul, Nat.add_zero, harg]
              have ha2 : a / 2 < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
              rw [ih (a / 2) c ha2 hc]; omega
          have hx_sp : x = x % Q2 + Q2 * (bit (k - 4) x) := by
            unfold bit
            have hlt2 : x / Q2 < 2 := by
              have hH2 : H = Q2 * 2 := by rw [hH2Q, Nat.mul_comm]
              rw [hH2] at hx; exact Nat.div_lt_of_lt_mul hx
            have hmod2 : x / Q2 % 2 = x / Q2 := Nat.mod_eq_of_lt hlt2
            rw [hmod2]; have := Nat.div_add_mod x Q2; omega
          rw [hm1]; conv => lhs; arg 3; rw [hx_sp]
          exact htop (k - 4) (x % Q2) (bit (k - 4) x) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by unfold bit; exact Nat.mod_lt _ (by decide))
        unfold chi; rw [hdot]
      rw [hchiQ, ← signBit_add]
    rw [hchi u hu, hchi v hv]
    have hL3c : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2)) % 2 =
        (1 + u % 2 + v % 2 + bit (k - 4) u + bit (k - 4) v) % 2 := multBit_xor_Q2_Q2 k u v hk hu hv
    unfold g01_fn g00_fn ind01_bit ind00_bit th01_bit th00_bit
    rw [hQ2_ev, Nat.zero_mul, Nat.add_zero]
    have hneg_s : ∀ n, -signBit n = signBit (1 + n) := fun n => by unfold signBit; split <;> (split <;> omega)
    rw [← signBit_add, ← signBit_add, hneg_s]
    apply signBit_eq_of_mod2
    have hpar_q : (u ^^^ Q2) % 2 = u % 2 ∧ (v ^^^ Q2) % 2 = v % 2 := by
      refine ⟨by rw [xor_mod2_dsq, hQ2_ev]; omega, by rw [xor_mod2_dsq, hQ2_ev]; omega⟩
    rw [hpar_q.1, hpar_q.2]
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hu0 | hu0 <;>
    rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with hv0 | hv0 <;>
    simp only [hu0, hv0] at hL3c ⊢ <;> omega
  -- Hence `u01_sum k Q2 = u00_sum k Q2`, so `u01_val k Q2 = u00_val k Q2`!
  have hu_eq : u01_sum k Q2 = u00_sum k Q2 := by
    unfold u01_sum u00_sum
    have hshift : ∀ bu bv, bu < H → bv < H →
        wht2D m (g01_fn k Q2) bu bv = -wht2D m (g00_fn k Q2) (bu ^^^ (1 + Q2)) (bv ^^^ (1 + Q2)) := by
      intro bu bv _ _
      rw [wht2D_congr hg_rel bu bv]
      unfold wht2D; rw [← sumInt_neg_dsq]; apply sumInt_congr; intro u _
      rw [← sumInt_neg_dsq]; apply sumInt_congr; intro v _
      dsimp only; rw [chi_xor_left, chi_xor_left]; exact ring_wht_neg_sign _ _ _ _ _
    have hpt : ∀ bu bv, bu < H → bv < H →
        (wht2D m (g01_fn k Q2) bu bv / 16) ^ 4 =
        (wht2D m (g00_fn k Q2) (bu ^^^ (1 + Q2)) (bv ^^^ (1 + Q2)) / 16) ^ 4 := by
      intro bu bv hbu hbv
      have h16 := wht2D_g00_Q2_div16 k (bu ^^^ (1 + Q2)) (bv ^^^ (1 + Q2)) hk
        (xor_lt_two_pow hbu h1Q2_lt) (xor_lt_two_pow hbv h1Q2_lt)
      rw [hshift bu bv hbu hbv]; rcases h16 with ⟨q, hq⟩; rw [hq]
      have h1' : (-(16 * q)) / 16 = -q := by omega
      have h2' : (16 * q) / 16 = q := by omega
      rw [h1', h2']; exact ring_neg_pow4 q
    rw [sumInt_congr (fun bu hbu => sumInt_congr (fun bv hbv => hpt bu bv hbu hbv))]
    have h1 := sumInt_xor_reindex m (1 + Q2) h1Q2_lt
      (fun bu => sumInt (2 ^ m) (fun bv => (wht2D m (g00_fn k Q2) bu (bv ^^^ (1 + Q2)) / 16) ^ 4))
    rw [h1]
    apply sumInt_congr; intro bu _
    exact sumInt_xor_reindex m (1 + Q2) h1Q2_lt (fun bv => (wht2D m (g00_fn k Q2) bu bv / 16) ^ 4)
  have hv_eq : u01_val k Q2 = u00_val k Q2 := by unfold u01_val u00_val; rw [hu_eq]
  have hmod8 : u00_val k Q2 % 8 = 7 := u00_mid_mod8 k hk
  change ((u00_val k Q2 + u01_val k Q2 + 2) / 8) % 2 = 0
  rw [hv_eq]; omega

end MultiplicationMagic


