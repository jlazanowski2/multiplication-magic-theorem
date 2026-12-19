import MultiplicationMagic.DiagonalSqDiff

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 4 (PART 1): LEVEL-(k - 1) DECOMPOSITION, `G_16` SYMMETRIES, AND
--                     4-SLICE PARITY IDENTITIES (`1 ≤ d ≤ Q2 - 2`, `k ≥ 7`)
-- ============================================================================

private theorem b_ring_neg_sq (x : Int) : (-x) * (-x) = x * x := by grind
private theorem b_ring_sub_add_sq (a b : Int) : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by grind
private theorem b_ring_pow4_16 (q : Int) : (16 * q) ^ 4 = 65536 * q ^ 4 := by grind
private theorem b_ring_pow4_8 (q : Int) : (8 * q) ^ 4 = 4096 * q ^ 4 := by grind
private theorem b_ring_pow4_2 (q : Int) : (2 * q) ^ 4 = 16 * q ^ 4 := by grind
private theorem b_ring_neg_pow4 (q : Int) : (-q) ^ 4 = q ^ 4 := by grind
private theorem b_ring_pow2 (x : Int) : x ^ 2 = x * x := by grind
private theorem b_ring_2_4096 (M A : Int) : 8 * M * (4096 * A) = 32768 * M * A := by grind
private theorem b_ring_wht_shift_sign (a b c d e : Int) : (a * b * c) * d * e = c * (d * a) * (e * b) := by grind
private theorem b_ring_u00_u01_rel (M u0 u1 A1 A2 Ab : Int)
    (h1 : 65536 * u0 = 32768 * M * A2 + 32768 * M * Ab)
    (h2 : 65536 * u1 = 32768 * M * A1 + 32768 * M * Ab) :
    32768 * (2 * (u0 + u1)) = 32768 * (M * (A1 + A2 + 2 * Ab)) := by grind
private theorem b_ring_M_cancel (M v0 v1 S : Int)
    (h : 2 * (M * v0 + M * v1) = M * S) : M * (2 * (v0 + v1)) = M * S := by grind
private theorem b_ring_J_bm_scale (M Ab AJ : Int)
    (h1 : 32768 * M * Ab = 32 * (1024 * M * AJ)) : (32768 * M) * Ab = (32768 * M) * AJ := by grind
private theorem b_ring_4096_M4 (M A : Int) (qM : Int) (hM : M = 4 * qM) :
    4096 * (qM * A) = 1024 * M * A := by grind
private theorem b_ring_auto_e (eg eh f1 f2 : Int) (heg : eg = 1 ∨ eg = -1) :
    (eg * f1) * (eg * eh * f2) = eh * (f1 * f2) := by
  rcases heg with rfl | rfl <;> grind
private theorem b_ring_sq_eh (eh x : Int) (heh : eh = 1 ∨ eh = -1) :
    (16 * eh * x) * (16 * eh * x) = 256 * x ^ 2 := by
  rcases heh with rfl | rfl <;> grind
private theorem b_ring_mul4_pow2 (x : Int) : 2 * (2 * x) = 4 * x := by grind
private theorem b_ring_neg_mul_neg (a b : Int) : (-a) * ((-1) * b) = a * b := by grind
private theorem b_ring_sq_comp (a b c : Nat) (h : a + b = 2 * c) : a * a + (4 * c) * b = b * b + (4 * c) * c := by grind
private theorem b_ring_lin_wht (s f1 eps f2 cu cv : Int) :
    s * (f1 + eps * f2) * cu * cv = s * (f1 * cu * cv + eps * (f2 * cu * cv)) := by grind
private theorem b_int_partA_finish (u0 u1 A1 A2 Ab q32 : Int)
    (h1 : 2 * (u0 + u1) = A1 + A2 + 2 * Ab)
    (h2 : A1 + A2 - 2 * Ab - 24 = 32 * q32) :
    u0 + u1 - 2 * Ab - 12 = 16 * q32 := by omega
private theorem b_div16_mul (q : Int) : (16 * q) / 16 = q := Int.mul_ediv_cancel_left q (by decide)
private theorem b_div16_neg (q : Int) : (-(16 * q)) / 16 = -q := by
  have h : -(16 * q) = 16 * (-q) := by grind
  rw [h]; exact Int.mul_ediv_cancel_left (-q) (by decide)
private theorem b_bit_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega
private theorem b_xor_zero_eq (a b c : Nat) (h : 0 = a ^^^ b ^^^ c) : a = b ^^^ c := by
  apply Nat.eq_of_testBit_eq; intro i
  have hti := congrArg (fun z => z.testBit i) h
  clear h
  simp only [Nat.zero_testBit, Nat.testBit_xor] at hti ⊢
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> cases h3 : c.testBit i <;> simp_all
private theorem b_xor_swap4 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ d = (a ^^^ c ^^^ d) ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem b_eG_xor_step (a1 a2 b1 b2 : Nat) (e4 : Int) (he4 : e4 = 1 ∨ e4 = -1) :
    (if ((a1 + b1) % 2 + (a2 + b2) % 2) % 2 = 0 then (1 : Int) else e4) =
    (if (a1 + a2) % 2 = 0 then 1 else e4) * (if (b1 + b2) % 2 = 0 then 1 else e4) := by
  rcases he4 with rfl | rfl <;>
  rcases b_bit_cases a1 with h1 | h1 <;> rcases b_bit_cases a2 with h2 | h2 <;>
  rcases b_bit_cases b1 with h3 | h3 <;> rcases b_bit_cases b2 with h4 | h4 <;>
    (split <;> split <;> split <;> omega)
private theorem b_eG_eval_step (g : Nat) (e4 : Int) (he4 : e4 = 1 ∨ e4 = -1) :
    (if g / 4 % 2 = 0 then (1 : Int) else e4) * (if g / 2 % 2 = 0 then 1 else e4) =
    (if (g / 2 % 2 + g / 4 % 2) % 2 = 0 then 1 else e4) := by
  rcases b_bit_cases (g / 2) with h1 | h1 <;> rcases b_bit_cases (g / 4) with h2 | h2 <;>
  rcases he4 with rfl | rfl <;> simp [h1, h2]
private theorem b_xor_reord6a (r y t q c0 c1 : Nat) :
    r ^^^ y ^^^ t ^^^ q ^^^ c0 ^^^ c1 = (r ^^^ q ^^^ c0 ^^^ c1) ^^^ (y ^^^ t) := by
  have h1 : r ^^^ y ^^^ t = r ^^^ (y ^^^ t) := Nat.xor_assoc r y t
  have h2 : r ^^^ (y ^^^ t) ^^^ q = (r ^^^ q) ^^^ (y ^^^ t) := by
    rw [Nat.xor_assoc, Nat.xor_comm (y ^^^ t) q, ← Nat.xor_assoc]
  have h3 : (r ^^^ q) ^^^ (y ^^^ t) ^^^ c0 = (r ^^^ q ^^^ c0) ^^^ (y ^^^ t) := by
    rw [Nat.xor_assoc, Nat.xor_comm (y ^^^ t) c0, ← Nat.xor_assoc]
  have h4 : (r ^^^ q ^^^ c0) ^^^ (y ^^^ t) ^^^ c1 = (r ^^^ q ^^^ c0 ^^^ c1) ^^^ (y ^^^ t) := by
    rw [Nat.xor_assoc, Nat.xor_comm (y ^^^ t) c1, ← Nat.xor_assoc]
  rw [h1, h2, h3, h4]
private theorem b_xor_reord6b (e y t q c0 c1 : Nat) :
    (e ^^^ q ^^^ c0 ^^^ c1) ^^^ (e ^^^ y ^^^ t ^^^ q ^^^ c0 ^^^ c1) = y ^^^ t := by
  rw [b_xor_reord6a e y t q c0 c1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem xor_reord2 (a1 a2 b1 b2 : Nat) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a1.testBit i <;> cases a2.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl

private theorem xor_reord4 (a1 a2 b1 b2 c1 c2 d1 d2 : Nat) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) ^^^ (d1 ^^^ d2) =
    (a1 ^^^ b1 ^^^ c1 ^^^ d1) ^^^ (a2 ^^^ b2 ^^^ c2 ^^^ d2) := by
  rw [xor_reord2 a1 a2 b1 b2, xor_reord2 (a1 ^^^ b1) (a2 ^^^ b2) c1 c2,
      xor_reord2 (a1 ^^^ b1 ^^^ c1) (a2 ^^^ b2 ^^^ c2) d1 d2]

private theorem xor_reord6 (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : Nat) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) ^^^ (c1 ^^^ c2) ^^^ (d1 ^^^ d2) ^^^ (e1 ^^^ e2) ^^^ (f1 ^^^ f2) =
    (a1 ^^^ b1 ^^^ c1 ^^^ d1 ^^^ e1 ^^^ f1) ^^^ (a2 ^^^ b2 ^^^ c2 ^^^ d2 ^^^ e2 ^^^ f2) := by
  rw [xor_reord4 a1 a2 b1 b2 c1 c2 d1 d2,
      xor_reord2 (a1 ^^^ b1 ^^^ c1 ^^^ d1) (a2 ^^^ b2 ^^^ c2 ^^^ d2) e1 e2,
      xor_reord2 (a1 ^^^ b1 ^^^ c1 ^^^ d1 ^^^ e1) (a2 ^^^ b2 ^^^ c2 ^^^ d2 ^^^ e2) f1 f2]

private theorem b_xor_pair_comb (y1 y2 Q d a0 b0 a1 b1 : Nat)
    (ha0 : a0 < 2) (hb0 : b0 < 2) (ha1 : a1 < 2) (hb1 : b1 < 2) :
    (y1 ^^^ a0 * Q ^^^ a1 * d) ^^^ (y2 ^^^ b0 * Q ^^^ b1 * d) =
    (y1 ^^^ y2) ^^^ ((a0 + b0) % 2) * Q ^^^ ((a1 + b1) % 2) * d := by
  have hcmul : ∀ c1 c2 t : Nat, c1 < 2 → c2 < 2 → ((c1 + c2) % 2) * t = c1 * t ^^^ c2 * t := fun c1 c2 t h1 h2 => by
    rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;>
    rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl <;> simp [Nat.xor_self]
  rw [hcmul a0 b0 Q ha0 hb0, hcmul a1 b1 d ha1 hb1]
  rw [xor_reord2 (y1 ^^^ a0 * Q) (a1 * d) (y2 ^^^ b0 * Q) (b1 * d),
      xor_reord2 y1 (a0 * Q) y2 (b0 * Q)]

private theorem b_bit_lt2 (j x : Nat) : bit j x < 2 := Nat.mod_lt _ (by decide)

private theorem b_bit_xor_eq (j a b : Nat) : bit j (a ^^^ b) = (bit j a + bit j b) % 2 := by
  have ht := Nat.testBit_xor a b j
  have htb : ∀ n, n.testBit j = (bit j n == 1) := by
    intro n; unfold bit
    rw [Nat.testBit_eq_decide_div_mod_eq]
    cases h : n / 2 ^ j % 2 with
    | zero => rfl
    | succ m =>
      have hlt : n / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm : m = 0 := by omega
      subst hm; rfl
  rw [htb, htb, htb] at ht
  have ha : bit j a < 2 := b_bit_lt2 j a
  have hb : bit j b < 2 := b_bit_lt2 j b
  have hab : bit j (a ^^^ b) < 2 := b_bit_lt2 j (a ^^^ b)
  rcases (by omega : bit j a = 0 ∨ bit j a = 1) with ha' | ha' <;>
  rcases (by omega : bit j b = 0 ∨ bit j b = 1) with hb' | hb' <;>
  rcases (by omega : bit j (a ^^^ b) = 0 ∨ bit j (a ^^^ b) = 1) with hab' | hab' <;>
    simp [ha', hb', hab'] at ht ⊢

private theorem b_bit_zero_of_lt (j x : Nat) (hx : x < 2 ^ j) : bit j x = 0 := by
  unfold bit; rw [Nat.div_eq_of_lt hx]

private theorem bit_two_pow_self (j : Nat) : bit j (2 ^ j) = 1 := by
  unfold bit; rw [Nat.div_self (Nat.two_pow_pos j)]

private theorem bit_pow_sub_one (j r : Nat) (hj : j < r) : bit j (2 ^ r - 1) = 1 := by
  have ht := Nat.testBit_two_pow_sub_one r j
  have hlt : j < r := hj
  have h1 : (2 ^ r - 1).testBit j = true := by rw [ht]; exact decide_eq_true hlt
  rw [Nat.testBit_eq_decide_div_mod_eq] at h1
  unfold bit; exact of_decide_eq_true h1

private theorem xor_mod2_b (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := b_bit_xor_eq 0 a b; unfold bit at h; simp only [Nat.pow_zero, Nat.div_one] at h; exact h

/-- Level-`(k - 1)` `a`, `b`, `bp`, `bm` decomposition of `g00_fn k d` and `g01_fn k d`. -/
def a_fn (k d u v : Nat) : Int :=
  Fmode (k - 1) d d 0 (d % 2) u v

def b_fn (k d u v : Nat) : Int :=
  signBit (u % 2 + v % 2) * Fmode (k - 1) d d 0 (1 - d % 2) u v

def bp_fn (k d u v : Nat) : Int :=
  (b_fn k d u v + b_fn k d (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4))) / 2

def bm_fn (k d u v : Nat) : Int :=
  (b_fn k d u v - b_fn k d (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4))) / 2

private theorem g00_g01_bit_eq (u0 v0 d0 c0 c1 a0 a1 : Nat)
    (hu0 : u0 < 2) (hv0 : v0 < 2) (hd0 : d0 < 2) (hc0 : c0 < 2) (hc1 : c1 < 2) (ha0 : a0 < 2) (ha1 : a1 < 2) :
    let u1 := (u0 + d0) % 2; let v1 := (v0 + d0) % 2
    let t00_0 := ((1 + u0 + v0) % 2 * c0 + a0) % 2
    let t00_1 := ((1 + u1 + v1) % 2 * c1 + a1) % 2
    let t01_0 := ((u0 + v0) % 2 * c0 + a0) % 2
    let t01_1 := ((u1 + v1) % 2 * c1 + a1) % 2
    let g00 := signBit ((t00_0 + t00_1 + d0 * (u0 + v0)) % 2)
    let g01 := signBit ((t01_0 + t01_1 + d0 * (1 + u0 + v0)) % 2)
    let fa := if (c0 + c1) % 2 = d0 then signBit (a0 + a1) else 0
    let fb := signBit (u0 + v0) * (if (c0 + c1) % 2 = 1 - d0 then signBit (a0 + a1) else 0)
    (d0 = 0 → g00 = fa - fb ∧ g01 = fa + fb) ∧
    (d0 = 1 → g00 = -(fa - fb) ∧ g01 = -(fa + fb)) := by
  dsimp only
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl <;>
  rcases (by omega : v0 = 0 ∨ v0 = 1) with rfl | rfl <;>
  rcases (by omega : d0 = 0 ∨ d0 = 1) with rfl | rfl <;>
  rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl <;>
  rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;>
  rcases (by omega : a0 = 0 ∨ a0 = 1) with rfl | rfl <;>
  rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl <;>
    decide

/-- Exact pointwise decomposition of `g00_fn k d` and `g01_fn k d` into `a_fn` and `b_fn`. -/
theorem g00_g01_eq_a_b (k d u v : Nat) (hk : k ≥ 7) :
    (d % 2 = 0 →
      g00_fn k d u v = a_fn k d u v - b_fn k d u v ∧
      g01_fn k d u v = a_fn k d u v + b_fn k d u v) ∧
    (d % 2 = 1 →
      g00_fn k d u v = -(a_fn k d u v - b_fn k d u v) ∧
      g01_fn k d u v = -(a_fn k d u v + b_fn k d u v)) := by
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hpar_u : (u ^^^ d) % 2 = (u % 2 + d % 2) % 2 := xor_mod2_b u d
  have hpar_v : (v ^^^ d) % 2 = (v % 2 + d % 2) % 2 := xor_mod2_b v d
  have hb := g00_g01_bit_eq (u % 2) (v % 2) (d % 2)
    (multBit (k - 2) u v) (multBit (k - 2) (u ^^^ d) (v ^^^ d))
    (multBit (k - 1) u v) (multBit (k - 1) (u ^^^ d) (v ^^^ d))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (b_bit_lt2 _ _) (b_bit_lt2 _ _) (b_bit_lt2 _ _) (b_bit_lt2 _ _)
  dsimp only at hb
  unfold g00_fn g01_fn a_fn b_fn ind00_bit ind01_bit th00_bit th01_bit Fmode
  rw [hkm2, hpar_u, hpar_v]
  simp only [Nat.zero_mul, Nat.add_zero]
  exact hb

private theorem div2_mod4_add_even (p t : Nat) (ht : t % 2 = 0) :
    (p % 8 + t) % 8 / 2 = (p % 8 / 2 + (t / 2) % 4) % 4 := by omega

private def check_bit2_Q2_state (q0 q1 s0 d0 : Nat) : Bool :=
  let s1 := if d0 == 0 then s0 else (s0 + 2 * (s0 % 2)) % 4
  (if (q0 % 2 + q1 % 2) % 2 == d0 then
     ((q0 + s0) % 4 / 2 % 2 + (q1 + s1) % 4 / 2 % 2) % 2 == (q0 / 2 % 2 + q1 / 2 % 2) % 2
   else true) &&
  (if s0 % 2 == 1 && (q0 % 2 + q1 % 2) % 2 == 1 - d0 then
     ((q0 + s0) % 4 / 2 % 2 + (q1 + s1) % 4 / 2 % 2) % 2 == (1 + (q0 / 2 % 2 + q1 / 2 % 2)) % 2
   else true)

private def check_bit2_Q2_all : Bool :=
  all2 fun q0 => all2 fun q1 => all2 fun s0 => all1 fun d0 =>
    check_bit2_Q2_state q0 q1 s0 d0

private theorem check_bit2_Q2_all_true : check_bit2_Q2_all = true := rfl

private theorem all1_b {p : Nat → Bool} (h : all1 p = true) {x : Nat} (hx : x < 2) : p x = true := by
  unfold all1 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp [h]

private theorem all2_b {p : Nat → Bool} (h : all2 p = true) {x : Nat} (hx : x < 4) : p x = true := by
  unfold all2 at h; simp only [Bool.and_eq_true] at h
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> simp [h]

private theorem hm_add4 (a b : Nat) : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
private theorem hm_bit0_4 (a : Nat) : a % 4 % 2 = a % 2 := by omega
private theorem hm_bit1_4 (a : Nat) : a % 4 / 2 % 2 = a / 2 % 2 := by omega
private theorem hs1_mod4 (s0 : Nat) : (s0 + 2 * (s0 % 2)) % 4 % 4 = (s0 % 4 + 2 * (s0 % 4 % 2)) % 4 := by omega
private theorem lt2_cases (d : Nat) (hd : d < 2) : d = 0 ∨ d = 1 := by omega

private theorem bit2_sum_Q2_shift (q0 q1 s0 s1 d0 : Nat)
    (h0 : d0 = 0 → s1 = s0) (h1 : d0 = 1 → s1 = (s0 + 2 * (s0 % 2)) % 4)
    (hc : (q0 % 2 + q1 % 2) % 2 = d0) (hd0 : d0 < 2) :
    ((q0 + s0) % 4 / 2 % 2 + (q1 + s1) % 4 / 2 % 2) % 2 = (q0 / 2 % 2 + q1 / 2 % 2) % 2 := by
  have h := all1_b (all2_b (all2_b (all2_b check_bit2_Q2_all_true (Nat.mod_lt q0 (by decide)))
    (Nat.mod_lt q1 (by decide))) (Nat.mod_lt s0 (by decide))) hd0
  unfold check_bit2_Q2_state at h; dsimp only at h
  have hL := (Bool.and_eq_true _ _).mp h |>.1
  rw [hm_bit0_4, hm_bit0_4, hc, beq_self_eq_true] at hL; simp only [↓reduceIte, beq_iff_eq] at hL
  rw [← hm_bit1_4 q0, ← hm_bit1_4 q1]
  rcases lt2_cases d0 hd0 with rfl | rfl
  · simp only [↓reduceIte] at hL; rw [h0 rfl, hm_add4 q0 s0, hm_add4 q1 s0]; exact hL
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hL
    rw [h1 rfl, hm_add4 q0 s0, hm_add4 q1 ((s0 + 2 * (s0 % 2)) % 4), hs1_mod4 s0]; exact hL

private theorem bit2_sum_Q2_flip (q0 q1 s0 s1 d0 : Nat)
    (hodd : s0 % 2 = 1) (h0 : d0 = 0 → s1 = s0) (h1 : d0 = 1 → s1 = (s0 + 2 * (s0 % 2)) % 4)
    (hc : (q0 % 2 + q1 % 2) % 2 = 1 - d0) (hd0 : d0 < 2) :
    ((q0 + s0) % 4 / 2 % 2 + (q1 + s1) % 4 / 2 % 2) % 2 = (1 + (q0 / 2 % 2 + q1 / 2 % 2)) % 2 := by
  have h := all1_b (all2_b (all2_b (all2_b check_bit2_Q2_all_true (Nat.mod_lt q0 (by decide)))
    (Nat.mod_lt q1 (by decide))) (Nat.mod_lt s0 (by decide))) hd0
  unfold check_bit2_Q2_state at h; dsimp only at h
  have hR := (Bool.and_eq_true _ _).mp h |>.2
  rw [hm_bit0_4, hm_bit0_4, hm_bit0_4, hodd, hc, beq_self_eq_true, beq_self_eq_true] at hR
  simp only [Bool.and_self, ↓reduceIte, beq_iff_eq] at hR
  rw [← hm_bit1_4 q0, ← hm_bit1_4 q1]
  rcases lt2_cases d0 hd0 with rfl | rfl
  · simp only [↓reduceIte] at hR; rw [h0 rfl, hm_add4 q0 s0, hm_add4 q1 s0]; exact hR
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hR
    rw [h1 rfl, hm_add4 q0 s0, hm_add4 q1 ((s0 + 2 * (s0 % 2)) % 4), hs1_mod4 s0, hm_bit0_4, hodd]; exact hR

private theorem neg_signBit_eq (n : Nat) : -signBit n = signBit (1 + n) := by
  unfold signBit; split <;> (split <;> omega)

private theorem xor_even_mod2 (x e : Nat) (he : e % 2 = 0) : (x ^^^ e) % 2 = x % 2 := by
  rw [xor_mod2_b, he]; omega

private theorem pow2_even_of_ge1 (r : Nat) (hr : r ≥ 1) : (2 ^ r) % 2 = 0 := by
  have h : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv => lhs; rw [hr1, Nat.pow_succ, Nat.mul_comm]
  rw [h]; omega

private def check_Q2_shift_state (u4 v4 d4 bx0 by0 : Nat) : Bool :=
  let a := (if bx0 = 0 then 1 + 2 * v4 else 8 - (1 + 2 * v4)) +
           (if by0 = 0 then 1 + 2 * u4 else 8 - (1 + 2 * u4))
  let b := (if bx0 = 0 then 1 + 2 * xor2 v4 d4 else 8 - (1 + 2 * xor2 v4 d4)) +
           (if by0 = 0 then 1 + 2 * xor2 u4 d4 else 8 - (1 + 2 * xor2 u4 d4))
  (a % 2 == 0) && (b % 2 == 0) &&
  ((a / 2) % 2 == (b / 2) % 2) &&
  (if d4 % 2 == 0 then (b / 2) % 4 == (a / 2) % 4 else (b / 2) % 4 == ((a / 2) % 4 + 2 * ((a / 2) % 2)) % 4) &&
  (if u4 == v4 && bx0 == by0 then (a / 2) % 2 == 1 else true)

private def check_Q2_shift_all : Bool :=
  all2 fun u4 => all2 fun v4 => all2 fun d4 => all1 fun bx0 => all1 fun by0 =>
    check_Q2_shift_state u4 v4 d4 bx0 by0

private theorem check_Q2_shift_all_true : check_Q2_shift_all = true := rfl

private theorem pval_bits_from_mod8 (p b1 b2 : Nat)
    (h1 : p / 2 % 2 = b1) (h2 : p / 4 % 2 = b2) :
    b1 = p % 8 / 2 % 2 ∧ b2 = p % 8 / 2 / 2 % 2 := by omega

private theorem mod4_mod2_eq (a : Nat) : a % 4 % 2 = a % 2 := by omega

private theorem mod4_sum_mod2 (a b c e : Nat) (h : c % 2 = e % 2) :
    ((a + c) % 4 % 2 + (b + e) % 4 % 2) % 2 = (a % 2 + b % 2) % 2 := by omega

private theorem thm_Q2_shift_rel (u4 v4 d4 bx0 by0 : Nat)
    (hu4 : u4 < 4) (hv4 : v4 < 4) (hd4 : d4 < 4) (hbx0 : bx0 < 2) (hby0 : by0 < 2) :
    let a := (if bx0 = 0 then 1 + 2 * v4 else 8 - (1 + 2 * v4)) +
             (if by0 = 0 then 1 + 2 * u4 else 8 - (1 + 2 * u4))
    let b := (if bx0 = 0 then 1 + 2 * xor2 v4 d4 else 8 - (1 + 2 * xor2 v4 d4)) +
             (if by0 = 0 then 1 + 2 * xor2 u4 d4 else 8 - (1 + 2 * xor2 u4 d4))
    a % 2 = 0 ∧ b % 2 = 0 ∧
    (a / 2) % 2 = (b / 2) % 2 ∧
    (d4 % 2 = 0 → (b / 2) % 4 = (a / 2) % 4) ∧
    (d4 % 2 = 1 → (b / 2) % 4 = ((a / 2) % 4 + 2 * ((a / 2) % 2)) % 4) ∧
    (u4 = v4 → bx0 = by0 → (a / 2) % 2 = 1) := by
  have h := all1_b (all1_b (all2_b (all2_b (all2_b check_Q2_shift_all_true hu4) hv4) hd4) hbx0) hby0
  unfold check_Q2_shift_state at h; dsimp only at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, fun hd0 => ?_, fun hd1 => ?_, fun huv hbx => ?_⟩
  · have h4 := h.1.2; simp only [hd0, ↓reduceIte, beq_iff_eq] at h4; exact h4
  · have h4 := h.1.2; simp only [hd1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, beq_iff_eq] at h4; exact h4
  · subst huv; subst hbx; have h5 := h.2; simp only [and_self, ↓reduceIte, beq_iff_eq] at h5; exact h5

/-- Exact mod-8 shift of `P_val (k - 1)` at `(u, v)` vs `(u ^^^ d, v ^^^ d)` under `(Q2, Q2)`:
    gives BOTH `a_fn (u^Q2, v^Q2) = a_fn (u, v)` AND `(c0 + c1)%2` invariance AND `bp_fn (u, u) = 0`! -/
theorem a_b_xor_Q2_props (k d u v : Nat) (hk : k ≥ 7)
    (hd : d < 2 ^ (k - 4)) (hu : u < 2 ^ (k - 3)) (hv : v < 2 ^ (k - 3)) :
    let Q2 := 2 ^ (k - 4)
    (multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2) + multBit (k - 2) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d)) % 2 =
      (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 ∧
    a_fn k d (u ^^^ Q2) (v ^^^ Q2) = a_fn k d u v ∧
    (u = v → b_fn k d (u ^^^ Q2) (v ^^^ Q2) = -b_fn k d u v) := by
  dsimp only
  let Q2 := 2 ^ (k - 4); let H := 2 ^ (k - 3)
  have hQ2lt : Q2 < H := by
    have : H = 2 * Q2 := by
      show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
      conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
    have : 0 < Q2 := Nat.two_pow_pos (k - 4); omega
  have hd_lt_H : d < H := by omega
  have hud_lt : u ^^^ d < H := xor_lt_two_pow hu hd_lt_H
  have hvd_lt : v ^^^ d < H := xor_lt_two_pow hv hd_lt_H
  have hkm3 : k - 1 - 2 = k - 3 := by omega
  have hkm4 : k - 1 - 3 = k - 4 := by omega
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hkm1ge2 : k - 1 ≥ 2 := by omega
  have hQ2_ev : Q2 % 2 = 0 := pow2_even_of_ge1 (k - 4) (by omega)
  have hP0 := P_val_xor_HH (k - 1) u v (by omega) (by rw [hkm3]; exact hu) (by rw [hkm3]; exact hv)
  have hP1 := P_val_xor_HH (k - 1) (u ^^^ d) (v ^^^ d) (by omega) (by rw [hkm3]; exact hud_lt) (by rw [hkm3]; exact hvd_lt)
  dsimp only at hP0 hP1; rw [hkm4] at hP0 hP1
  have hbit_ud : bit (k - 4) (u ^^^ d) = bit (k - 4) u := by
    rw [b_bit_xor_eq, b_bit_zero_of_lt (k - 4) d hd, Nat.add_zero]; exact Nat.mod_eq_of_lt (b_bit_lt2 _ _)
  have hbit_vd : bit (k - 4) (v ^^^ d) = bit (k - 4) v := by
    rw [b_bit_xor_eq, b_bit_zero_of_lt (k - 4) d hd, Nat.add_zero]; exact Nat.mod_eq_of_lt (b_bit_lt2 _ _)
  rw [hbit_ud, hbit_vd] at hP1
  have hcomm_u : (u ^^^ Q2) ^^^ d = (u ^^^ d) ^^^ Q2 := by rw [Nat.xor_assoc, Nat.xor_comm Q2 d, ← Nat.xor_assoc]
  have hcomm_v : (v ^^^ Q2) ^^^ d = (v ^^^ d) ^^^ Q2 := by rw [Nat.xor_assoc, Nat.xor_comm Q2 d, ← Nat.xor_assoc]
  -- Express `t0 = (tU0 + tV0) % 8` and `t1 = (tU1 + tV1) % 8` as `2 * s0` and `2 * s1`!
  let bx := bit (k - 4) u; let by_ := bit (k - 4) v
  let tU0 := if bx = 0 then 1 + 2 * (v % 4) else 8 - (1 + 2 * (v % 4))
  let tV0 := if by_ = 0 then 1 + 2 * (u % 4) else 8 - (1 + 2 * (u % 4))
  let tU1 := if bx = 0 then 1 + 2 * ((v ^^^ d) % 4) else 8 - (1 + 2 * ((v ^^^ d) % 4))
  let tV1 := if by_ = 0 then 1 + 2 * ((u ^^^ d) % 4) else 8 - (1 + 2 * ((u ^^^ d) % 4))
  have hbx : bx = 0 ∨ bx = 1 := by have := b_bit_lt2 (k - 4) u; omega
  have hby : by_ = 0 ∨ by_ = 1 := by have := b_bit_lt2 (k - 4) v; omega
  have hu4 : (u ^^^ d) % 4 = xor2 (u % 4) (d % 4) := xor_mod4_eq_xor2 u d
  have hv4 : (v ^^^ d) % 4 = xor2 (v % 4) (d % 4) := xor_mod4_eq_xor2 v d
  have hsr := thm_Q2_shift_rel (u % 4) (v % 4) (d % 4) bx by_
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (b_bit_lt2 _ _) (b_bit_lt2 _ _)
  dsimp only at hsr
  have ht0_eq : tU0 + tV0 = (if bx = 0 then 1 + 2 * (v % 4) else 8 - (1 + 2 * (v % 4))) +
      (if by_ = 0 then 1 + 2 * (u % 4) else 8 - (1 + 2 * (u % 4))) := rfl
  have ht1_eq : tU1 + tV1 = (if bx = 0 then 1 + 2 * xor2 (v % 4) (d % 4) else 8 - (1 + 2 * xor2 (v % 4) (d % 4))) +
      (if by_ = 0 then 1 + 2 * xor2 (u % 4) (d % 4) else 8 - (1 + 2 * xor2 (u % 4) (d % 4))) := by
    dsimp only [tU1, tV1]; rw [hu4, hv4]
  let s0 := ((tU0 + tV0) / 2) % 4
  let s1 := ((tU1 + tV1) / 2) % 4
  have hs0_s1 : (tU0 + tV0) % 2 = 0 ∧ (tU1 + tV1) % 2 = 0 ∧ s0 % 2 = s1 % 2 ∧
      (d % 2 = 0 → s1 = s0) ∧ (d % 2 = 1 → s1 = (s0 + 2 * (s0 % 2)) % 4) ∧
      (u = v → s0 % 2 = 1) := by
    have hd42 : d % 4 % 2 = d % 2 := mod4_mod2_eq d
    refine ⟨hsr.1, by rw [ht1_eq]; exact hsr.2.1,
      by dsimp only [s0, s1]; rw [ht1_eq, mod4_mod2_eq, mod4_mod2_eq]; exact hsr.2.2.1,
      fun h0 => by dsimp only [s0, s1]; rw [ht1_eq]; exact hsr.2.2.2.1 (by rw [hd42, h0]),
      fun h1 => by dsimp only [s0, s1]; rw [ht1_eq, mod4_mod2_eq]; exact hsr.2.2.2.2.1 (by rw [hd42, h1]),
      fun huv => by dsimp only [s0]; rw [mod4_mod2_eq]; exact hsr.2.2.2.2.2 (by rw [huv]) (by dsimp only [bx, by_]; rw [huv])⟩
  let q0 := P_val (k - 1) u v % 8 / 2
  let q1 := P_val (k - 1) (u ^^^ d) (v ^^^ d) % 8 / 2
  have hq0_bits : multBit (k - 2) u v = q0 % 2 ∧ multBit (k - 1) u v = q0 / 2 % 2 := by
    have h1 := P_val_div2_mod2 (k - 1) u v hkm1ge2; rw [hkm2] at h1
    exact pval_bits_from_mod8 _ _ _ h1 (P_val_div4_mod2 (k - 1) u v hkm1ge2)
  have hq1_bits : multBit (k - 2) (u ^^^ d) (v ^^^ d) = q1 % 2 ∧ multBit (k - 1) (u ^^^ d) (v ^^^ d) = q1 / 2 % 2 := by
    have h1 := P_val_div2_mod2 (k - 1) (u ^^^ d) (v ^^^ d) hkm1ge2; rw [hkm2] at h1
    exact pval_bits_from_mod8 _ _ _ h1 (P_val_div4_mod2 (k - 1) (u ^^^ d) (v ^^^ d) hkm1ge2)
  have hq0'_eq : P_val (k - 1) (u ^^^ Q2) (v ^^^ Q2) % 8 / 2 = (q0 + s0) % 4 := by
    rw [hP0]; change (P_val (k - 1) u v % 8 + tU0 + tV0) % 8 / 2 = (q0 + s0) % 4
    rw [Nat.add_assoc]; exact div2_mod4_add_even (P_val (k - 1) u v) (tU0 + tV0) hs0_s1.1
  have hq1'_eq : P_val (k - 1) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d) % 8 / 2 = (q1 + s1) % 4 := by
    rw [hcomm_u, hcomm_v, hP1]
    change (P_val (k - 1) (u ^^^ d) (v ^^^ d) % 8 + tU1 + tV1) % 8 / 2 = (q1 + s1) % 4
    rw [Nat.add_assoc]; exact div2_mod4_add_even (P_val (k - 1) (u ^^^ d) (v ^^^ d)) (tU1 + tV1) hs0_s1.2.1
  have hq0'_bits : multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2) = (q0 + s0) % 4 % 2 ∧
      multBit (k - 1) (u ^^^ Q2) (v ^^^ Q2) = (q0 + s0) % 4 / 2 % 2 := by
    have h1 := P_val_div2_mod2 (k - 1) (u ^^^ Q2) (v ^^^ Q2) hkm1ge2; rw [hkm2] at h1
    have h := pval_bits_from_mod8 _ _ _ h1 (P_val_div4_mod2 (k - 1) (u ^^^ Q2) (v ^^^ Q2) hkm1ge2)
    rw [hq0'_eq] at h; exact h
  have hq1'_bits : multBit (k - 2) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d) = (q1 + s1) % 4 % 2 ∧
      multBit (k - 1) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d) = (q1 + s1) % 4 / 2 % 2 := by
    have h1 := P_val_div2_mod2 (k - 1) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d) hkm1ge2; rw [hkm2] at h1
    have h := pval_bits_from_mod8 _ _ _ h1 (P_val_div4_mod2 (k - 1) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d) hkm1ge2)
    rw [hq1'_eq] at h; exact h
  have hc_inv : (multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2) + multBit (k - 2) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d)) % 2 =
      (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 := by
    rw [hq0'_bits.1, hq1'_bits.1, hq0_bits.1, hq1_bits.1]
    exact mod4_sum_mod2 q0 q1 s0 s1 hs0_s1.2.2.1
  refine ⟨hc_inv, ?_, ?_⟩
  · unfold a_fn Fmode; dsimp only; rw [hkm2]; change (if (multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2) + multBit (k - 2) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d)) % 2 = d % 2 then _ else 0) = _
    rw [hc_inv]
    by_cases hcond : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 = d % 2
    · simp only [hcond, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; apply signBit_eq_of_mod2
      rw [hq0'_bits.2, hq1'_bits.2, hq0_bits.2, hq1_bits.2]
      rw [hq0_bits.1, hq1_bits.1] at hcond
      exact bit2_sum_Q2_shift q0 q1 s0 s1 (d % 2) hs0_s1.2.2.2.1 hs0_s1.2.2.2.2.1 hcond (Nat.mod_lt _ (by decide))
    · simp [hcond]
  · intro huv
    have hpar_q : (u ^^^ Q2) % 2 = u % 2 ∧ (v ^^^ Q2) % 2 = v % 2 :=
      ⟨xor_even_mod2 u Q2 hQ2_ev, xor_even_mod2 v Q2 hQ2_ev⟩
    unfold b_fn Fmode; dsimp only; rw [hkm2]
    change signBit ((u ^^^ Q2) % 2 + (v ^^^ Q2) % 2) * (if (multBit (k - 2) (u ^^^ Q2) (v ^^^ Q2) + multBit (k - 2) ((u ^^^ Q2) ^^^ d) ((v ^^^ Q2) ^^^ d)) % 2 = 1 - d % 2 then _ else 0) = _
    rw [hc_inv, hpar_q.1, hpar_q.2]
    by_cases hcond : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 = 1 - d % 2
    · simp only [hcond, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [← Int.mul_neg, neg_signBit_eq]; congr 1; apply signBit_eq_of_mod2
      rw [hq0'_bits.2, hq1'_bits.2, hq0_bits.2, hq1_bits.2]
      rw [hq0_bits.1, hq1_bits.1] at hcond
      exact bit2_sum_Q2_flip q0 q1 s0 s1 (d % 2) (hs0_s1.2.2.2.2.2 huv) hs0_s1.2.2.2.1 hs0_s1.2.2.2.2.1 hcond (Nat.mod_lt _ (by decide))
    · simp [hcond]

/-- `a_fn, bp_fn, bm_fn` are `{0, ±1}`-valued with disjoint supports (`a^2 + bp^2 + bm^2 = 1`),
    `b = bp + bm`, `b(u^Q2, v^Q2) = bp - bm`, and exact `G_16` + transpose symmetries! -/
theorem a_bp_bm_props (k d : Nat) (hk : k ≥ 7) (hd : d < 2 ^ (k - 4)) :
    let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
    (∀ u v, u < H → v < H →
      (a_fn k d u v = 0 ∨ a_fn k d u v = 1 ∨ a_fn k d u v = -1) ∧
      (bp_fn k d u v = 0 ∨ bp_fn k d u v = 1 ∨ bp_fn k d u v = -1) ∧
      (bm_fn k d u v = 0 ∨ bm_fn k d u v = 1 ∨ bm_fn k d u v = -1) ∧
      a_fn k d u v * a_fn k d u v + bp_fn k d u v * bp_fn k d u v + bm_fn k d u v * bm_fn k d u v = 1 ∧
      b_fn k d u v = bp_fn k d u v + bm_fn k d u v) ∧
    (∀ u v, u < H → v < H →
      a_fn k d (u ^^^ (H - 1)) v = a_fn k d u v ∧ a_fn k d u (v ^^^ (H - 1)) = a_fn k d u v ∧
      a_fn k d (u ^^^ d) (v ^^^ d) = a_fn k d u v ∧ a_fn k d (u ^^^ Q2) (v ^^^ Q2) = a_fn k d u v ∧
      a_fn k d v u = a_fn k d u v) ∧
    (∀ u v, u < H → v < H →
      bp_fn k d (u ^^^ (H - 1)) v = bp_fn k d u v ∧ bp_fn k d u (v ^^^ (H - 1)) = bp_fn k d u v ∧
      bp_fn k d (u ^^^ d) (v ^^^ d) = bp_fn k d u v ∧ bp_fn k d (u ^^^ Q2) (v ^^^ Q2) = bp_fn k d u v ∧
      bp_fn k d v u = bp_fn k d u v) ∧
    (∀ u v, u < H → v < H →
      bm_fn k d (u ^^^ (H - 1)) v = bm_fn k d u v ∧ bm_fn k d u (v ^^^ (H - 1)) = bm_fn k d u v ∧
      bm_fn k d (u ^^^ d) (v ^^^ d) = bm_fn k d u v ∧ bm_fn k d (u ^^^ Q2) (v ^^^ Q2) = -bm_fn k d u v ∧
      bm_fn k d v u = bm_fn k d u v) := by
  dsimp only
  let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (k - 4)
  have hQ2lt : Q2 < H := by omega
  have hd_lt : d < H := by omega
  have hkm3 : k - 1 - 2 = k - 3 := by omega
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (k - 5) := by
      show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
      conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
    omega
  have hHm1_odd : (H - 1) % 2 = 1 := by omega
  have hb_sym : ∀ u v, u < H → v < H →
      b_fn k d (u ^^^ (H - 1)) v = b_fn k d u v ∧
      b_fn k d u (v ^^^ (H - 1)) = b_fn k d u v ∧
      b_fn k d (u ^^^ d) (v ^^^ d) = b_fn k d u v ∧
      b_fn k d v u = b_fn k d u v := by
    intro u v hu hv
    have h1 : b_fn k d (u ^^^ (H - 1)) v = b_fn k d u v := by
      unfold b_fn
      have hF := Fmode_symm_ubar (k - 1) d d 0 (1 - d % 2) u v (by omega) (by rw [hkm3]; exact hd_lt) (by rw [hkm3]; exact hu) (by omega)
      dsimp only at hF; rw [hkm3] at hF; rw [hF]
      have hs1 : signBit (1 - d % 2 + d % 2) = -1 := by
        have : 1 - d % 2 + d % 2 = 1 := by omega
        rw [this]; rfl
      have hs2 : signBit ((u ^^^ (H - 1)) % 2 + v % 2) = -signBit (u % 2 + v % 2) := by
        rw [xor_mod2_b, hHm1_odd]; unfold signBit; split <;> (split <;> omega)
      rw [hs1, hs2]; exact b_ring_neg_mul_neg _ _
    have h2 : b_fn k d u (v ^^^ (H - 1)) = b_fn k d u v := by
      unfold b_fn
      have hF := Fmode_symm_vbar (k - 1) d d 0 (1 - d % 2) u v (by omega) (by rw [hkm3]; exact hd_lt) (by rw [hkm3]; exact hv) (by omega)
      dsimp only at hF; rw [hkm3] at hF; rw [hF]
      have hs1 : signBit (1 - d % 2 + d % 2) = -1 := by
        have : 1 - d % 2 + d % 2 = 1 := by omega
        rw [this]; rfl
      have hs2 : signBit (u % 2 + (v ^^^ (H - 1)) % 2) = -signBit (u % 2 + v % 2) := by
        rw [xor_mod2_b, hHm1_odd]; unfold signBit; split <;> (split <;> omega)
      rw [hs1, hs2]; exact b_ring_neg_mul_neg _ _
    have h3 : b_fn k d (u ^^^ d) (v ^^^ d) = b_fn k d u v := by
      unfold b_fn
      have hs : signBit ((u ^^^ d) % 2 + (v ^^^ d) % 2) = signBit (u % 2 + v % 2) := by
        apply signBit_eq_of_mod2; rw [xor_mod2_b, xor_mod2_b]; omega
      have hF := Fmode_symm_shift (k - 1) d d 0 (1 - d % 2) u v (by omega)
      rw [hs, hF, Nat.zero_mul]; simp only [signBit, Nat.zero_mod, ↓reduceIte, Int.one_mul]
    have h4 : b_fn k d v u = b_fn k d u v := by
      unfold b_fn Fmode; rw [hkm2, Nat.add_comm (v % 2) (u % 2),
        multBit_symm (k - 2) v u, multBit_symm (k - 2) (v ^^^ d) (u ^^^ d),
        multBit_symm (k - 1) v u, multBit_symm (k - 1) (v ^^^ d) (u ^^^ d)]
    exact ⟨h1, h2, h3, h4⟩
  have hcomm_H : ∀ x, (x ^^^ (H - 1)) ^^^ Q2 = (x ^^^ Q2) ^^^ (H - 1) := fun x => by
    rw [Nat.xor_assoc, Nat.xor_comm (H - 1) Q2, ← Nat.xor_assoc]
  have hcomm_d : ∀ x, (x ^^^ d) ^^^ Q2 = (x ^^^ Q2) ^^^ d := fun x => by
    rw [Nat.xor_assoc, Nat.xor_comm d Q2, ← Nat.xor_assoc]
  refine ⟨fun u v hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_⟩
  · have hc_inv := (a_b_xor_Q2_props k d u v hk hd hu hv).1
    unfold bp_fn bm_fn a_fn b_fn Fmode; dsimp only; rw [hkm2]; rw [hc_inv]
    by_cases hcond : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 = d % 2
    · have hne' : d % 2 ≠ 1 - d % 2 := by omega
      simp only [hcond, hne', ↓reduceIte, Int.mul_zero, Int.add_zero, Int.sub_zero]
      rcases signBit_cases (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d) + 0 * multBit (k - 2) (u ^^^ d) (v ^^^ d)) with hs | hs <;>
        (rw [hs]; decide)
    · have hcond1 : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 = 1 - d % 2 := by omega
      have hne'' : 1 - d % 2 ≠ d % 2 := by omega
      simp only [hcond1, hne'', ↓reduceIte]
      rcases signBit_cases (u % 2 + v % 2) with h1 | h1 <;>
      rcases signBit_cases ((u ^^^ 2 ^ (k - 4)) % 2 + (v ^^^ 2 ^ (k - 4)) % 2) with h2 | h2 <;>
      rcases signBit_cases (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d) + 0 * multBit (k - 2) (u ^^^ d) (v ^^^ d)) with h3 | h3 <;>
      rcases signBit_cases (multBit (k - 1) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) + multBit (k - 1) ((u ^^^ 2 ^ (k - 4)) ^^^ d) ((v ^^^ 2 ^ (k - 4)) ^^^ d) + 0 * multBit (k - 2) ((u ^^^ 2 ^ (k - 4)) ^^^ d) ((v ^^^ 2 ^ (k - 4)) ^^^ d)) with h4 | h4 <;>
        (rw [h1, h2, h3, h4]; decide)
  · refine ⟨?_, ?_, ?_, (a_b_xor_Q2_props k d u v hk hd hu hv).2.1, ?_⟩
    · unfold a_fn
      have hF := Fmode_symm_ubar (k - 1) d d 0 (d % 2) u v (by omega) (by rw [hkm3]; exact hd_lt) (by rw [hkm3]; exact hu) (by omega)
      dsimp only at hF; rw [hkm3] at hF; rw [hF]
      have hs : signBit (d % 2 + d % 2) = 1 := by unfold signBit; split; rfl; omega
      rw [hs, Int.one_mul]
    · unfold a_fn
      have hF := Fmode_symm_vbar (k - 1) d d 0 (d % 2) u v (by omega) (by rw [hkm3]; exact hd_lt) (by rw [hkm3]; exact hv) (by omega)
      dsimp only at hF; rw [hkm3] at hF; rw [hF]
      have hs : signBit (d % 2 + d % 2) = 1 := by unfold signBit; split; rfl; omega
      rw [hs, Int.one_mul]
    · unfold a_fn
      have hF := Fmode_symm_shift (k - 1) d d 0 (d % 2) u v (by omega)
      rw [hF, Nat.zero_mul]; simp [signBit]
    · unfold a_fn Fmode; rw [hkm2,
        multBit_symm (k - 2) v u, multBit_symm (k - 2) (v ^^^ d) (u ^^^ d),
        multBit_symm (k - 1) v u, multBit_symm (k - 1) (v ^^^ d) (u ^^^ d)]
  · have huq := xor_lt_two_pow hu hQ2lt; have hvq := xor_lt_two_pow hv hQ2lt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold bp_fn; rw [hcomm_H u, (hb_sym u v hu hv).1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).1]
    · unfold bp_fn; rw [hcomm_H v, (hb_sym u v hu hv).2.1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.1]
    · unfold bp_fn; rw [hcomm_d u, hcomm_d v, (hb_sym u v hu hv).2.2.1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.2.1]
    · unfold bp_fn; rw [xor_cancel_right, xor_cancel_right, Int.add_comm]
    · unfold bp_fn; rw [(hb_sym u v hu hv).2.2.2, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.2.2]
  · have huq := xor_lt_two_pow hu hQ2lt; have hvq := xor_lt_two_pow hv hQ2lt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold bm_fn; rw [hcomm_H u, (hb_sym u v hu hv).1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).1]
    · unfold bm_fn; rw [hcomm_H v, (hb_sym u v hu hv).2.1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.1]
    · unfold bm_fn; rw [hcomm_d u, hcomm_d v, (hb_sym u v hu hv).2.2.1, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.2.1]
    · unfold bm_fn; rw [xor_cancel_right, xor_cancel_right]
      have hc_inv := (a_b_xor_Q2_props k d u v hk hd hu hv).1
      unfold b_fn Fmode; dsimp only; rw [hkm2]; rw [hc_inv]
      by_cases hcond : (multBit (k - 2) u v + multBit (k - 2) (u ^^^ d) (v ^^^ d)) % 2 = 1 - d % 2
      · simp only [hcond, ↓reduceIte]
        rcases signBit_cases (u % 2 + v % 2) with h1 | h1 <;>
        rcases signBit_cases ((u ^^^ 2 ^ (k - 4)) % 2 + (v ^^^ 2 ^ (k - 4)) % 2) with h2 | h2 <;>
        rcases signBit_cases (multBit (k - 1) u v + multBit (k - 1) (u ^^^ d) (v ^^^ d) + 0 * multBit (k - 2) (u ^^^ d) (v ^^^ d)) with h3 | h3 <;>
        rcases signBit_cases (multBit (k - 1) (u ^^^ 2 ^ (k - 4)) (v ^^^ 2 ^ (k - 4)) + multBit (k - 1) ((u ^^^ 2 ^ (k - 4)) ^^^ d) ((v ^^^ 2 ^ (k - 4)) ^^^ d) + 0 * multBit (k - 2) ((u ^^^ 2 ^ (k - 4)) ^^^ d) ((v ^^^ 2 ^ (k - 4)) ^^^ d)) with h4 | h4 <;>
          (rw [h1, h2, h3, h4]; decide)
      · simp [hcond]
    · unfold bm_fn; rw [(hb_sym u v hu hv).2.2.2, (hb_sym (u ^^^ Q2) (v ^^^ Q2) huq hvq).2.2.2]

/-- Pure pairing helper: if `c : [0, 2^r) → {0, 1}` has `sum_{u < 2^r} c u` ODD and `1 ≤ d < 2^r`,
    then `(sum_{u < 2^r} ((c u + c (u ^^^ d)) % 2)) % 4 = 2`! -/
private theorem odd_sum_xor_diff_mod4 (r d : Nat) (c : Nat → Nat)
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ r)
    (hc01 : ∀ u, u < 2 ^ r → c u < 2)
    (hodd : sumInt (2 ^ r) (fun u => (c u : Int)) % 2 = 1) :
    sumInt (2 ^ r) (fun u => (((c u + c (u ^^^ d)) % 2 : Nat) : Int)) % 4 = 2 := by
  -- Notice `((c u + c (u^d)) % 2 : Int) = (c u : Int) + (c (u^d) : Int) - 2 * (c u * c (u^d))`!
  -- And `sum_{u < 2^r} (c u * c (u^d))` is EVEN by fixed-point-free involution `u ↦ u ^^^ d`!
  -- Wait: `sum (c u + c (u^d)) = 2 * sum c u ≡ 2 (mod 4)` (since `sum c u` is ODD!!)!
  -- AND `2 * sum (c u * c (u^d)) ≡ 0 (mod 4)` (since `2 ∣ sum (c u * c (u^d))`)!
  -- SO `sum ((c u + c (u^d)) % 2) ≡ 2 - 0 = 2 (mod 4)`!!
  have hpt : ∀ u, u < 2 ^ r →
      (((c u + c (u ^^^ d)) % 2 : Nat) : Int) =
      (c u : Int) + (c (u ^^^ d) : Int) - 2 * ((c u : Int) * (c (u ^^^ d) : Int)) := by
    intro u hu
    have h1 := hc01 u hu; have h2 := hc01 (u ^^^ d) (xor_lt_two_pow hu hd2)
    rcases (by omega : c u = 0 ∨ c u = 1) with a | a <;>
    rcases (by omega : c (u ^^^ d) = 0 ∨ c (u ^^^ d) = 1) with b | b <;> simp [a, b]
  rw [sumInt_congr hpt, sumInt_sub, sumInt_add, sumInt_mul_left]
  rw [sumInt_xor_reindex r d hd2 (fun u => (c u : Int))]
  have hev : (2 : Int) ∣ sumInt (2 ^ r) (fun u => (c u : Int) * (c (u ^^^ d) : Int)) := by
    apply two_dvd_sumInt_involution (2 ^ r) (fun u => u ^^^ d) _
    · intro u hu; exact xor_lt_two_pow hu hd2
    · intro u _; exact xor_cancel_right u d
    · intro u _ hfx
      have : (u ^^^ d) ^^^ u = u ^^^ u := by rw [hfx]
      rw [Nat.xor_comm u d, xor_cancel_right, Nat.xor_self] at this; omega
    · intro u _; rw [xor_cancel_right, Int.mul_comm]
  rcases hev with ⟨q, hq⟩; rw [hq]; omega

/-- Exact 4-slice identities for `y ∈ {0, d, Q2 - 1, d ^^^ (Q2 - 1)}` (`k ≥ 7, 1 ≤ d ≤ Q2 - 2`)! -/
theorem slices_4_props (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 4) - 2) :
    let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4)
    (∀ u, u < H → bp_fn k d u u = 0) ∧
    (sumInt H (fun u => bm_fn k d u u * bm_fn k d u u) / 8) % 2 = 1 ∧
    (∀ u, u < H → bm_fn k d u (u ^^^ d) = 0) ∧
    ((∀ u, u < H → a_fn k d u (u ^^^ d) = 0) ∨ (∀ u, u < H → bp_fn k d u (u ^^^ d) = 0)) ∧
    (∀ u, u < H → bm_fn k d u (u ^^^ (Q2 - 1)) = 0) ∧
    (sumInt H (fun u => a_fn k d u (u ^^^ (Q2 - 1)) * a_fn k d u (u ^^^ (Q2 - 1))) / 8) % 2 = 1 ∧
    (∀ u, u < H → a_fn k d u (u ^^^ (d ^^^ (Q2 - 1))) * a_fn k d u (u ^^^ (d ^^^ (Q2 - 1))) = 1) := by
  dsimp only
  let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4); let Q1 := 2 ^ (k - 5)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2Q1 : Q2 = 2 * Q1 := by
    show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ1ge4 : Q1 ≥ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k - 5)
  have hQ2lt : Q2 < H := by omega
  have hd_lt_Q2 : d < Q2 := by omega
  have hd_lt_H : d < H := by omega
  have hQ2m1_lt : Q2 - 1 < Q2 := by omega
  have hHm1_lt : H - 1 < H := by omega
  have hkm3 : k - 1 - 2 = k - 3 := by omega
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hprops := a_bp_bm_props k d hk hd_lt_Q2
  dsimp only at hprops
  -- Helper: `Q2 ^^^ (Q2 - 1) = H - 1`
  have hQ_xor_Qm1 : Q2 ^^^ (Q2 - 1) = H - 1 := by
    have := xor_add_mul_pow (r := k - 4) (a1 := Q2 - 1) (b1 := 0) (a2 := 0) (b2 := 1) hQ2m1_lt (Nat.two_pow_pos _)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.xor_zero, Nat.zero_xor] at this
    rw [Nat.xor_comm]; show (Q2 - 1) ^^^ Q2 = H - 1
    rw [show (Q2 - 1) ^^^ Q2 = (Q2 - 1) + Q2 from this]; omega
  -- Helper: `b_sq (k - 1)` is ODD (`sum_{u < Q1} multBit (k - 2) u u % 2 = 1`)
  have hbsq_odd : sumInt Q1 (fun u => (multBit (k - 2) u u : Int)) % 2 = 1 := by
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
  -- Helper: `sum_{u < H} f u = 2 * sum_{u < Q2} f u` for `Q2`-invariant `f`
  have hfold_Q2 : ∀ f : Nat → Int, (∀ u, u < Q2 → f (u + Q2) = f u) →
      sumInt H f = 2 * sumInt Q2 f := by
    intro f hf; rw [hH2Q, sumInt_double, sumInt_add]
    have h2 : sumInt Q2 (fun i => f (Q2 + i)) = sumInt Q2 f :=
      sumInt_congr (fun i hi => by rw [Nat.add_comm]; exact hf i hi)
    rw [h2]; omega
  -- Helper: `multBit (k - 2) u u` flips under `u ↦ u ^^^ Q2` and is invariant under `u ↦ u ^^^ (H - 1)`
  have hc_Q2 : ∀ u, u < H → multBit (k - 2) (u ^^^ Q2) (u ^^^ Q2) = (multBit (k - 2) u u + 1) % 2 := by
    intro u hu
    have hm : (multBit (k - 2) u u + multBit (k - 2) (u ^^^ Q2) (u ^^^ Q2)) % 2 =
        (1 + u % 2 + u % 2 + bit (k - 4) u + bit (k - 4) u) % 2 := multBit_xor_Q2_Q2 k u u hk hu hu
    have h1 : multBit (k - 2) u u < 2 := b_bit_lt2 _ _
    have h2 : multBit (k - 2) (u ^^^ Q2) (u ^^^ Q2) < 2 := b_bit_lt2 _ _
    omega
  have hc_Hm1 : ∀ u, u < H → multBit (k - 2) (u ^^^ (H - 1)) (u ^^^ (H - 1)) = multBit (k - 2) u u := by
    intro u hu
    have h1 := (multBit_complement_left (k - 1) u (u ^^^ (H - 1)) (by omega) (by rw [hkm3]; exact hu)).1
    have h2 := (multBit_complement_left (k - 1) u u (by omega) (by rw [hkm3]; exact hu)).1
    rw [hkm2, hkm3] at h1 h2
    rw [h1, multBit_symm (k - 2) u (u ^^^ (H - 1)), h2]
  -- Slice 0 (`y = 0`):
  have hSl0_P : ∀ u, u < H → bp_fn k d u u = 0 := by
    intro u hu; unfold bp_fn; rw [(a_b_xor_Q2_props k d u u hk hd_lt_Q2 hu hu).2.2 rfl]; omega
  have hSl0_Modd : (sumInt H (fun u => bm_fn k d u u * bm_fn k d u u) / 8) % 2 = 1 := by
    let c : Nat → Nat := fun u => multBit (k - 2) u u
    have hbm_sq : ∀ u, u < H → bm_fn k d u u * bm_fn k d u u =
        if (c u + c (u ^^^ d)) % 2 = 1 - d % 2 then 1 else 0 := by
      intro u hu
      have h1 := hSl0_P u hu; have hp4 := (hprops.1 u u hu hu).2.2.2.1
      have ha_sq : a_fn k d u u * a_fn k d u u = if (c u + c (u ^^^ d)) % 2 = d % 2 then 1 else 0 := by
        unfold a_fn Fmode; rw [hkm2]; dsimp only [c]
        split
        · rcases signBit_cases _ with s | s <;> rw [s] <;> rfl
        · rfl
      rw [h1, Int.zero_mul, Int.add_zero, ha_sq] at hp4
      have hpar : (c u + c (u ^^^ d)) % 2 = 0 ∨ (c u + c (u ^^^ d)) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hd01 : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hpar with h | h <;> rcases hd01 with hd' | hd' <;>
        simp only [h, hd', Nat.sub_zero, Nat.sub_self, ↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide] at hp4 ⊢ <;> omega
    -- Show `sum_{u < Q2} ((c u + c (u ^^^ d)) % 2) % 8 = 4`!
    have hc_Qm1 : ∀ u, u < Q2 → c (u ^^^ (Q2 - 1)) = (c u + 1) % 2 := by
      intro u hu
      have heq : u ^^^ (Q2 - 1) = (u ^^^ Q2) ^^^ (H - 1) := by
        rw [← hQ_xor_Qm1, Nat.xor_assoc u Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1),
            Nat.xor_self, Nat.zero_xor]
      dsimp only [c]; rw [heq, hc_Hm1 _ (xor_lt_two_pow (by omega) hQ2lt), hc_Q2 u (by omega)]
    have hdiff_Q2 : ∀ u, u < Q2 →
        ((c (u + Q2) + c ((u + Q2) ^^^ d)) % 2 : Nat) = (c u + c (u ^^^ d)) % 2 := by
      intro u hu
      have huq : u + Q2 = u ^^^ Q2 := by
        have := xor_add_mul_pow (r := k - 4) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) hu (Nat.two_pow_pos _)
        simpa [Q2] using this.symm
      have hcomm : (u ^^^ Q2) ^^^ d = (u ^^^ d) ^^^ Q2 := by rw [Nat.xor_assoc, Nat.xor_comm Q2 d, ← Nat.xor_assoc]
      dsimp only [c]; rw [huq, hcomm, hc_Q2 u (by omega), hc_Q2 (u ^^^ d) (xor_lt_two_pow (by omega) hd_lt_H)]; omega
    have hsum_Q2_mod8 : sumInt Q2 (fun u => (((c u + c (u ^^^ d)) % 2 : Nat) : Int)) % 8 = 4 := by
      by_cases hdQ1 : d < Q1
      · have hfold_Q1 : sumInt Q2 (fun u => (((c u + c (u ^^^ d)) % 2 : Nat) : Int)) =
            2 * sumInt Q1 (fun u => (((c u + c (u ^^^ d)) % 2 : Nat) : Int)) := by
          conv => lhs; arg 1; rw [hQ2Q1]
          rw [sumInt_double, sumInt_add]
          have h1 : sumInt Q1 (fun i => (((c (Q1 + i) + c ((Q1 + i) ^^^ d)) % 2 : Nat) : Int)) =
              sumInt Q1 (fun i => (((c (Q1 - 1 - i) + c ((Q1 - 1 - i) ^^^ d)) % 2 : Nat) : Int)) := by
            apply sumInt_congr; intro i hi
            have hsub : (Q1 - 1 - i) ^^^ (Q2 - 1) = Q1 + i := by
              rw [xor_pow_sub_one_eq_sub (by show Q1 - 1 - i < 2 ^ (k - 4); omega)]; omega
            have hcomm : ((Q1 - 1 - i) ^^^ (Q2 - 1)) ^^^ d = ((Q1 - 1 - i) ^^^ d) ^^^ (Q2 - 1) := by
              rw [Nat.xor_assoc, Nat.xor_comm (Q2 - 1) d, ← Nat.xor_assoc]
            rw [← hsub, hcomm, hc_Qm1 _ (by omega), hc_Qm1 _ (xor_lt_two_pow (by omega) hd_lt_Q2)]; omega
          have h2 : sumInt Q1 (fun i => (((c (Q1 - 1 - i) + c ((Q1 - 1 - i) ^^^ d)) % 2 : Nat) : Int)) =
              sumInt Q1 (fun i => (((c i + c (i ^^^ d)) % 2 : Nat) : Int)) :=
            (sumInt_bij' (n := Q1) (f := fun i => (((c i + c (i ^^^ d)) % 2 : Nat) : Int))
              (fun i => Q1 - 1 - i) (fun i => Q1 - 1 - i)
              (fun i hi => by omega) (fun i hi => by omega)
              (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
          rw [h1, h2]; omega
        rw [hfold_Q1]
        have hm4 : sumInt Q1 (fun u => (((c u + c (u ^^^ d)) % 2 : Nat) : Int)) % 4 = 2 :=
          odd_sum_xor_diff_mod4 (k - 5) d c hd1 hdQ1 (fun u _ => b_bit_lt2 _ _) hbsq_odd
        omega
      · let d' := d ^^^ (Q2 - 1)
        have hd'_eq : d' = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt_Q2
        have hd'1 : 1 ≤ d' := by omega
        have hd'Q1 : d' < Q1 := by omega
        have hd'_lt_Q2 : d' < Q2 := by omega
        have hcomp_pt : ∀ u, u < Q2 →
            (((c u + c (u ^^^ d)) % 2 : Nat) : Int) = 1 - (((c u + c (u ^^^ d')) % 2 : Nat) : Int) := by
          intro u hu
          have heq : u ^^^ d = (u ^^^ d') ^^^ (Q2 - 1) := by
            dsimp only [d']; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [heq, hc_Qm1 (u ^^^ d') (xor_lt_two_pow hu hd'_lt_Q2)]; omega
        rw [sumInt_congr hcomp_pt, sumInt_sub, sumInt_const, Int.mul_one]
        have hfold_Q1 : sumInt Q2 (fun u => (((c u + c (u ^^^ d')) % 2 : Nat) : Int)) =
            2 * sumInt Q1 (fun u => (((c u + c (u ^^^ d')) % 2 : Nat) : Int)) := by
          conv => lhs; arg 1; rw [hQ2Q1]
          rw [sumInt_double, sumInt_add]
          have h1 : sumInt Q1 (fun i => (((c (Q1 + i) + c ((Q1 + i) ^^^ d')) % 2 : Nat) : Int)) =
              sumInt Q1 (fun i => (((c (Q1 - 1 - i) + c ((Q1 - 1 - i) ^^^ d')) % 2 : Nat) : Int)) := by
            apply sumInt_congr; intro i hi
            have hsub : (Q1 - 1 - i) ^^^ (Q2 - 1) = Q1 + i := by
              rw [xor_pow_sub_one_eq_sub (by show Q1 - 1 - i < 2 ^ (k - 4); omega)]; omega
            have hcomm : ((Q1 - 1 - i) ^^^ (Q2 - 1)) ^^^ d' = ((Q1 - 1 - i) ^^^ d') ^^^ (Q2 - 1) := by
              rw [Nat.xor_assoc, Nat.xor_comm (Q2 - 1) d', ← Nat.xor_assoc]
            rw [← hsub, hcomm, hc_Qm1 _ (by omega), hc_Qm1 _ (xor_lt_two_pow (by omega) hd'_lt_Q2)]; omega
          have h2 : sumInt Q1 (fun i => (((c (Q1 - 1 - i) + c ((Q1 - 1 - i) ^^^ d')) % 2 : Nat) : Int)) =
              sumInt Q1 (fun i => (((c i + c (i ^^^ d')) % 2 : Nat) : Int)) :=
            (sumInt_bij' (n := Q1) (f := fun i => (((c i + c (i ^^^ d')) % 2 : Nat) : Int))
              (fun i => Q1 - 1 - i) (fun i => Q1 - 1 - i)
              (fun i hi => by omega) (fun i hi => by omega)
              (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
          rw [h1, h2]; omega
        rw [hfold_Q1]
        have hm4 : sumInt Q1 (fun u => (((c u + c (u ^^^ d')) % 2 : Nat) : Int)) % 4 = 2 :=
          odd_sum_xor_diff_mod4 (k - 5) d' c hd'1 hd'Q1 (fun u _ => b_bit_lt2 _ _) hbsq_odd
        have h8Q2 : 8 ∣ Q2 := ⟨2 ^ (k - 7), by
          show 2 ^ (k - 4) = 8 * 2 ^ (k - 7); have h : k - 4 = 3 + (k - 7) := by omega
          conv => lhs; rw [h, Nat.pow_add]⟩
        rcases h8Q2 with ⟨q8, hq8⟩
        have hQ2_int : (Q2 : Int) = 8 * (q8 : Int) := by rw [hq8]; push_cast; rfl
        rw [hQ2_int]; omega
    rw [sumInt_congr hbm_sq]
    have h16H : 16 ∣ H := ⟨2 ^ (k - 7), by
      show 2 ^ (k - 3) = 16 * 2 ^ (k - 7); have h : k - 3 = 4 + (k - 7) := by omega
      conv => lhs; rw [h, Nat.pow_add]⟩
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1'
    · have hpt : ∀ u, u < H → (if (c u + c (u ^^^ d)) % 2 = 1 - d % 2 then (1 : Int) else 0) =
          (((c u + c (u ^^^ d)) % 2 : Nat) : Int) := fun u _ => by rw [hd0]; omega
      rw [sumInt_congr hpt, hfold_Q2 _ (fun u hu => by exact congrArg (fun n : Nat => (n : Int)) (hdiff_Q2 u hu))]
      omega
    · have hpt : ∀ u, u < H → (if (c u + c (u ^^^ d)) % 2 = 1 - d % 2 then (1 : Int) else 0) =
          1 - (((c u + c (u ^^^ d)) % 2 : Nat) : Int) := fun u _ => by rw [hd1']; omega
      rw [sumInt_congr hpt, sumInt_sub, sumInt_const, Int.mul_one,
          hfold_Q2 _ (fun u hu => by exact congrArg (fun n : Nat => (n : Int)) (hdiff_Q2 u hu))]
      rcases h16H with ⟨q16, hq16⟩
      have hH_int : (H : Int) = 16 * (q16 : Int) := by rw [hq16]; push_cast; rfl
      rw [hH_int]; omega
  -- Slice 1 (`y = d`):
  have hSl1 : (∀ u, u < H → bm_fn k d u (u ^^^ d) = 0) ∧
      ((∀ u, u < H → a_fn k d u (u ^^^ d) = 0) ∨ (∀ u, u < H → bp_fn k d u (u ^^^ d) = 0)) := by
    have hF_d : ∀ u, Fmode (k - 1) d d 0 0 u (u ^^^ d) = 1 ∧ Fmode (k - 1) d d 0 1 u (u ^^^ d) = 0 := by
      intro u; unfold Fmode; dsimp only; rw [hkm2, xor_cancel_right, multBit_symm (k - 2) (u ^^^ d) u, multBit_symm (k - 1) (u ^^^ d) u]
      have h0 : (multBit (k - 2) u (u ^^^ d) + multBit (k - 2) u (u ^^^ d)) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, Nat.zero_mul, Nat.add_zero, show (0 = 1) = False by decide]
      exact ⟨by unfold signBit; split; rfl; omega, trivial⟩
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1'
    · refine ⟨fun u _ => ?_, Or.inr (fun u _ => ?_)⟩
      · unfold bm_fn b_fn; rw [hd0, Nat.sub_zero]
        have hcomm : (u ^^^ d) ^^^ Q2 = (u ^^^ Q2) ^^^ d := by rw [Nat.xor_assoc, Nat.xor_comm d Q2, ← Nat.xor_assoc]
        change (signBit (u % 2 + (u ^^^ d) % 2) * Fmode (k - 1) d d 0 1 u (u ^^^ d) -
          signBit ((u ^^^ Q2) % 2 + ((u ^^^ d) ^^^ Q2) % 2) * Fmode (k - 1) d d 0 1 (u ^^^ Q2) ((u ^^^ d) ^^^ Q2)) / 2 = 0
        rw [hcomm, (hF_d u).2, (hF_d (u ^^^ Q2)).2]; simp
      · unfold bp_fn b_fn; rw [hd0, Nat.sub_zero]
        have hcomm : (u ^^^ d) ^^^ Q2 = (u ^^^ Q2) ^^^ d := by rw [Nat.xor_assoc, Nat.xor_comm d Q2, ← Nat.xor_assoc]
        change (signBit (u % 2 + (u ^^^ d) % 2) * Fmode (k - 1) d d 0 1 u (u ^^^ d) +
          signBit ((u ^^^ Q2) % 2 + ((u ^^^ d) ^^^ Q2) % 2) * Fmode (k - 1) d d 0 1 (u ^^^ Q2) ((u ^^^ d) ^^^ Q2)) / 2 = 0
        rw [hcomm, (hF_d u).2, (hF_d (u ^^^ Q2)).2]; simp
    · refine ⟨fun u _ => ?_, Or.inl (fun u _ => ?_)⟩
      · unfold bm_fn b_fn; rw [hd1', Nat.sub_self]
        have hcomm : (u ^^^ d) ^^^ Q2 = (u ^^^ Q2) ^^^ d := by rw [Nat.xor_assoc, Nat.xor_comm d Q2, ← Nat.xor_assoc]
        change (signBit (u % 2 + (u ^^^ d) % 2) * Fmode (k - 1) d d 0 0 u (u ^^^ d) -
          signBit ((u ^^^ Q2) % 2 + ((u ^^^ d) ^^^ Q2) % 2) * Fmode (k - 1) d d 0 0 (u ^^^ Q2) ((u ^^^ d) ^^^ Q2)) / 2 = 0
        rw [hcomm, (hF_d u).1, (hF_d (u ^^^ Q2)).1, Int.mul_one, Int.mul_one]
        have hs : ∀ x, signBit (x % 2 + (x ^^^ d) % 2) = -1 := fun x => by
          rw [xor_mod2_b, hd1']; unfold signBit; split <;> omega
        rw [hs u, hs (u ^^^ Q2)]; rfl
      · unfold a_fn; rw [hd1']; exact (hF_d u).2
  -- Slice 2 (`y = Q2 - 1`):
  have hSl2_M : ∀ u, u < H → bm_fn k d u (u ^^^ (Q2 - 1)) = 0 := by
    intro u hu
    have hv_lt : u ^^^ (Q2 - 1) < H := xor_lt_two_pow hu (by omega)
    have h1 : (u ^^^ (Q2 - 1)) ^^^ Q2 = u ^^^ (H - 1) := by rw [Nat.xor_assoc, Nat.xor_comm (Q2 - 1) Q2, hQ_xor_Qm1]
    have hstep := (hprops.2.2.2 u (u ^^^ (Q2 - 1)) hu hv_lt).2.2.2.1
    rw [h1] at hstep
    have hsym := (hprops.2.2.2 (u ^^^ Q2) (u ^^^ (H - 1)) (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow hu hHm1_lt)).2.2.2.2
    have hbar := (hprops.2.2.2 (u ^^^ (H - 1)) (u ^^^ Q2) (xor_lt_two_pow hu hHm1_lt) (xor_lt_two_pow hu hQ2lt)).1
    rw [xor_cancel_right] at hbar
    have hbar2 := (hprops.2.2.2 u (u ^^^ Q2) hu (xor_lt_two_pow hu hQ2lt)).2.1
    have heq2 : (u ^^^ Q2) ^^^ (H - 1) = u ^^^ (Q2 - 1) := by
      rw [← hQ_xor_Qm1, Nat.xor_assoc u Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1),
          Nat.xor_self, Nat.zero_xor]
    rw [heq2] at hbar2
    change bm_fn k d (u ^^^ Q2) (u ^^^ (H - 1)) = -bm_fn k d u (u ^^^ (Q2 - 1)) at hstep
    change bm_fn k d (u ^^^ (H - 1)) (u ^^^ Q2) = bm_fn k d (u ^^^ Q2) (u ^^^ (H - 1)) at hsym
    change bm_fn k d u (u ^^^ Q2) = bm_fn k d (u ^^^ (H - 1)) (u ^^^ Q2) at hbar
    change bm_fn k d u (u ^^^ (Q2 - 1)) = bm_fn k d u (u ^^^ Q2) at hbar2
    omega
  have hSl2_Aodd : (sumInt H (fun u => a_fn k d u (u ^^^ (Q2 - 1)) * a_fn k d u (u ^^^ (Q2 - 1))) / 8) % 2 = 1 := by
    let c2 : Nat → Nat := fun u => multBit (k - 2) u (u ^^^ (Q2 - 1))
    have ha_sq : ∀ u, u < H → a_fn k d u (u ^^^ (Q2 - 1)) * a_fn k d u (u ^^^ (Q2 - 1)) =
        if (c2 u + c2 (u ^^^ d)) % 2 = d % 2 then 1 else 0 := by
      intro u _
      unfold a_fn Fmode; rw [hkm2]; dsimp only [c2]
      have hcomm : (u ^^^ (Q2 - 1)) ^^^ d = (u ^^^ d) ^^^ (Q2 - 1) := by
        rw [Nat.xor_assoc, Nat.xor_comm (Q2 - 1) d, ← Nat.xor_assoc]
      rw [hcomm]; split
      · rcases signBit_cases _ with s | s <;> rw [s] <;> rfl
      · rfl
    have hc2_Qm1 : ∀ u, c2 (u ^^^ (Q2 - 1)) = c2 u := fun u => by
      dsimp only [c2]; rw [xor_cancel_right, multBit_symm]
    have hc2_Q2 : ∀ u, u < H → c2 (u ^^^ Q2) = c2 u := by
      intro u hu
      have h1 : (u ^^^ Q2) ^^^ (Q2 - 1) = u ^^^ (H - 1) := by rw [Nat.xor_assoc, hQ_xor_Qm1]
      dsimp only [c2]; rw [h1]
      have hL := (multBit_complement_left (k - 1) u (u ^^^ Q2) (by omega) (by rw [hkm3]; exact hu)).1
      rw [hkm2, hkm3] at hL; rw [multBit_symm (k - 2) (u ^^^ Q2) (u ^^^ (H - 1)), hL]
      have hR := (multBit_complement_left (k - 1) (u ^^^ (Q2 - 1)) u (by omega) (by rw [hkm3]; exact xor_lt_two_pow hu (by omega))).1
      rw [hkm2, hkm3] at hR
      have h3 : (u ^^^ (Q2 - 1)) ^^^ (H - 1) = u ^^^ Q2 := by
        rw [← hQ_xor_Qm1, Nat.xor_assoc u (Q2 - 1) (Q2 ^^^ (Q2 - 1)), Nat.xor_comm Q2 (Q2 - 1),
            ← Nat.xor_assoc (Q2 - 1) (Q2 - 1) Q2, Nat.xor_self, Nat.zero_xor]
      rw [h3] at hR; rw [multBit_symm (k - 2) u (u ^^^ Q2), hR, multBit_symm]
    have hc2_formula : ∀ u, u < Q1 →
        c2 u = (multBit (k - 2) u u + multBit (k - 3) u u + u % 2) % 2 := by
      intro u hu
      have huQ2 : u < Q2 := by omega
      have hxor_sub : u ^^^ (Q2 - 1) = Q2 - 1 - u := xor_pow_sub_one_eq_sub huQ2
      dsimp only [c2]; rw [hxor_sub]
      let X := (2 * u + 1) * (2 * u + 1)
      let Y := (2 * u + 1) * (2 * (Q2 - 1 - u) + 1)
      have hsumXY : X + Y = 2 ^ (k - 3) * (2 * u + 1) := by
        dsimp only [X, Y]
        have h2Q : 2 * Q2 = 2 ^ (k - 3) := hH2Q.symm
        have hlin : (2 * u + 1) + (2 * (Q2 - 1 - u) + 1) = 2 * Q2 := by omega
        rw [← Nat.mul_add, hlin, h2Q, Nat.mul_comm]
      have hXodd : X % 2 = 1 := by
        dsimp only [X]; have h1 : (2 * u + 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1]
      have h2pos : 0 < 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
      have hXmod_pos : 0 < X % 2 ^ (k - 3) := by
        have hmod2 : (X % 2 ^ (k - 3)) % 2 = X % 2 := Nat.mod_mod_of_dvd X ⟨Q2, hH2Q⟩
        omega
      let q := X / 2 ^ (k - 3); let r := X % 2 ^ (k - 3)
      have hX_eq : X = 2 ^ (k - 3) * q + r := (Nat.div_add_mod X (2 ^ (k - 3))).symm
      have hr_lt : r < 2 ^ (k - 3) := Nat.mod_lt X h2pos
      have hq_le : q ≤ 2 * u := by
        have hlt : 2 ^ (k - 3) * q < 2 ^ (k - 3) * (2 * u + 1) := by omega
        have := Nat.lt_of_mul_lt_mul_left hlt; omega
      have hY_eq : Y = 2 ^ (k - 3) * (2 * u - q) + (2 ^ (k - 3) - r) := by
        have h1 : 2 ^ (k - 3) * (2 * u + 1) = 2 ^ (k - 3) * (2 * u - q) + 2 ^ (k - 3) * q + 2 ^ (k - 3) := by
          rw [← Nat.mul_add, show 2 * u - q + q = 2 * u by omega, Nat.mul_add, Nat.mul_one]
        omega
      have hY_div : Y / 2 ^ (k - 3) = 2 * u - q := by
        rw [hY_eq, Nat.mul_add_div h2pos, Nat.div_eq_of_lt (by omega : 2 ^ (k - 3) - r < 2 ^ (k - 3)), Nat.add_zero]
      have hdiv_step : ∀ n, n / 2 ^ (k - 2) = (n / 2 ^ (k - 3)) / 2 := fun n => by
        have : 2 ^ (k - 2) = 2 ^ (k - 3) * 2 := by
          have h : k - 2 = (k - 3) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ]
        rw [this, Nat.div_div_eq_div_mul]
      unfold multBit bit
      change (Y / 2 ^ (k - 2)) % 2 = ((X / 2 ^ (k - 2)) % 2 + (X / 2 ^ (k - 3)) % 2 + u % 2) % 2
      rw [hdiv_step Y, hdiv_step X, hY_div]
      change (2 * u - q) / 2 % 2 = (q / 2 % 2 + q % 2 + u % 2) % 2
      omega
    have hc2_odd : sumInt Q1 (fun u => (c2 u : Int)) % 2 = 1 := by
      have hmod : sumInt Q1 (fun u => (c2 u : Int)) % 2 =
          sumInt Q1 (fun u => (multBit (k - 2) u u : Int) + (multBit (k - 3) u u : Int) + ((u % 2 : Nat) : Int)) % 2 := by
        have hmod_sum : ∀ n (f g : Nat → Int), (∀ u, u < n → f u % 2 = g u % 2) →
            sumInt n f % 2 = sumInt n g % 2 := by
          intro n f g hfg
          have hdvd : (2 : Int) ∣ (sumInt n f - sumInt n g) := by
            rw [← sumInt_sub]
            induction n with
            | zero => exact ⟨0, rfl⟩
            | succ m ih =>
              rw [sumInt_succ]
              have h1 := ih (fun u hu => hfg u (by omega))
              have h2 := hfg m (by omega)
              rcases h1 with ⟨a, ha⟩; exact ⟨a + (f m - g m) / 2, by omega⟩
          rcases hdvd with ⟨q, hq⟩; omega
        exact hmod_sum Q1 _ _ (fun u hu => by rw [hc2_formula u hu]; omega)
      rw [hmod, sumInt_add, sumInt_add]
      have hQ1_4 : 4 ∣ Q1 := ⟨2 ^ (k - 7), by
        show 2 ^ (k - 5) = 4 * 2 ^ (k - 7); have h : k - 5 = 2 + (k - 7) := by omega
        conv => lhs; rw [h, Nat.pow_add]⟩
      have hu2_ev : (2 : Int) ∣ sumInt Q1 (fun u => ((u % 2 : Nat) : Int)) := by
        have h1 : ∀ n : Nat, sumInt (2 * n) (fun u => ((u % 2 : Nat) : Int)) = (n : Int) := by
          intro n; induction n with
          | zero => rfl
          | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sumInt_succ, sumInt_succ, ih]
            have h0 : (2 * m) % 2 = 0 := by omega
            have h1' : (2 * m + 1) % 2 = 1 := by omega
            rw [h0, h1']; omega
        rcases hQ1_4 with ⟨q, hq⟩; rw [show Q1 = 2 * (2 * q) by omega, h1 (2 * q)]; exact ⟨q, by omega⟩
      have hm3_ev : (2 : Int) ∣ sumInt Q1 (fun u => (multBit (k - 3) u u : Int)) := by
        have hflip : ∀ u, u < Q1 → multBit (k - 3) (Q1 - 1 - u) (Q1 - 1 - u) = (multBit (k - 3) u u + 1) % 2 := by
          intro u hu
          have h4Q1 : 4 * Q1 = 2 ^ (k - 3) := by
            show 4 * 2 ^ (k - 5) = 2 ^ (k - 3); have h : k - 3 = 2 + (k - 5) := by omega
            conv => rhs; rw [h, Nat.pow_add]
          have hsq : (2 * (Q1 - 1 - u) + 1) * (2 * (Q1 - 1 - u) + 1) + 2 ^ (k - 3) * (2 * u + 1) =
              (2 * u + 1) * (2 * u + 1) + 2 ^ (k - 3) * Q1 := by
            have hlin : 2 * (Q1 - 1 - u) + 1 + (2 * u + 1) = 2 * Q1 := by omega
            rw [← h4Q1]; exact b_ring_sq_comp _ _ Q1 hlin
          have hQ1_ev : Q1 % 2 = 0 := by rcases hQ1_4 with ⟨q, hq⟩; omega
          have hdiv := congrArg (fun n => n / 2 ^ (k - 3)) hsq
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)] at hdiv
          unfold multBit bit; omega
        have h2s : 2 * sumInt Q1 (fun u => (multBit (k - 3) u u : Int)) = (Q1 : Int) := by
          have hrev : sumInt Q1 (fun u => (multBit (k - 3) (Q1 - 1 - u) (Q1 - 1 - u) : Int)) =
              sumInt Q1 (fun u => (multBit (k - 3) u u : Int)) :=
            (sumInt_bij' (n := Q1) (f := fun u => (multBit (k - 3) u u : Int))
              (fun i => Q1 - 1 - i) (fun i => Q1 - 1 - i)
              (fun i hi => by omega) (fun i hi => by omega)
              (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
          have hsum1 : sumInt Q1 (fun u => (multBit (k - 3) u u : Int)) +
              sumInt Q1 (fun u => (multBit (k - 3) (Q1 - 1 - u) (Q1 - 1 - u) : Int)) = (Q1 : Int) := by
            rw [← sumInt_add]
            have hpt : ∀ u, u < Q1 → (multBit (k - 3) u u : Int) + (multBit (k - 3) (Q1 - 1 - u) (Q1 - 1 - u) : Int) = 1 := by
              intro u hu; rw [hflip u hu]; have := b_bit_lt2 (k - 3) ((2 * u + 1) * (2 * u + 1)); unfold multBit; omega
            rw [sumInt_congr hpt, sumInt_const, Int.mul_one]
          rw [hrev] at hsum1; omega
        rcases hQ1_4 with ⟨q, hq⟩; exact ⟨q, by omega⟩
      rcases hu2_ev with ⟨q1, hq1⟩; rcases hm3_ev with ⟨q2, hq2⟩; rw [hq1, hq2]; omega
    have hsum_c2_mod8 : sumInt Q2 (fun u => (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int)) % 8 = 4 := by
      have hfold_Q1 : ∀ d1, d1 < Q1 →
          sumInt Q2 (fun u => (((c2 u + c2 (u ^^^ d1)) % 2 : Nat) : Int)) =
          2 * sumInt Q1 (fun u => (((c2 u + c2 (u ^^^ d1)) % 2 : Nat) : Int)) := by
        intro d1 hd1_lt
        conv => lhs; arg 1; rw [hQ2Q1]
        rw [sumInt_double, sumInt_add]
        have h1 : sumInt Q1 (fun i => (((c2 (Q1 + i) + c2 ((Q1 + i) ^^^ d1)) % 2 : Nat) : Int)) =
            sumInt Q1 (fun i => (((c2 (Q1 - 1 - i) + c2 ((Q1 - 1 - i) ^^^ d1)) % 2 : Nat) : Int)) := by
          apply sumInt_congr; intro i hi
          have hsub : (Q1 - 1 - i) ^^^ (Q2 - 1) = Q1 + i := by
            rw [xor_pow_sub_one_eq_sub (by show Q1 - 1 - i < 2 ^ (k - 4); omega)]; omega
          have hcomm : ((Q1 - 1 - i) ^^^ (Q2 - 1)) ^^^ d1 = ((Q1 - 1 - i) ^^^ d1) ^^^ (Q2 - 1) := by
            rw [Nat.xor_assoc, Nat.xor_comm (Q2 - 1) d1, ← Nat.xor_assoc]
          rw [← hsub, hcomm, hc2_Qm1, hc2_Qm1]
        have h2 : sumInt Q1 (fun i => (((c2 (Q1 - 1 - i) + c2 ((Q1 - 1 - i) ^^^ d1)) % 2 : Nat) : Int)) =
            sumInt Q1 (fun i => (((c2 i + c2 (i ^^^ d1)) % 2 : Nat) : Int)) :=
          (sumInt_bij' (n := Q1) (f := fun i => (((c2 i + c2 (i ^^^ d1)) % 2 : Nat) : Int))
            (fun i => Q1 - 1 - i) (fun i => Q1 - 1 - i)
            (fun i hi => by omega) (fun i hi => by omega)
            (fun i hi => by omega) (fun i hi => by omega) (fun _ _ => rfl)).symm
        rw [h1, h2]; omega
      by_cases hdQ1 : d < Q1
      · rw [hfold_Q1 d hdQ1]
        have hm4 : sumInt Q1 (fun u => (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int)) % 4 = 2 :=
          odd_sum_xor_diff_mod4 (k - 5) d c2 hd1 hdQ1 (fun u _ => b_bit_lt2 _ _) hc2_odd
        omega
      · let d' := d ^^^ (Q2 - 1)
        have hd'_eq : d' = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt_Q2
        have hd'1 : 1 ≤ d' := by omega
        have hd'Q1 : d' < Q1 := by omega
        have hpt : ∀ u, u < Q2 → (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int) =
            (((c2 u + c2 (u ^^^ d')) % 2 : Nat) : Int) := by
          intro u _
          have heq : u ^^^ d = (u ^^^ d') ^^^ (Q2 - 1) := by
            dsimp only [d']; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [heq, hc2_Qm1]
        rw [sumInt_congr hpt, hfold_Q1 d' hd'Q1]
        have hm4 : sumInt Q1 (fun u => (((c2 u + c2 (u ^^^ d')) % 2 : Nat) : Int)) % 4 = 2 :=
          odd_sum_xor_diff_mod4 (k - 5) d' c2 hd'1 hd'Q1 (fun u _ => b_bit_lt2 _ _) hc2_odd
        omega
    have hc2_diff_Q2 : ∀ u, u < Q2 →
        (((c2 (u + Q2) + c2 ((u + Q2) ^^^ d)) % 2 : Nat) : Int) = (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int) := by
      intro u hu
      have huq : u + Q2 = u ^^^ Q2 := by
        have := xor_add_mul_pow (r := k - 4) (a1 := u) (b1 := 0) (a2 := 0) (b2 := 1) hu (Nat.two_pow_pos _)
        simpa [Q2] using this.symm
      have hcomm : (u ^^^ Q2) ^^^ d = (u ^^^ d) ^^^ Q2 := by rw [Nat.xor_assoc, Nat.xor_comm Q2 d, ← Nat.xor_assoc]
      rw [huq, hcomm, hc2_Q2 u (by omega), hc2_Q2 (u ^^^ d) (xor_lt_two_pow (by omega) hd_lt_H)]
    rw [sumInt_congr ha_sq]
    have h16H : 16 ∣ H := ⟨2 ^ (k - 7), by
      show 2 ^ (k - 3) = 16 * 2 ^ (k - 7); have h : k - 3 = 4 + (k - 7) := by omega
      conv => lhs; rw [h, Nat.pow_add]⟩
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1'
    · have hpt : ∀ u, u < H → (if (c2 u + c2 (u ^^^ d)) % 2 = d % 2 then (1 : Int) else 0) =
          1 - (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int) := fun u _ => by rw [hd0]; omega
      rw [sumInt_congr hpt, sumInt_sub, sumInt_const, Int.mul_one, hfold_Q2 _ hc2_diff_Q2]
      rcases h16H with ⟨q16, hq16⟩
      have hH_int : (H : Int) = 16 * (q16 : Int) := by rw [hq16]; push_cast; rfl
      rw [hH_int]; omega
    · have hpt : ∀ u, u < H → (if (c2 u + c2 (u ^^^ d)) % 2 = d % 2 then (1 : Int) else 0) =
          (((c2 u + c2 (u ^^^ d)) % 2 : Nat) : Int) := fun u _ => by rw [hd1']; omega
      rw [sumInt_congr hpt, hfold_Q2 _ hc2_diff_Q2]; omega
  -- Slice 3 (`y = d ^^^ (Q2 - 1)`):
  have hSl3_A : ∀ u, u < H → a_fn k d u (u ^^^ (d ^^^ (Q2 - 1))) * a_fn k d u (u ^^^ (d ^^^ (Q2 - 1))) = 1 := by
    intro u hu
    unfold a_fn Fmode; rw [hkm2]
    have hcond : (multBit (k - 2) u (u ^^^ (d ^^^ (Q2 - 1))) +
        multBit (k - 2) (u ^^^ d) ((u ^^^ (d ^^^ (Q2 - 1))) ^^^ d)) % 2 = d % 2 := by
      have h1 : u ^^^ (d ^^^ (Q2 - 1)) = (u ^^^ d ^^^ Q2) ^^^ (H - 1) := by
        rw [← hQ_xor_Qm1, Nat.xor_assoc (u ^^^ d) Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1),
            Nat.xor_self, Nat.zero_xor, Nat.xor_assoc]
      have h2 : (u ^^^ (d ^^^ (Q2 - 1))) ^^^ d = (u ^^^ Q2) ^^^ (H - 1) := by
        rw [h1, Nat.xor_assoc (u ^^^ d ^^^ Q2) (H - 1) d, Nat.xor_comm (H - 1) d, ← Nat.xor_assoc (u ^^^ d ^^^ Q2) d (H - 1),
            Nat.xor_assoc (u ^^^ d) Q2 d, Nat.xor_comm Q2 d, ← Nat.xor_assoc (u ^^^ d) d Q2, xor_cancel_right]
      have huq_lt : u ^^^ Q2 < H := xor_lt_two_pow hu hQ2lt
      have hudq_lt : u ^^^ d ^^^ Q2 < H := xor_lt_two_pow (xor_lt_two_pow hu hd_lt_H) hQ2lt
      have hm1 : multBit (k - 2) u (u ^^^ (d ^^^ (Q2 - 1))) = multBit (k - 2) u (u ^^^ d ^^^ Q2) := by
        rw [h1, multBit_symm]
        have hc := (multBit_complement_left (k - 1) (u ^^^ d ^^^ Q2) u (by omega) (by rw [hkm3]; exact hudq_lt)).1
        rw [hkm2, hkm3] at hc; rw [hc, multBit_symm]
      have hm2 : multBit (k - 2) (u ^^^ d) ((u ^^^ (d ^^^ (Q2 - 1))) ^^^ d) = multBit (k - 2) (u ^^^ Q2) (u ^^^ d) := by
        rw [h2, multBit_symm]
        have hc := (multBit_complement_left (k - 1) (u ^^^ Q2) (u ^^^ d) (by omega) (by rw [hkm3]; exact huq_lt)).1
        rw [hkm2, hkm3] at hc; rw [hc]
      rw [hm1, hm2]
      have hxor := multBit_xor_Q2_Q2 k u (u ^^^ d ^^^ Q2) hk hu hudq_lt
      dsimp only at hxor; rw [xor_cancel_right] at hxor
      rw [hxor]
      have hQ2_ev : Q2 % 2 = 0 := by
        have : Q2 = 2 * 2 ^ (k - 5) := by
          show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have h : k - 4 = (k - 5) + 1 := by omega
          conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
        omega
      have hpar : (u ^^^ d ^^^ Q2) % 2 = (u % 2 + d % 2) % 2 := by rw [xor_mod2_b, xor_mod2_b, hQ2_ev]; omega
      have hbit : bit (k - 4) (u ^^^ d ^^^ Q2) = (bit (k - 4) u + 1) % 2 := by
        rw [b_bit_xor_eq, b_bit_xor_eq, b_bit_zero_of_lt (k - 4) d hd_lt_Q2, bit_two_pow_self (k - 4)]; omega
      rw [hpar, hbit]; omega
    simp only [hcond, ↓reduceIte]
    rcases signBit_cases _ with s | s <;> rw [s] <;> rfl
  exact ⟨hSl0_P, hSl0_Modd, hSl1.1, hSl1.2, hSl2_M, hSl2_Aodd, hSl3_A⟩

-- ============================================================================
-- SECTION 4 (PART 2): EXPLICIT `F_2`-LINEAR `G_16` BIJECTION, `W4 = A4`,
--                     AND PART (A) VIA `lemma_tau_prod_lhs_mod16`
-- ============================================================================

private theorem bit_eq_iff_testBit (j x : Nat) :
    bit j x = 1 ↔ x.testBit j = true := by
  unfold bit; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

private theorem bit_zero_iff_testBit (j x : Nat) :
    bit j x = 0 ↔ x.testBit j = false := by
  have h1 := bit_eq_iff_testBit j x
  have hlt : bit j x < 2 := b_bit_lt2 j x
  cases h : x.testBit j <;> simp_all <;> omega

private theorem bit_insBit_of_lt {lo hi y : Nat} (hlt : lo < hi) :
    bit lo (insBit hi 0 y) = bit lo y := by
  have h1 := insBit_testBit hi 0 y lo (by decide)
  have hlt' : decide (lo < hi) = true := decide_eq_true hlt
  simp only [hlt, ↓reduceIte] at h1
  have ha := bit_eq_iff_testBit lo (insBit hi 0 y)
  have hb := bit_eq_iff_testBit lo y
  have hlt1 : bit lo (insBit hi 0 y) < 2 := b_bit_lt2 _ _
  have hlt2 : bit lo y < 2 := b_bit_lt2 _ _
  cases hc : y.testBit lo <;> simp_all <;> omega

private theorem bit_dropBit_of_lt {lo hi x : Nat} (hlt : lo < hi) :
    bit lo (dropBit hi x) = bit lo x := by
  have h1 := insBit_testBit hi (bit hi x) (dropBit hi x) lo (b_bit_lt2 hi x)
  rw [insBit_dropBit hi x] at h1
  simp only [hlt, ↓reduceIte] at h1
  have ha := bit_eq_iff_testBit lo (dropBit hi x)
  have hb := bit_eq_iff_testBit lo x
  have hlt1 : bit lo (dropBit hi x) < 2 := b_bit_lt2 _ _
  have hlt2 : bit lo x < 2 := b_bit_lt2 _ _
  cases hc : (dropBit hi x).testBit lo <;> simp_all <;> omega

private theorem dropBit_xor (j a b : Nat) :
    dropBit j (a ^^^ b) = dropBit j a ^^^ dropBit j b := by
  have h := insBit_xor j (bit j a) (dropBit j a) (bit j b) (dropBit j b) (b_bit_lt2 j a) (b_bit_lt2 j b)
  rw [insBit_dropBit, insBit_dropBit] at h
  have hd := congrArg (dropBit j) h
  rw [dropBit_insBit j _ _ (Nat.mod_lt _ (by decide))] at hd
  exact hd

/-- Explicit `F_2`-linear embedding `embU j0 j1 : [0, 2^(m-3)) → [0, 2^(m-1))` inserting 0 at bits `j0, j1`. -/
def embU (j0 j1 x : Nat) : Nat :=
  insBit (max j0 j1) 0 (insBit (min j0 j1) 0 x)

/-- Explicit `F_2`-linear `G_u`-reduction `redU Q2 d j0 j1 u ∈ [0, Q2)` with `bit j0 = bit j1 = 0`. -/
def redU (Q2 d j0 j1 u : Nat) : Nat :=
  let u0 := u % Q2
  let u1 := if bit j0 u0 = 0 then u0 else u0 ^^^ (Q2 - 1)
  if bit j1 u1 = 0 then u1 else u1 ^^^ d

/-- Explicit `F_2`-linear projection `piU Q2 d j0 j1 : [0, H) → [0, 2^(m-3))` with kernel `G_u`. -/
def piU (Q2 d j0 j1 u : Nat) : Nat :=
  dropBit (min j0 j1) (dropBit (max j0 j1) (redU Q2 d j0 j1 u))

/-- Complete algebraic properties of `(embU, redU, piU)` for `1 ≤ d ≤ Q2 - 2`, `Q2 = 2^(m-1)`. -/
theorem embU_piU_props (m d j0 j1 : Nat) (hm : m ≥ 4)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (m - 1) - 2)
    (hj0 : j0 < m - 1) (hj1 : j1 < m - 1)
    (hbd0 : bit j0 d = 0) (hbd1 : bit j1 d = 1) :
    let Q2 := 2 ^ (m - 1); let a := m - 3
    (∀ x, x < 2 ^ a → embU j0 j1 x < Q2) ∧
    (∀ x, bit j0 (embU j0 j1 x) = 0 ∧ bit j1 (embU j0 j1 x) = 0) ∧
    (∀ x1 x2, embU j0 j1 (x1 ^^^ x2) = embU j0 j1 x1 ^^^ embU j0 j1 x2) ∧
    (∀ u, redU Q2 d j0 j1 u < Q2 ∧ bit j0 (redU Q2 d j0 j1 u) = 0 ∧ bit j1 (redU Q2 d j0 j1 u) = 0) ∧
    (∀ u, embU j0 j1 (piU Q2 d j0 j1 u) = redU Q2 d j0 j1 u) ∧
    (∀ u, piU Q2 d j0 j1 u < 2 ^ a) ∧
    (∀ x, x < 2 ^ a → piU Q2 d j0 j1 (embU j0 j1 x) = x) ∧
    (∀ y1 y2, y1 < Q2 → y2 < Q2 →
      redU Q2 d j0 j1 (y1 ^^^ y2) = redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2 ∧
      piU Q2 d j0 j1 (y1 ^^^ y2) = piU Q2 d j0 j1 y1 ^^^ piU Q2 d j0 j1 y2) ∧
    (∀ y, y < Q2 → (piU Q2 d j0 j1 y = 0 ↔ y = 0 ∨ y = d ∨ y = Q2 - 1 ∨ y = d ^^^ (Q2 - 1))) ∧
    (∀ x, x < 2 ^ a → sumInt Q2 (fun y => if piU Q2 d j0 j1 y = x then (1 : Int) else 0) = 4) := by
  dsimp only
  let Q2 := 2 ^ (m - 1); let a := m - 3
  let lo := min j0 j1; let hi := max j0 j1
  have hne : j0 ≠ j1 := fun h => by rw [h] at hbd0; omega
  have hlo_hi : lo < hi := by dsimp only [lo, hi]; omega
  have hhi_lt : hi < m - 1 := by dsimp only [hi]; omega
  have hlo_lt : lo < m - 2 := by dsimp only [lo, hi]; omega
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (m - 1)
  have hd_lt : d < Q2 := by omega
  have hQm1_lt : Q2 - 1 < Q2 := by omega
  have hbQ0 : bit j0 (Q2 - 1) = 1 := bit_pow_sub_one j0 (m - 1) hj0
  have hbQ1 : bit j1 (Q2 - 1) = 1 := bit_pow_sub_one j1 (m - 1) hj1
  have hemb_lt : ∀ x, x < 2 ^ a → embU j0 j1 x < Q2 := by
    intro x hx; unfold embU
    have h1 : insBit lo 0 x < 2 ^ (m - 2) := insBit_lt hlo_lt (by decide) (by simpa [show m - 2 - 1 = a by omega] using hx)
    exact insBit_lt hhi_lt (by decide) (by simpa [show m - 1 - 1 = m - 2 by omega] using h1)
  have hemb_bits : ∀ x, bit j0 (embU j0 j1 x) = 0 ∧ bit j1 (embU j0 j1 x) = 0 := by
    intro x; unfold embU
    have hhi0 : bit hi (insBit hi 0 (insBit lo 0 x)) = 0 := bit_insBit hi 0 _ (by decide)
    have hlo0 : bit lo (insBit hi 0 (insBit lo 0 x)) = 0 := by
      rw [bit_insBit_of_lt hlo_hi, bit_insBit lo 0 x (by decide)]
    rcases (by dsimp only [lo, hi]; omega : (lo = j0 ∧ hi = j1) ∨ (lo = j1 ∧ hi = j0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · (conv => lhs; arg 1; rw [← h1]); exact hlo0
      · (conv => lhs; arg 1; rw [← h2]); exact hhi0
    · refine ⟨?_, ?_⟩
      · (conv => lhs; arg 1; rw [← h2]); exact hhi0
      · (conv => lhs; arg 1; rw [← h1]); exact hlo0
  have hemb_xor : ∀ x1 x2, embU j0 j1 (x1 ^^^ x2) = embU j0 j1 x1 ^^^ embU j0 j1 x2 := by
    intro x1 x2; unfold embU
    have h1 := insBit_xor lo 0 x1 0 x2 (by decide) (by decide)
    have h2 := insBit_xor hi 0 (insBit lo 0 x1) 0 (insBit lo 0 x2) (by decide) (by decide)
    simp only [Nat.add_zero, Nat.zero_mod] at h1 h2; rw [← h1, ← h2]
  have hred_props : ∀ u, redU Q2 d j0 j1 u < Q2 ∧ bit j0 (redU Q2 d j0 j1 u) = 0 ∧ bit j1 (redU Q2 d j0 j1 u) = 0 := by
    intro u; unfold redU; dsimp only
    let u0 := u % Q2
    have hu0 : u0 < Q2 := Nat.mod_lt u hQ2pos
    let u1 := if bit j0 u0 = 0 then u0 else u0 ^^^ (Q2 - 1)
    have hu1_lt : u1 < Q2 := by
      dsimp only [u1]; by_cases h : bit j0 u0 = 0
      · simp only [h, ↓reduceIte]; exact hu0
      · simp only [h, ↓reduceIte]; exact xor_lt_two_pow hu0 hQm1_lt
    have hu1_b0 : bit j0 u1 = 0 := by
      dsimp only [u1]; by_cases h : bit j0 u0 = 0
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; rw [b_bit_xor_eq, hbQ0]; have := b_bit_lt2 j0 u0; omega
    change (if bit j1 u1 = 0 then u1 else u1 ^^^ d) < Q2 ∧
      bit j0 (if bit j1 u1 = 0 then u1 else u1 ^^^ d) = 0 ∧
      bit j1 (if bit j1 u1 = 0 then u1 else u1 ^^^ d) = 0
    by_cases h1 : bit j1 u1 = 0
    · simp only [h1, ↓reduceIte]; exact ⟨hu1_lt, hu1_b0, trivial⟩
    · simp only [h1, ↓reduceIte]
      refine ⟨xor_lt_two_pow hu1_lt hd_lt, ?_, ?_⟩
      · rw [b_bit_xor_eq, hu1_b0, hbd0]
      · rw [b_bit_xor_eq, hbd1]; have := b_bit_lt2 j1 u1; omega
  have hemb_pi : ∀ u, embU j0 j1 (piU Q2 d j0 j1 u) = redU Q2 d j0 j1 u := by
    intro u; unfold embU piU
    have ⟨_, hb0, hb1⟩ := hred_props u
    have hhi0 : bit hi (redU Q2 d j0 j1 u) = 0 := by
      rcases (by dsimp only [hi]; omega : hi = j0 ∨ hi = j1) with h | h <;> rw [h] <;> assumption
    have hlo0 : bit lo (redU Q2 d j0 j1 u) = 0 := by
      rcases (by dsimp only [lo]; omega : lo = j0 ∨ lo = j1) with h | h <;> rw [h] <;> assumption
    have hlo_d : bit lo (dropBit hi (redU Q2 d j0 j1 u)) = 0 := by rw [bit_dropBit_of_lt hlo_hi]; exact hlo0
    conv => lhs; arg 3; arg 2; rw [← hlo_d]
    rw [insBit_dropBit lo]
    conv => lhs; arg 2; rw [← hhi0]
    rw [insBit_dropBit hi]
  have hpi_lt : ∀ u, piU Q2 d j0 j1 u < 2 ^ a := by
    intro u; unfold piU
    have h1 : dropBit hi (redU Q2 d j0 j1 u) < 2 ^ (m - 2) := by
      have := dropBit_lt hhi_lt (hred_props u).1; simpa [show m - 1 - 1 = m - 2 by omega] using this
    have := dropBit_lt hlo_lt h1; simpa [show m - 2 - 1 = a by omega] using this
  have hpi_emb : ∀ x, x < 2 ^ a → piU Q2 d j0 j1 (embU j0 j1 x) = x := by
    intro x hx; unfold piU redU; dsimp only
    rw [Nat.mod_eq_of_lt (hemb_lt x hx), (hemb_bits x).1]; simp only [↓reduceIte, (hemb_bits x).2]
    unfold embU; rw [dropBit_insBit hi 0 _ (by decide), dropBit_insBit lo 0 _ (by decide)]
  -- Uniqueness of `redU` on `[0, Q2)`: if `z = y ^^^ c0*(Q2-1) ^^^ c1*d` with `bit j0 z = 0, bit j1 z = 0`, then `redU y = z`!
  have hred_uniq : ∀ y c0 c1 : Nat, y < Q2 → c0 < 2 → c1 < 2 →
      bit j0 (y ^^^ c0 * (Q2 - 1) ^^^ c1 * d) = 0 →
      bit j1 (y ^^^ c0 * (Q2 - 1) ^^^ c1 * d) = 0 →
      redU Q2 d j0 j1 y = y ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
    intro y c0 c1 hy hc0 hc1 h0 h1
    unfold redU; rw [Nat.mod_eq_of_lt hy]; dsimp only
    rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl <;>
    rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.xor_zero] at h0 h1 ⊢; simp [h0, h1]
    · simp only [Nat.zero_mul, Nat.xor_zero, Nat.one_mul] at h0 h1 ⊢
      have hy0 : bit j0 y = 0 := by rw [b_bit_xor_eq, hbd0] at h0; have := b_bit_lt2 j0 y; omega
      have hy1 : bit j1 y = 1 := by rw [b_bit_xor_eq, hbd1] at h1; have := b_bit_lt2 j1 y; omega
      simp [hy0, hy1]
    · simp only [Nat.zero_mul, Nat.xor_zero, Nat.one_mul] at h0 h1 ⊢
      have hy0 : bit j0 y = 1 := by rw [b_bit_xor_eq, hbQ0] at h0; have := b_bit_lt2 j0 y; omega
      simp [hy0, h1]
    · simp only [Nat.one_mul] at h0 h1 ⊢
      have hy0 : bit j0 y = 1 := by rw [b_bit_xor_eq, b_bit_xor_eq, hbQ0, hbd0] at h0; have := b_bit_lt2 j0 y; omega
      have hy1 : bit j1 (y ^^^ (Q2 - 1)) = 1 := by rw [b_bit_xor_eq, hbd1] at h1; have := b_bit_lt2 j1 (y ^^^ (Q2 - 1)); omega
      simp [hy0, hy1]
  have hred_form : ∀ y, y < Q2 → ∃ c0 c1 : Nat, c0 < 2 ∧ c1 < 2 ∧ redU Q2 d j0 j1 y = y ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
    intro y hy; unfold redU; rw [Nat.mod_eq_of_lt hy]; dsimp only
    by_cases h0 : bit j0 y = 0
    · simp only [h0, ↓reduceIte]
      by_cases h1 : bit j1 y = 0
      · simp only [h1, ↓reduceIte]; exact ⟨0, 0, by decide, by decide, by simp⟩
      · simp only [h1, ↓reduceIte]; exact ⟨0, 1, by decide, by decide, by simp⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : bit j1 (y ^^^ (Q2 - 1)) = 0
      · simp only [h1, ↓reduceIte]; exact ⟨1, 0, by decide, by decide, by simp⟩
      · simp only [h1, ↓reduceIte]; exact ⟨1, 1, by decide, by decide, by simp⟩
  have hlin : ∀ y1 y2, y1 < Q2 → y2 < Q2 →
      redU Q2 d j0 j1 (y1 ^^^ y2) = redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2 ∧
      piU Q2 d j0 j1 (y1 ^^^ y2) = piU Q2 d j0 j1 y1 ^^^ piU Q2 d j0 j1 y2 := by
    intro y1 y2 hy1 hy2
    rcases hred_form y1 hy1 with ⟨a0, a1, ha0, ha1, hr1⟩
    rcases hred_form y2 hy2 with ⟨b0, b1, hb0, hb1, hr2⟩
    have hxor_r : redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2 =
        (y1 ^^^ y2) ^^^ ((a0 + b0) % 2) * (Q2 - 1) ^^^ ((a1 + b1) % 2) * d := by
      rw [hr1, hr2]; exact b_xor_pair_comb y1 y2 (Q2 - 1) d a0 b0 a1 b1 ha0 hb0 ha1 hb1
    have h0 : bit j0 (redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2) = 0 := by
      rw [b_bit_xor_eq, (hred_props y1).2.1, (hred_props y2).2.1]
    have h1 : bit j1 (redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2) = 0 := by
      rw [b_bit_xor_eq, (hred_props y1).2.2, (hred_props y2).2.2]
    rw [hxor_r] at h0 h1
    have hred_eq : redU Q2 d j0 j1 (y1 ^^^ y2) = redU Q2 d j0 j1 y1 ^^^ redU Q2 d j0 j1 y2 := by
      rw [hxor_r]; exact hred_uniq (y1 ^^^ y2) ((a0 + b0) % 2) ((a1 + b1) % 2) (xor_lt_two_pow hy1 hy2)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h0 h1
    refine ⟨hred_eq, ?_⟩
    unfold piU; rw [hred_eq, dropBit_xor, dropBit_xor]
  have hker : ∀ y, y < Q2 → (piU Q2 d j0 j1 y = 0 ↔ y = 0 ∨ y = d ∨ y = Q2 - 1 ∨ y = d ^^^ (Q2 - 1)) := by
    intro y hy
    constructor
    · intro h0
      have hr0 : redU Q2 d j0 j1 y = 0 := by rw [← hemb_pi y, h0]; simp [embU, insBit]
      rcases hred_form y hy with ⟨c0, c1, hc0, hc1, hrf⟩
      rw [hr0] at hrf
      have heq : y = c0 * (Q2 - 1) ^^^ c1 * d := b_xor_zero_eq y (c0 * (Q2 - 1)) (c1 * d) hrf
      rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl <;>
      rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl
      · left; simp at heq; exact heq
      · right; left; simp at heq; exact heq
      · right; right; left; simp at heq; exact heq
      · right; right; right; simp only [Nat.one_mul] at heq; rw [Nat.xor_comm] at heq; exact heq
    · intro hmem
      have hr0 : redU Q2 d j0 j1 y = 0 := by
        rcases hmem with hy0 | hyd | hyq | hydq
        · rw [hy0]; simpa using hred_uniq 0 0 0 hQ2pos (by decide) (by decide) (by simp [bit]) (by simp [bit])
        · rw [hyd]
          have := hred_uniq d 0 1 hd_lt (by decide) (by decide)
            (by simp only [Nat.zero_mul, Nat.xor_zero, Nat.one_mul, Nat.xor_self]; simp [bit])
            (by simp only [Nat.zero_mul, Nat.xor_zero, Nat.one_mul, Nat.xor_self]; simp [bit])
          simpa using this
        · rw [hyq]
          have := hred_uniq (Q2 - 1) 1 0 hQm1_lt (by decide) (by decide)
            (by simp only [Nat.zero_mul, Nat.one_mul, Nat.xor_self]; simp [bit])
            (by simp only [Nat.zero_mul, Nat.one_mul, Nat.xor_self]; simp [bit])
          simpa using this
        · rw [hydq]
          have := hred_uniq (d ^^^ (Q2 - 1)) 1 1 (xor_lt_two_pow hd_lt hQm1_lt) (by decide) (by decide)
            (by simp only [Nat.one_mul, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; simp [bit])
            (by simp only [Nat.one_mul, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; simp [bit])
          simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      unfold piU; rw [hr0]; simp [dropBit]
  have hfib : ∀ x, x < 2 ^ a → sumInt Q2 (fun y => if piU Q2 d j0 j1 y = x then (1 : Int) else 0) = 4 := by
    intro x hx
    have hre := sumInt_xor_reindex (m - 1) (embU j0 j1 x) (hemb_lt x hx)
      (fun y => if piU Q2 d j0 j1 y = x then (1 : Int) else 0)
    rw [← hre]
    have hpt : ∀ y, y < Q2 →
        (if piU Q2 d j0 j1 (y ^^^ embU j0 j1 x) = x then (1 : Int) else 0) =
        (if y = 0 then 1 else 0) + (if y = d then 1 else 0) +
        (if y = Q2 - 1 then 1 else 0) + (if y = d ^^^ (Q2 - 1) then 1 else 0) := by
      intro y hy
      rw [(hlin y (embU j0 j1 x) hy (hemb_lt x hx)).2, hpi_emb x hx]
      have hiff : (piU Q2 d j0 j1 y ^^^ x = x) ↔ (piU Q2 d j0 j1 y = 0) := by
        constructor
        · intro h; have := congrArg (fun z => z ^^^ x) h; rw [xor_cancel_right, Nat.xor_self] at this; exact this
        · intro h; rw [h, Nat.zero_xor]
      have hd_sub : d ^^^ (Q2 - 1) = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt
      have hne0 : d ≠ 0 ∧ Q2 - 1 ≠ 0 ∧ d ^^^ (Q2 - 1) ≠ 0 ∧ d ≠ Q2 - 1 ∧ d ≠ d ^^^ (Q2 - 1) ∧ Q2 - 1 ≠ d ^^^ (Q2 - 1) := by
        have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m - 1)
        refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
        intro heq; have := congrArg (fun z => d ^^^ z) heq; rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; omega
      by_cases h : piU Q2 d j0 j1 y = 0
      · have hL : piU Q2 d j0 j1 y ^^^ x = x := hiff.mpr h
        simp only [hL, ↓reduceIte]
        rcases (hker y hy).mp h with rfl | rfl | rfl | rfl
        · simp [hne0.1.symm, hne0.2.1.symm, hne0.2.2.1.symm]
        · simp [hne0.1, hne0.2.2.2.1, hne0.2.2.2.2.1]
        · simp [hne0.2.1, hne0.2.2.2.1.symm, hne0.2.2.2.2.2]
        · simp [hne0.2.2.1, hne0.2.2.2.2.1.symm, hne0.2.2.2.2.2.symm]
      · have hL : ¬ (piU Q2 d j0 j1 y ^^^ x = x) := fun h' => h (hiff.mp h')
        have hnot : y ≠ 0 ∧ y ≠ d ∧ y ≠ Q2 - 1 ∧ y ≠ d ^^^ (Q2 - 1) := by
          refine ⟨fun e => h ((hker y hy).mpr (Or.inl e)),
                  fun e => h ((hker y hy).mpr (Or.inr (Or.inl e))),
                  fun e => h ((hker y hy).mpr (Or.inr (Or.inr (Or.inl e)))),
                  fun e => h ((hker y hy).mpr (Or.inr (Or.inr (Or.inr e))))⟩
        simp [hL, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
    rw [sumInt_congr hpt, sumInt_add, sumInt_add, sumInt_add,
        sumInt_single Q2 0 hQ2pos 1, sumInt_single Q2 d hd_lt 1,
        sumInt_single Q2 (Q2 - 1) hQm1_lt 1, sumInt_single Q2 (d ^^^ (Q2 - 1)) (xor_lt_two_pow hd_lt hQm1_lt) 1]
    rfl
  exact ⟨hemb_lt, hemb_bits, hemb_xor, hred_props, hemb_pi, hpi_lt, hpi_emb, hlin, hker, hfib⟩

/-- Explicit `F_2`-linear 1D `G_u`-coset folding on `[0, H)` (`H = 2*Q2`, `G_u = <Q2, Q2-1, d>` size 8):
    for any `G_u`-invariant `f : [0, H) → Int`, `sumInt H f = 8 * sumInt (2^(m-3)) (fun x => f (embU j0 j1 x))`! -/
theorem sumInt_Gu_fold (m d j0 j1 : Nat) (hm : m ≥ 4)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (m - 1) - 2)
    (hj0 : j0 < m - 1) (hj1 : j1 < m - 1)
    (hbd0 : bit j0 d = 0) (hbd1 : bit j1 d = 1)
    (f : Nat → Int)
    (hfQ : ∀ u, u < 2 ^ m → f (u ^^^ 2 ^ (m - 1)) = f u)
    (hfQm1 : ∀ u, u < 2 ^ m → f (u ^^^ (2 ^ (m - 1) - 1)) = f u)
    (hfd : ∀ u, u < 2 ^ m → f (u ^^^ d) = f u) :
    sumInt (2 ^ m) f = 8 * sumInt (2 ^ (m - 3)) (fun x => f (embU j0 j1 x)) := by
  let H := 2 ^ m; let Q2 := 2 ^ (m - 1); let a := m - 3
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ (m - 1); have h : m = (m - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (m - 1)
  have hd_lt : d < Q2 := by omega
  have hQm1_lt : Q2 - 1 < Q2 := by omega
  have hH8a : H = 8 * 2 ^ a := by
    show 2 ^ m = 8 * 2 ^ (m - 3); have h : m = 3 + (m - 3) := by omega
    conv => lhs; rw [h, Nat.pow_add]
  have hp := embU_piU_props m d j0 j1 hm hd1 hd2 hj0 hj1 hbd0 hbd1
  dsimp only at hp
  have hbQ0 : bit j0 (Q2 - 1) = 1 := bit_pow_sub_one j0 (m - 1) hj0
  have hbQ1 : bit j1 (Q2 - 1) = 1 := bit_pow_sub_one j1 (m - 1) hj1
  -- Explicit bijection `Φu : [0, 8 * 2^a) → [0, H)` and inverse `Ψu : [0, H) → [0, 8 * 2^a)`!
  let Φu : Nat → Nat := fun w =>
    let g := w % 8; let x := w / 8
    embU j0 j1 x ^^^ (g % 2) * Q2 ^^^ ((g / 2) % 2) * (Q2 - 1) ^^^ ((g / 4) % 2) * d
  let Ψu : Nat → Nat := fun u =>
    let cq := bit (m - 1) u
    let u0 := u % Q2
    let c0 := bit j0 u0
    let u1 := if c0 = 0 then u0 else u0 ^^^ (Q2 - 1)
    let c1 := bit j1 u1
    let x := piU Q2 d j0 j1 u
    (cq + 2 * c0 + 4 * c1) + 8 * x
  have hQ2_lt_H : Q2 < H := by omega
  have hΦ_lt : ∀ w, w < H → Φu w < H := by
    intro w hw; dsimp only [Φu]
    have hx : w / 8 < 2 ^ a := by rw [hH8a] at hw; exact Nat.div_lt_of_lt_mul hw
    have h1 : embU j0 j1 (w / 8) < H := by have := hp.1 _ hx; omega
    have h2 : (w % 8 % 2) * Q2 < H := by rcases (by omega : w % 8 % 2 = 0 ∨ w % 8 % 2 = 1) with h | h <;> simp [h] <;> omega
    have h3 : (w % 8 / 2 % 2) * (Q2 - 1) < H := by rcases (by omega : w % 8 / 2 % 2 = 0 ∨ w % 8 / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
    have h4 : (w % 8 / 4 % 2) * d < H := by rcases (by omega : w % 8 / 4 % 2 = 0 ∨ w % 8 / 4 % 2 = 1) with h | h <;> simp [h] <;> omega
    exact xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow h1 h2) h3) h4
  have hΨ_lt : ∀ u, u < H → Ψu u < H := by
    intro u _; dsimp only [Ψu]; rw [hH8a]
    let cq := bit (m - 1) u; let u0 := u % Q2; let c0 := bit j0 u0
    let u1 := if c0 = 0 then u0 else u0 ^^^ (Q2 - 1); let c1 := bit j1 u1
    have hx : piU Q2 d j0 j1 u < 2 ^ a := hp.2.2.2.2.2.1 u
    have hq : cq < 2 := b_bit_lt2 (m - 1) u
    have h0 : c0 < 2 := b_bit_lt2 j0 u0
    have h1 : c1 < 2 := b_bit_lt2 j1 u1
    change (cq + 2 * c0 + 4 * c1) + 8 * piU Q2 d j0 j1 u < 8 * 2 ^ a
    omega
  have hΦΨ : ∀ u, u < H → Φu (Ψu u) = u := by
    intro u hu; dsimp only [Φu, Ψu]
    let cq := bit (m - 1) u; let u0 := u % Q2; let c0 := bit j0 u0
    let u1 := if c0 = 0 then u0 else u0 ^^^ (Q2 - 1); let c1 := bit j1 u1
    have hq : cq < 2 := b_bit_lt2 (m - 1) u
    have h0 : c0 < 2 := b_bit_lt2 j0 u0
    have h1 : c1 < 2 := b_bit_lt2 j1 u1
    have hg_lt : cq + 2 * c0 + 4 * c1 < 8 := by omega
    have hmod8 : ((cq + 2 * c0 + 4 * c1) + 8 * piU Q2 d j0 j1 u) % 8 = cq + 2 * c0 + 4 * c1 := by omega
    have hdiv8 : ((cq + 2 * c0 + 4 * c1) + 8 * piU Q2 d j0 j1 u) / 8 = piU Q2 d j0 j1 u := by omega
    rw [hmod8, hdiv8, hp.2.2.2.2.1 u]
    have hcq : (cq + 2 * c0 + 4 * c1) % 2 = cq := by omega
    have hc0 : (cq + 2 * c0 + 4 * c1) / 2 % 2 = c0 := by omega
    have hc1 : (cq + 2 * c0 + 4 * c1) / 4 % 2 = c1 := by omega
    rw [hcq, hc0, hc1]
    have hu_sp : u = u0 ^^^ cq * Q2 := by
      have hlt2 : u / Q2 < 2 := by rw [hH2Q, Nat.mul_comm 2 Q2] at hu; exact Nat.div_lt_of_lt_mul hu
      have hcq_eq : cq = u / Q2 := by dsimp only [cq]; unfold bit; exact Nat.mod_eq_of_lt hlt2
      have hadd := xor_add_mul_pow (r := m - 1) (a1 := u0) (b1 := 0) (a2 := 0) (b2 := cq) (Nat.mod_lt u hQ2pos) hQ2pos
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at hadd
      rw [Nat.mul_comm cq Q2]; change u = u0 ^^^ 2 ^ (m - 1) * cq; rw [hadd, hcq_eq]
      change u = u % Q2 + Q2 * (u / Q2); rw [Nat.add_comm]; exact (Nat.div_add_mod u Q2).symm
    have hred_eq : redU Q2 d j0 j1 u = u0 ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
      unfold redU; dsimp only [u0, c0, u1, c1]
      have hb0' := b_bit_lt2 j0 (u % Q2)
      have hb1' := b_bit_lt2 j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1))
      rcases (by omega : bit j0 (u % Q2) = 0 ∨ bit j0 (u % Q2) = 1) with hb0 | hb0 <;>
      rcases (by omega : bit j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1)) = 0 ∨
                         bit j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1)) = 1) with hb1 | hb1 <;>
        (simp only [hb0, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hb1 ⊢;
         simp only [hb1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.xor_zero])
    rw [hred_eq, hu_sp]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases u0.testBit i <;> cases (c0 * (Q2 - 1)).testBit i <;> cases (c1 * d).testBit i <;> cases (cq * Q2).testBit i <;> rfl
  have hΨΦ : ∀ w, w < H → Ψu (Φu w) = w := by
    intro w hw; dsimp only [Ψu, Φu]
    have hx : w / 8 < 2 ^ a := by rw [hH8a] at hw; exact Nat.div_lt_of_lt_mul hw
    let g := w % 8; let x := w / 8
    let cq := g % 2; let c0 := g / 2 % 2; let c1 := g / 4 % 2
    let u0' := embU j0 j1 x ^^^ c0 * (Q2 - 1) ^^^ c1 * d
    have hu0'_lt : u0' < Q2 := by
      have h1 := hp.1 x hx
      have h2 : c0 * (Q2 - 1) < Q2 := by rcases (by omega : c0 = 0 ∨ c0 = 1) with h | h <;> simp [h] <;> omega
      have h3 : c1 * d < Q2 := by rcases (by omega : c1 = 0 ∨ c1 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow (xor_lt_two_pow h1 h2) h3
    have hΦ_eq : embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d = u0' + Q2 * cq := by
      have hswap : embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d = u0' ^^^ cq * Q2 :=
        b_xor_swap4 (embU j0 j1 x) (cq * Q2) (c0 * (Q2 - 1)) (c1 * d)
      rw [hswap]
      have hadd := xor_add_mul_pow (r := m - 1) (a1 := u0') (b1 := 0) (a2 := 0) (b2 := cq) hu0'_lt hQ2pos
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at hadd
      rw [Nat.mul_comm cq Q2]; exact hadd
    have hbit_cq : bit (m - 1) (u0' + Q2 * cq) = cq := by
      unfold bit; rw [add_mul_pow_div (r := m - 1) hu0'_lt]; exact Nat.mod_eq_of_lt (by omega)
    have hmod_Q2 : (u0' + Q2 * cq) % Q2 = u0' := add_mul_pow_mod (r := m - 1) hu0'_lt
    have hbit_c0 : bit j0 u0' = c0 := by
      dsimp only [u0']; rw [b_bit_xor_eq, b_bit_xor_eq, (hp.2.1 x).1]
      have hb0_z : bit j0 0 = 0 := by simp [bit]
      rcases b_bit_cases (g / 2) with hc0' | hc0' <;>
      rcases b_bit_cases (g / 4) with hc1' | hc1' <;>
        (dsimp only [c0, c1]; rw [hc0', hc1']; simp only [Nat.zero_mul, Nat.one_mul, hb0_z, hbQ0, hbd0]; try rfl)
    have hu1_eq : (if bit j0 u0' = 0 then u0' else u0' ^^^ (Q2 - 1)) = embU j0 j1 x ^^^ c1 * d := by
      rw [hbit_c0]; dsimp only [u0']
      rcases b_bit_cases (g / 2) with hc0' | hc0'
      · change (if c0 = 0 then _ else _) = _; dsimp only [c0]; simp [hc0']
      · change (if c0 = 0 then _ else _) = _; dsimp only [c0]
        simp only [hc0', show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.one_mul]
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
        cases (embU j0 j1 x).testBit i <;> cases (Q2 - 1).testBit i <;> cases (c1 * d).testBit i <;> rfl
    have hbit_c1 : bit j1 (embU j0 j1 x ^^^ c1 * d) = c1 := by
      rw [b_bit_xor_eq, (hp.2.1 x).2]
      have hb1_z : bit j1 0 = 0 := by simp [bit]
      rcases b_bit_cases (g / 4) with hc1' | hc1' <;>
        (dsimp only [c1]; rw [hc1']; simp only [Nat.zero_mul, Nat.one_mul, hb1_z, hbd1]; try rfl)
    have hpi_eq : piU Q2 d j0 j1 (u0' + Q2 * cq) = x := by
      unfold piU redU; dsimp only; rw [hmod_Q2, hu1_eq, hbit_c1]
      have hred_emb : (if c1 = 0 then embU j0 j1 x ^^^ c1 * d else (embU j0 j1 x ^^^ c1 * d) ^^^ d) = embU j0 j1 x := by
        rcases b_bit_cases (g / 4) with hc1' | hc1'
        · dsimp only [c1]; simp [hc1']
        · dsimp only [c1]; simp [hc1', xor_cancel_right]
      rw [hred_emb]; unfold embU; rw [dropBit_insBit _ 0 _ (by decide), dropBit_insBit _ 0 _ (by decide)]
    change (bit (m - 1) (embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) +
            2 * bit j0 ((embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) % Q2) +
            4 * bit j1 (if bit j0 ((embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) % Q2) = 0
                        then (embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) % Q2
                        else (embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) % Q2 ^^^ (Q2 - 1))) +
            8 * piU Q2 d j0 j1 (embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d) = w
    rw [hΦ_eq, hbit_cq, hmod_Q2, hu1_eq, hbit_c0, hbit_c1, hpi_eq]; omega
  -- Reindex `sumInt H f` via `Φu`, then split `w = g + 8 * x`!
  have hbij := sumInt_bij' (n := H) (f := f) (g := fun w => f (Φu w)) Φu Ψu hΦ_lt hΨ_lt hΦΨ hΨΦ (fun _ _ => rfl)
  change sumInt H f = 8 * sumInt (2 ^ a) (fun x => f (embU j0 j1 x))
  rw [hbij, hH8a, sumInt_mul_split 8 (2 ^ a), sumInt_swap]
  have hinv : ∀ g x, g < 8 → x < 2 ^ a → f (Φu (g + 8 * x)) = f (embU j0 j1 x) := by
    intro g x hg hx; dsimp only [Φu]
    have hmod : (g + 8 * x) % 8 = g := by omega
    have hdiv : (g + 8 * x) / 8 = x := by omega
    rw [hmod, hdiv]
    have h1 : embU j0 j1 x < H := by have := hp.1 x hx; omega
    have h2 : (g % 2) * Q2 < H := by rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> simp [h] <;> omega
    have h3 : (g / 2 % 2) * (Q2 - 1) < H := by rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
    have step3 : ∀ u, u < H → f (u ^^^ (g / 4 % 2) * d) = f u := fun u hu => by
      rcases (by omega : g / 4 % 2 = 0 ∨ g / 4 % 2 = 1) with h | h
      · simp [h]
      · simp only [h, Nat.one_mul]; exact hfd u hu
    have step2 : ∀ u, u < H → f (u ^^^ (g / 2 % 2) * (Q2 - 1)) = f u := fun u hu => by
      rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h
      · simp [h]
      · simp only [h, Nat.one_mul]; exact hfQm1 u hu
    have step1 : ∀ u, u < H → f (u ^^^ (g % 2) * Q2) = f u := fun u hu => by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h
      · simp [h]
      · simp only [h, Nat.one_mul]; exact hfQ u hu
    rw [step3 _ (xor_lt_two_pow (xor_lt_two_pow h1 h2) h3), step2 _ (xor_lt_two_pow h1 h2), step1 _ h1]
  have hcongr : sumInt 8 (fun g => sumInt (2 ^ a) (fun x => f (Φu (g + 8 * x)))) =
      sumInt 8 (fun _ => sumInt (2 ^ a) (fun x => f (embU j0 j1 x))) :=
    sumInt_congr (fun g hg => sumInt_congr (fun x hx => hinv g x hg hx))
  rw [hcongr, sumInt_const]; rfl

/-- **EXPLICIT `G_16` AUTOCORRELATION & 4TH-MOMENT REDUCTION (`G16_W4_eq_A4`)**:
    For ANY `F : [0, H)^2 → Int` with `G_16` signs `(+1, +1, +1, e4)` (`e4 = ±1`) under
    `⟨(H-1, 0), (0, H-1), (d, d), (Q2, Q2)⟩`:
    1. `16 ∣ wht2D m F bu bv` for ALL `bu, bv < H`, and `wht2D m F bu bv = 0` when `chi m bu Q2 * chi m bv Q2 ≠ e4`.
    2. `sum_{bu, bv < H} wht2D m F bu bv ^ 4 = 32768 * M * A4 (2*m - 4) (pack2D_ab (m-3) F_q)`
       where `F_q x y := F (embU j0 j1 x) (embU j0 j1 x ^^^ y)` and `M = 2^(2*m - 3)`! -/
theorem G16_W4_eq_A4 (m d j0 j1 : Nat) (hm : m ≥ 4)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (m - 1) - 2)
    (hj0 : j0 < m - 1) (hj1 : j1 < m - 1)
    (hbd0 : bit j0 d = 0) (hbd1 : bit j1 d = 1)
    (e4 : Int) (he4 : e4 = 1 ∨ e4 = -1)
    (F : Nat → Nat → Int)
    (hF1 : ∀ u v, u < 2 ^ m → v < 2 ^ m → F (u ^^^ (2 ^ m - 1)) v = F u v)
    (hF2 : ∀ u v, u < 2 ^ m → v < 2 ^ m → F u (v ^^^ (2 ^ m - 1)) = F u v)
    (hF3 : ∀ u v, u < 2 ^ m → v < 2 ^ m → F (u ^^^ d) (v ^^^ d) = F u v)
    (hF4 : ∀ u v, u < 2 ^ m → v < 2 ^ m → F (u ^^^ 2 ^ (m - 1)) (v ^^^ 2 ^ (m - 1)) = e4 * F u v) :
    let H := 2 ^ m; let Q2 := 2 ^ (m - 1); let a := m - 3; let M : Int := (2 : Int) ^ (2 * m - 3)
    (∀ bu bv, bu < H → bv < H → (16 : Int) ∣ wht2D m F bu bv) ∧
    (∀ bu bv, bu < H → bv < H → chi m bu Q2 * chi m bv Q2 ≠ e4 → wht2D m F bu bv = 0) ∧
    sumInt H (fun bu => sumInt H (fun bv => wht2D m F bu bv ^ 4)) =
      32768 * M * A4 (a + (m - 1)) (pack2D_ab a (fun x y => F (embU j0 j1 x) (embU j0 j1 x ^^^ y))) := by
  dsimp only
  let H := 2 ^ m; let Q2 := 2 ^ (m - 1); let a := m - 3; let b := m - 1
  let M : Int := (2 : Int) ^ (2 * m - 3)
  let Nq : Nat := 2 ^ (a + b)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ (m - 1); have h : m = (m - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (m - 1)
  have hHpos : 0 < H := Nat.two_pow_pos m
  have hd_lt : d < Q2 := by omega
  have hQm1_lt : Q2 - 1 < Q2 := by omega
  have hHm1_lt : H - 1 < H := by omega
  have hQ2lt : Q2 < H := by omega
  have hK : 2 ^ (2 * m) = H * H := by dsimp only [H]; rw [Nat.two_mul, Nat.pow_add]
  have h2m_split : 2 * m = 4 + (a + b) := by omega
  have hK16 : 2 ^ (2 * m) = 16 * Nq := by dsimp only [Nq]; conv => lhs; rw [h2m_split, Nat.pow_add]
  have hK8M : (2 ^ (2 * m) : Int) = 8 * M := by
    dsimp only [M]
    have hN : 2 ^ (2 * m) = 8 * 2 ^ (2 * m - 3) := by
      have h : 2 * m = 3 + (2 * m - 3) := by omega
      conv => lhs; rw [h, Nat.pow_add]
    have hZ : ((2 ^ (2 * m) : Nat) : Int) = ((8 * 2 ^ (2 * m - 3) : Nat) : Int) := congrArg Nat.cast hN
    simpa [Int.natCast_mul, Int.natCast_pow] using hZ
  have hp := embU_piU_props m d j0 j1 hm hd1 hd2 hj0 hj1 hbd0 hbd1
  dsimp only at hp
  have hQ_xor_Qm1 : Q2 ^^^ (Q2 - 1) = H - 1 := by
    have := xor_add_mul_pow (r := m - 1) (a1 := Q2 - 1) (b1 := 0) (a2 := 0) (b2 := 1) hQm1_lt hQ2pos
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.xor_zero, Nat.zero_xor] at this
    rw [Nat.xor_comm]; show (Q2 - 1) ^^^ Q2 = H - 1; rw [show (Q2 - 1) ^^^ Q2 = (Q2 - 1) + Q2 from this]; omega
  -- Pack `F` to `fP := pack2D m F` and check its `G_16` symmetries on `s1, s2, s3, s4`:
  let s1 := H - 1; let s2 := H * (H - 1); let s3 := d + H * d; let s4 := Q2 + H * Q2
  have hpack_lt : ∀ w, w < 2 ^ (2 * m) → w % H < H ∧ w / H < H := fun w hw => by
    refine ⟨Nat.mod_lt _ hHpos, ?_⟩; rw [hK] at hw; exact Nat.div_lt_of_lt_mul hw
  have hpack_xor : ∀ u1 v1 u2 v2, u1 < H → u2 < H →
      (u1 + H * v1) ^^^ (u2 + H * v2) = (u1 ^^^ u2) + H * (v1 ^^^ v2) := fun u1 v1 u2 v2 hu1 hu2 =>
    xor_add_mul_pow (r := m) hu1 hu2
  have hs_lt : s1 < 2 ^ (2 * m) ∧ s2 < 2 ^ (2 * m) ∧ s3 < 2 ^ (2 * m) ∧ s4 < 2 ^ (2 * m) := by
    have h1 := G8_shifts_props m d (by omega) hd1 (by omega)
    have h2 := G8_shifts_props m Q2 (by omega) (by omega) (by omega)
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.2.1⟩
  have hind : ∀ c1 c2 c3 c4 : Nat, c1 < 2 → c2 < 2 → c3 < 2 → c4 < 2 →
      (c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4) = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c1 c2 c3 c4 hc1 hc2 hc3 hc4 h0
    have hsplit_c : c1 * s1 ^^^ c2 * s2 ^^^ c3 * s3 ^^^ c4 * s4 =
        (c1 * (H - 1) ^^^ c3 * d ^^^ c4 * Q2) + H * (c2 * (H - 1) ^^^ c3 * d ^^^ c4 * Q2) := by
      have h1 : c1 * s1 = c1 * (H - 1) + H * 0 := by dsimp only [s1]; omega
      have h2 : c2 * s2 = 0 + H * (c2 * (H - 1)) := by dsimp only [s2]; rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl <;> simp
      have h3 : c3 * s3 = c3 * d + H * (c3 * d) := by dsimp only [s3]; rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;> simp
      have h4 : c4 * s4 = c4 * Q2 + H * (c4 * Q2) := by dsimp only [s4]; rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;> simp
      have hl1 : c1 * (H - 1) < H := by rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;> simp <;> omega
      have hl3 : c3 * d < H := by rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;> simp <;> omega
      have hl4 : c4 * Q2 < H := by rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;> simp <;> omega
      (conv => lhs; rw [h1, h2, h3, h4, hpack_xor _ _ _ _ hl1 hHpos, hpack_xor _ _ _ _ (xor_lt_two_pow hl1 hHpos) hl3,
          hpack_xor _ _ _ _ (xor_lt_two_pow (xor_lt_two_pow hl1 hHpos) hl3) hl4])
      simp only [Nat.xor_zero, Nat.zero_xor]
    rw [hsplit_c] at h0
    have hu0 : c1 * (H - 1) ^^^ c3 * d ^^^ c4 * Q2 = 0 := by omega
    have hv0 : c2 * (H - 1) ^^^ c3 * d ^^^ c4 * Q2 = 0 := by
      have : H * (c2 * (H - 1) ^^^ c3 * d ^^^ c4 * Q2) = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with hH0 | h
      · omega
      · exact h
    have hbit_top : (c1 + c4) % 2 = 0 := by
      have hb := congrArg (bit (m - 1)) hu0
      rw [b_bit_xor_eq, b_bit_xor_eq] at hb
      have hb0 : bit (m - 1) 0 = 0 := by simp [bit]
      have hbH : bit (m - 1) (H - 1) = 1 := bit_pow_sub_one (m - 1) m (by omega)
      have hbd : bit (m - 1) d = 0 := b_bit_zero_of_lt (m - 1) d hd_lt
      have hbQ : bit (m - 1) Q2 = 1 := bit_two_pow_self (m - 1)
      rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl <;>
      rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;>
      rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;>
        simp [hb0, hbH, hbd, hbQ] at hb ⊢
    have hbit_top2 : (c2 + c4) % 2 = 0 := by
      have hb := congrArg (bit (m - 1)) hv0
      rw [b_bit_xor_eq, b_bit_xor_eq] at hb
      have hb0 : bit (m - 1) 0 = 0 := by simp [bit]
      have hbH : bit (m - 1) (H - 1) = 1 := bit_pow_sub_one (m - 1) m (by omega)
      have hbd : bit (m - 1) d = 0 := b_bit_zero_of_lt (m - 1) d hd_lt
      have hbQ : bit (m - 1) Q2 = 1 := bit_two_pow_self (m - 1)
      rcases (by omega : c2 = 0 ∨ c2 = 1) with rfl | rfl <;>
      rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl <;>
      rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;>
        simp [hb0, hbH, hbd, hbQ] at hb ⊢
    have hc14 : c1 = c4 := by omega
    have hc24 : c2 = c4 := by omega
    rw [hc14] at hu0 ⊢; rw [hc24]
    have hQm1_d : Q2 - 1 ≠ d := by omega
    rcases (by omega : c4 = 0 ∨ c4 = 1) with rfl | rfl <;>
    rcases (by omega : c3 = 0 ∨ c3 = 1) with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [Nat.zero_mul, Nat.zero_xor, Nat.one_mul, Nat.xor_zero] at hu0; omega
    · simp only [Nat.zero_mul, Nat.xor_zero, Nat.one_mul] at hu0
      rw [Nat.xor_comm (H - 1) Q2, ← hQ_xor_Qm1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hu0; omega
    · simp only [Nat.one_mul] at hu0
      have : (Q2 - 1) ^^^ d = 0 := by
        rw [Nat.xor_assoc, Nat.xor_comm d Q2, ← Nat.xor_assoc] at hu0
        rw [Nat.xor_comm (H - 1) Q2, ← hQ_xor_Qm1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hu0; exact hu0
      have := (xor_eq_zero_iff (Q2 - 1) d).mp this; exact absurd this hQm1_d
  have hfP_sym : (∀ w, w < 2 ^ (2 * m) → pack2D m F (w ^^^ s1) = 1 * pack2D m F w) ∧
      (∀ w, w < 2 ^ (2 * m) → pack2D m F (w ^^^ s2) = 1 * pack2D m F w) ∧
      (∀ w, w < 2 ^ (2 * m) → pack2D m F (w ^^^ s3) = 1 * pack2D m F w) ∧
      (∀ w, w < 2 ^ (2 * m) → pack2D m F (w ^^^ s4) = e4 * pack2D m F w) := by
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
      have hw_eq : w = w % H + H * (w / H) := by have := Nat.div_add_mod w H; omega
      have hx : w ^^^ s1 = (w % H ^^^ (H - 1)) + H * (w / H) := by
        (conv => lhs; rw [hw_eq]); have := hpack_xor (w % H) (w / H) (H - 1) 0 hu hHm1_lt; simpa [s1] using this
      rw [hx, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hHm1_lt),
          add_mul_pow_div (xor_lt_two_pow hu hHm1_lt), Int.one_mul]; exact hF1 _ _ hu hv
    · have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
      have hw_eq : w = w % H + H * (w / H) := by have := Nat.div_add_mod w H; omega
      have hx : w ^^^ s2 = w % H + H * (w / H ^^^ (H - 1)) := by
        (conv => lhs; rw [hw_eq]); have := hpack_xor (w % H) (w / H) 0 (H - 1) hu hHpos; simpa [s2] using this
      rw [hx, show 2 ^ m = H from rfl, add_mul_pow_mod hu, add_mul_pow_div hu, Int.one_mul]; exact hF2 _ _ hu hv
    · have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
      have hw_eq : w = w % H + H * (w / H) := by have := Nat.div_add_mod w H; omega
      have hx : w ^^^ s3 = (w % H ^^^ d) + H * (w / H ^^^ d) := by
        (conv => lhs; rw [hw_eq]); have := hpack_xor (w % H) (w / H) d d hu (by omega); simpa [s3] using this
      rw [hx, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu (by omega)),
          add_mul_pow_div (xor_lt_two_pow hu (by omega)), Int.one_mul]; exact hF3 _ _ hu hv
    · have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
      have hw_eq : w = w % H + H * (w / H) := by have := Nat.div_add_mod w H; omega
      have hx : w ^^^ s4 = (w % H ^^^ Q2) + H * (w / H ^^^ Q2) := by
        (conv => lhs; rw [hw_eq]); have := hpack_xor (w % H) (w / H) Q2 Q2 hu hQ2lt; simpa [s4] using this
      rw [hx, show 2 ^ m = H from rfl, add_mul_pow_mod (xor_lt_two_pow hu hQ2lt),
          add_mul_pow_div (xor_lt_two_pow hu hQ2lt)]; exact hF4 _ _ hu hv
  -- Parts 1 & 2 from `wht_four_symm_reduce` and `wht_symmetry_vanish`!
  have hdvd16 : ∀ bu bv, bu < H → bv < H → (16 : Int) ∣ wht2D m F bu bv := by
    rcases wht_four_symm_reduce (2 * m) s1 s2 s3 s4 (by omega) hs_lt.1 hs_lt.2.1 hs_lt.2.2.1 hs_lt.2.2.2 hind
        1 1 1 e4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) he4 (pack2D m F)
        hfP_sym.1 hfP_sym.2.1 hfP_sym.2.2.1 hfP_sym.2.2.2 with ⟨fq, _, _, _, hpt⟩
    intro bu bv hbu hbv
    have hlt : bu + H * bv < 2 ^ (2 * m) := by
      rw [hK]; have hle : H * (bv + 1) ≤ H * H := Nat.mul_le_mul_left H (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    rw [wht2D_eq_wht m F bu bv hbu]
    have h := hpt (bu + H * bv) hlt
    split at h
    · rcases h with ⟨b', _, hwb⟩; exact ⟨wht (2 * m - 4) fq b', hwb⟩
    · exact ⟨0, by rw [h]; rfl⟩
  have hvan : ∀ bu bv, bu < H → bv < H → chi m bu Q2 * chi m bv Q2 ≠ e4 → wht2D m F bu bv = 0 := by
    intro bu bv hbu hbv hne
    rw [wht2D_eq_wht m F bu bv hbu]
    apply wht_symmetry_vanish (2 * m) s4 hs_lt.2.2.2 e4 (pack2D m F) (bu + H * bv) he4 hfP_sym.2.2.2
    have hch : chi (2 * m) (bu + H * bv) s4 = chi m bu Q2 * chi m bv Q2 := by
      dsimp only [s4]; rw [Nat.two_mul]; exact chi_add_split m m bu bv Q2 Q2 hbu hQ2lt
    rw [hch]; exact hne
  -- Part 3: Wiener-Khinchin `sum W^4 = 2^(2m) * sum auto1D^2` + explicit XOR-linear `G_16` bijection `Φ`/`Ψ`!
  refine ⟨hdvd16, hvan, ?_⟩
  have hWK : sumInt H (fun bu => sumInt H (fun bv => wht2D m F bu bv ^ 4)) =
      (2 ^ (2 * m) : Int) * sumInt (2 ^ (2 * m)) (fun c => auto1D (2 * m) (pack2D m F) c * auto1D (2 * m) (pack2D m F) c) := by
    have hL : sumInt H (fun bu => sumInt H (fun bv => wht2D m F bu bv ^ 4)) =
        sumInt (2 ^ (2 * m)) (fun z => wht (2 * m) (pack2D m F) z ^ 4) := by
      conv => rhs; rw [hK, sumInt_mul_split H H, sumInt_swap]
      apply sumInt_congr; intro bu hbu; apply sumInt_congr; intro bv _
      rw [wht2D_eq_wht m F bu bv hbu]
    rw [hL, sum_wht_fourth_eq_auto_sq]
    congr 1; apply sumInt_congr; intro c _; exact b_ring_pow2 _
  rw [hWK, hK8M]
  -- Explicit XOR-linear `G_16`-coset bijection `Φ : [0, 16 * Nq) → [0, 2^(2m))` with inverse `Ψ`!
  -- Basis of `G_16`: `g0 = s2 = (0, H-1)`, `g1 = s4 = (Q2, Q2)`, `g2 = (Q2-1, Q2-1) = s1^s2^s4`, `g3 = s3 = (d, d)`!
  let g0 := s2
  let g1 := s4
  let g2 := (Q2 - 1) + H * (Q2 - 1)
  let g3 := s3
  let Φ : Nat → Nat := fun w =>
    let g := w % 16; let z := w / 16
    let x := z % 2 ^ a; let y := z / 2 ^ a
    let u0 := embU j0 j1 x
    let v0 := u0 ^^^ y
    let u := u0 ^^^ ((g / 2) % 2) * Q2 ^^^ ((g / 4) % 2) * (Q2 - 1) ^^^ ((g / 8) % 2) * d
    let v := v0 ^^^ (g % 2) * (H - 1) ^^^ ((g / 2) % 2) * Q2 ^^^ ((g / 4) % 2) * (Q2 - 1) ^^^ ((g / 8) % 2) * d
    u + H * v
  let Ψ : Nat → Nat := fun w =>
    let u := w % H; let v := w / H
    let ct := bit (m - 1) (u ^^^ v)
    let y := (u ^^^ v) ^^^ ct * (H - 1)
    let cq := bit (m - 1) u
    let u0 := u % Q2
    let c0 := bit j0 u0
    let u1 := if c0 = 0 then u0 else u0 ^^^ (Q2 - 1)
    let c1 := bit j1 u1
    let x := piU Q2 d j0 j1 u
    (ct + 2 * cq + 4 * c0 + 8 * c1) + 16 * (x + 2 ^ a * y)
  have hbQ0 : bit j0 (Q2 - 1) = 1 := bit_pow_sub_one j0 (m - 1) hj0
  have hbQ1 : bit j1 (Q2 - 1) = 1 := bit_pow_sub_one j1 (m - 1) hj1
  have hbHtop : bit (m - 1) (H - 1) = 1 := bit_pow_sub_one (m - 1) m (by omega)
  have hΦ_lt : ∀ w, w < 2 ^ (2 * m) → Φ w < 2 ^ (2 * m) := by
    intro w hw; dsimp only [Φ]
    have hz : w / 16 < Nq := by rw [hK16] at hw; exact Nat.div_lt_of_lt_mul hw
    have hx : w / 16 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    have hy : w / 16 / 2 ^ a < Q2 := by dsimp only [Nq] at hz; rw [Nat.pow_add] at hz; exact Nat.div_lt_of_lt_mul hz
    have hu0 : embU j0 j1 (w / 16 % 2 ^ a) < Q2 := hp.1 _ hx
    have hv0 : embU j0 j1 (w / 16 % 2 ^ a) ^^^ (w / 16 / 2 ^ a) < Q2 := xor_lt_two_pow hu0 hy
    have hltH : ∀ c, c < 2 → c * (H - 1) < H := fun c hc => by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
    have hltQ : ∀ c, c < 2 → c * Q2 < H := fun c hc => by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
    have hltQm : ∀ c, c < 2 → c * (Q2 - 1) < H := fun c hc => by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
    have hltd : ∀ c, c < 2 → c * d < H := fun c hc => by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
    have hu_lt : embU j0 j1 (w / 16 % 2 ^ a) ^^^ w % 16 / 2 % 2 * Q2 ^^^ w % 16 / 4 % 2 * (Q2 - 1) ^^^ w % 16 / 8 % 2 * d < H :=
      xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow (by omega) (hltQ _ (Nat.mod_lt _ (by decide))))
        (hltQm _ (Nat.mod_lt _ (by decide)))) (hltd _ (Nat.mod_lt _ (by decide)))
    have hv_lt : embU j0 j1 (w / 16 % 2 ^ a) ^^^ w / 16 / 2 ^ a ^^^ w % 16 % 2 * (H - 1) ^^^ w % 16 / 2 % 2 * Q2 ^^^
        w % 16 / 4 % 2 * (Q2 - 1) ^^^ w % 16 / 8 % 2 * d < H :=
      xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow (by omega)
        (hltH _ (Nat.mod_lt _ (by decide)))) (hltQ _ (Nat.mod_lt _ (by decide))))
        (hltQm _ (Nat.mod_lt _ (by decide)))) (hltd _ (Nat.mod_lt _ (by decide)))
    rw [hK]; have hle := Nat.mul_le_mul_left H (Nat.add_one_le_of_lt hv_lt)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have hΨ_lt : ∀ w, w < 2 ^ (2 * m) → Ψ w < 2 ^ (2 * m) := by
    intro w hw; dsimp only [Ψ]; have ⟨hu, hv⟩ := hpack_lt w hw
    have hct := b_bit_lt2 (m - 1) (w % H ^^^ w / H)
    have hcq := b_bit_lt2 (m - 1) (w % H)
    have hc0 := b_bit_lt2 j0 (w % H % Q2)
    have hc1 := b_bit_lt2 j1 (if bit j0 (w % H % Q2) = 0 then w % H % Q2 else w % H % Q2 ^^^ (Q2 - 1))
    have hx : piU Q2 d j0 j1 (w % H) < 2 ^ a := hp.2.2.2.2.2.1 (w % H)
    have hy : (w % H ^^^ w / H) ^^^ bit (m - 1) (w % H ^^^ w / H) * (H - 1) < Q2 := by
      let t := w % H ^^^ w / H
      have ht_lt : t < H := xor_lt_two_pow hu hv
      have hbt_lt := b_bit_lt2 (m - 1) t
      have htop : bit (m - 1) (t ^^^ bit (m - 1) t * (H - 1)) = 0 := by
        rw [b_bit_xor_eq]
        have hbt0 : bit (m - 1) 0 = 0 := by simp [bit]
        rcases (by omega : bit (m - 1) t = 0 ∨ bit (m - 1) t = 1) with h | h <;>
          (rw [h]; simp only [Nat.zero_mul, Nat.one_mul, hbt0, hbHtop]; try rfl)
      have hltH' : t ^^^ bit (m - 1) t * (H - 1) < H := by
        rcases (by omega : bit (m - 1) t = 0 ∨ bit (m - 1) t = 1) with h | h
        · simp [h]; exact ht_lt
        · simp only [h, Nat.one_mul]; exact xor_lt_two_pow ht_lt hHm1_lt
      have hltH2 : t ^^^ bit (m - 1) t * (H - 1) < Q2 * 2 := by
        rw [← Nat.mul_comm 2 Q2, ← hH2Q]; exact hltH'
      have hdiv2 : (t ^^^ bit (m - 1) t * (H - 1)) / Q2 < 2 := Nat.div_lt_of_lt_mul hltH2
      have htop' : (t ^^^ bit (m - 1) t * (H - 1)) / Q2 % 2 = 0 := htop
      have hdiv0 : (t ^^^ bit (m - 1) t * (H - 1)) / Q2 = 0 := by rw [← Nat.mod_eq_of_lt hdiv2]; exact htop'
      have hdm := Nat.div_add_mod (t ^^^ bit (m - 1) t * (H - 1)) Q2
      have hml := Nat.mod_lt (t ^^^ bit (m - 1) t * (H - 1)) hQ2pos
      rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm; rw [← hdm]; exact hml
    have hz_lt : piU Q2 d j0 j1 (w % H) + 2 ^ a * ((w % H ^^^ w / H) ^^^ bit (m - 1) (w % H ^^^ w / H) * (H - 1)) < Nq := by
      dsimp only [Nq]; rw [Nat.pow_add]
      change piU Q2 d j0 j1 (w % H) + 2 ^ a * ((w % H ^^^ w / H) ^^^ bit (m - 1) (w % H ^^^ w / H) * (H - 1)) < 2 ^ a * Q2
      have hle := Nat.mul_le_mul_left (2 ^ a) (Nat.add_one_le_of_lt hy)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    rw [hK16]; omega
  have hΦΨ : ∀ w, w < 2 ^ (2 * m) → Φ (Ψ w) = w := by
    intro w hw; have ⟨hu, hv⟩ := hpack_lt w hw
    dsimp only [Φ, Ψ]
    let u := w % H; let v := w / H
    let ct := bit (m - 1) (u ^^^ v); let y := (u ^^^ v) ^^^ ct * (H - 1)
    let cq := bit (m - 1) u; let u0 := u % Q2; let c0 := bit j0 u0
    let u1 := if c0 = 0 then u0 else u0 ^^^ (Q2 - 1); let c1 := bit j1 u1
    let x := piU Q2 d j0 j1 u
    have hct := b_bit_lt2 (m - 1) (u ^^^ v); have hcq := b_bit_lt2 (m - 1) u
    have hc0 := b_bit_lt2 j0 u0; have hc1 := b_bit_lt2 j1 u1
    have hx := hp.2.2.2.2.2.1 u
    have hg_lt : ct + 2 * cq + 4 * c0 + 8 * c1 < 16 := by omega
    have hm16 : ((ct + 2 * cq + 4 * c0 + 8 * c1) + 16 * (x + 2 ^ a * y)) % 16 = ct + 2 * cq + 4 * c0 + 8 * c1 := by omega
    have hd16 : ((ct + 2 * cq + 4 * c0 + 8 * c1) + 16 * (x + 2 ^ a * y)) / 16 = x + 2 ^ a * y := by omega
    rw [hm16, hd16, add_mul_pow_mod (r := a) hx, add_mul_pow_div (r := a) hx]
    have hct' : (ct + 2 * cq + 4 * c0 + 8 * c1) % 2 = ct := by omega
    have hcq' : (ct + 2 * cq + 4 * c0 + 8 * c1) / 2 % 2 = cq := by omega
    have hc0' : (ct + 2 * cq + 4 * c0 + 8 * c1) / 4 % 2 = c0 := by omega
    have hc1' : (ct + 2 * cq + 4 * c0 + 8 * c1) / 8 % 2 = c1 := by omega
    rw [hct', hcq', hc0', hc1', hp.2.2.2.2.1 u]
    have hu_eq : redU Q2 d j0 j1 u ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d = u := by
      have hu_sp : u = u0 ^^^ cq * Q2 := by
        have hlt2 : u / Q2 < 2 := by
          have hu' : u < Q2 * 2 := by rw [← Nat.mul_comm 2 Q2, ← hH2Q]; exact hu
          exact Nat.div_lt_of_lt_mul hu'
        have hcq_eq : cq = u / Q2 := by dsimp only [cq]; unfold bit; exact Nat.mod_eq_of_lt hlt2
        have hadd := xor_add_mul_pow (r := m - 1) (a1 := u0) (b1 := 0) (a2 := 0) (b2 := cq) (Nat.mod_lt u hQ2pos) hQ2pos
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at hadd
        rw [Nat.mul_comm cq Q2]; change u = u0 ^^^ 2 ^ (m - 1) * cq; rw [hadd, hcq_eq]
        change u = u % Q2 + Q2 * (u / Q2); rw [Nat.add_comm]; exact (Nat.div_add_mod u Q2).symm
      have hred_eq : redU Q2 d j0 j1 u = u0 ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
        unfold redU; dsimp only [u0, c0, u1, c1]
        have hb0' := b_bit_lt2 j0 (u % Q2)
        have hb1' := b_bit_lt2 j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1))
        rcases (by omega : bit j0 (u % Q2) = 0 ∨ bit j0 (u % Q2) = 1) with hb0 | hb0 <;>
        rcases (by omega : bit j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1)) = 0 ∨
                           bit j1 (if bit j0 (u % Q2) = 0 then u % Q2 else u % Q2 ^^^ (Q2 - 1)) = 1) with hb1 | hb1 <;>
          (simp only [hb0, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hb1 ⊢;
           simp only [hb1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.xor_zero])
      rw [hred_eq, hu_sp]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases u0.testBit i <;> cases (c0 * (Q2 - 1)).testBit i <;> cases (c1 * d).testBit i <;> cases (cq * Q2).testBit i <;> rfl
    have hv_eq : redU Q2 d j0 j1 u ^^^ y ^^^ ct * (H - 1) ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d = v := by
      have hreord := b_xor_reord6a (redU Q2 d j0 j1 u) y (ct * (H - 1)) (cq * Q2) (c0 * (Q2 - 1)) (c1 * d)
      rw [hreord, hu_eq]; dsimp only [y]; rw [xor_cancel_right, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hu_eq, hv_eq]; dsimp only [u, v]; have := Nat.div_add_mod w H; omega
  have hΨΦ : ∀ w, w < 2 ^ (2 * m) → Ψ (Φ w) = w := by
    intro w hw; dsimp only [Ψ, Φ]
    have hz : w / 16 < Nq := by rw [hK16] at hw; exact Nat.div_lt_of_lt_mul hw
    have hx : w / 16 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    have hy : w / 16 / 2 ^ a < Q2 := by dsimp only [Nq] at hz; rw [Nat.pow_add] at hz; exact Nat.div_lt_of_lt_mul hz
    let g := w % 16; let z := w / 16; let x := z % 2 ^ a; let y := z / 2 ^ a
    let ct := g % 2; let cq := g / 2 % 2; let c0 := g / 4 % 2; let c1 := g / 8 % 2
    let u0' := embU j0 j1 x ^^^ c0 * (Q2 - 1) ^^^ c1 * d
    have hu0'_lt : u0' < Q2 := by
      have h1 := hp.1 x hx
      have h2 : c0 * (Q2 - 1) < Q2 := by rcases (by omega : c0 = 0 ∨ c0 = 1) with h | h <;> simp [h] <;> omega
      have h3 : c1 * d < Q2 := by rcases (by omega : c1 = 0 ∨ c1 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow (xor_lt_two_pow h1 h2) h3
    let u := embU j0 j1 x ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d
    let v := embU j0 j1 x ^^^ y ^^^ ct * (H - 1) ^^^ cq * Q2 ^^^ c0 * (Q2 - 1) ^^^ c1 * d
    have hu_eq : u = u0' + Q2 * cq := by
      have hswap : u = u0' ^^^ cq * Q2 :=
        b_xor_swap4 (embU j0 j1 x) (cq * Q2) (c0 * (Q2 - 1)) (c1 * d)
      rw [hswap]
      have hadd := xor_add_mul_pow (r := m - 1) (a1 := u0') (b1 := 0) (a2 := 0) (b2 := cq) hu0'_lt hQ2pos
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.xor_zero, Nat.zero_xor] at hadd
      rw [Nat.mul_comm cq Q2]; exact hadd
    have hu_lt : u < H := by rw [hu_eq]; rcases b_bit_cases (g / 2) with h | h <;> (dsimp only [cq]; simp [h] <;> omega)
    have huv_xor : u ^^^ v = y ^^^ ct * (H - 1) :=
      b_xor_reord6b (embU j0 j1 x) y (ct * (H - 1)) (cq * Q2) (c0 * (Q2 - 1)) (c1 * d)
    have hct_eq : bit (m - 1) (u ^^^ v) = ct := by
      rw [huv_xor, b_bit_xor_eq, b_bit_zero_of_lt (m - 1) y hy]
      have hbtz : bit (m - 1) 0 = 0 := by simp [bit]
      rcases b_bit_cases g with h | h <;>
        (dsimp only [ct]; rw [h]; simp only [Nat.zero_mul, Nat.one_mul, hbtz, hbHtop]; try rfl)
    have hy_eq : (u ^^^ v) ^^^ ct * (H - 1) = y := by rw [huv_xor, xor_cancel_right]
    have hcq_eq : bit (m - 1) u = cq := by
      rw [hu_eq]; unfold bit; rw [add_mul_pow_div (r := m - 1) hu0'_lt]; exact Nat.mod_eq_of_lt (by omega)
    have hu_mod : u % Q2 = u0' := by rw [hu_eq]; exact add_mul_pow_mod (r := m - 1) hu0'_lt
    have hc0_eq : bit j0 u0' = c0 := by
      dsimp only [u0']; rw [b_bit_xor_eq, b_bit_xor_eq, (hp.2.1 x).1]
      have hb0_z : bit j0 0 = 0 := by simp [bit]
      rcases b_bit_cases (g / 4) with h0' | h0' <;>
      rcases b_bit_cases (g / 8) with h1' | h1' <;>
        (dsimp only [c0, c1]; rw [h0', h1']; simp only [Nat.zero_mul, Nat.one_mul, hb0_z, hbQ0, hbd0]; try rfl)
    have hu1_eq : (if bit j0 u0' = 0 then u0' else u0' ^^^ (Q2 - 1)) = embU j0 j1 x ^^^ c1 * d := by
      rw [hc0_eq]; dsimp only [u0']
      rcases b_bit_cases (g / 4) with h0' | h0'
      · dsimp only [c0]; simp [h0']
      · dsimp only [c0]; simp only [h0', show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.one_mul]
        apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
        cases (embU j0 j1 x).testBit i <;> cases (Q2 - 1).testBit i <;> cases (c1 * d).testBit i <;> rfl
    have hc1_eq : bit j1 (embU j0 j1 x ^^^ c1 * d) = c1 := by
      rw [b_bit_xor_eq, (hp.2.1 x).2]
      have hb1_z : bit j1 0 = 0 := by simp [bit]
      rcases b_bit_cases (g / 8) with h1' | h1' <;>
        (dsimp only [c1]; rw [h1']; simp only [Nat.zero_mul, Nat.one_mul, hb1_z, hbd1]; try rfl)
    have hx_eq : piU Q2 d j0 j1 u = x := by
      unfold piU redU; dsimp only; rw [hu_mod, hu1_eq, hc1_eq]
      have hred_emb : (if c1 = 0 then embU j0 j1 x ^^^ c1 * d else (embU j0 j1 x ^^^ c1 * d) ^^^ d) = embU j0 j1 x := by
        rcases b_bit_cases (g / 8) with h1' | h1'
        · dsimp only [c1]; simp [h1']
        · dsimp only [c1]; simp [h1', xor_cancel_right]
      rw [hred_emb]; unfold embU; rw [dropBit_insBit _ 0 _ (by decide), dropBit_insBit _ 0 _ (by decide)]
    have hmodH : (u + H * v) % H = u := add_mul_pow_mod (r := m) hu_lt
    have hdivH : (u + H * v) / H = v := add_mul_pow_div (r := m) hu_lt
    change (bit (m - 1) ((u + H * v) % H ^^^ (u + H * v) / H) +
            2 * bit (m - 1) ((u + H * v) % H) +
            4 * bit j0 ((u + H * v) % H % Q2) +
            8 * bit j1 (if bit j0 ((u + H * v) % H % Q2) = 0 then (u + H * v) % H % Q2 else (u + H * v) % H % Q2 ^^^ (Q2 - 1))) +
           16 * (piU Q2 d j0 j1 ((u + H * v) % H) +
             2 ^ a * (((u + H * v) % H ^^^ (u + H * v) / H) ^^^ bit (m - 1) ((u + H * v) % H ^^^ (u + H * v) / H) * (H - 1))) = w
    rw [hmodH, hdivH, hct_eq, hy_eq, hcq_eq, hu_mod, hu1_eq, hc0_eq, hc1_eq, hx_eq]
    have hz_eq : x + 2 ^ a * y = z := by dsimp only [x, y]; have := Nat.div_add_mod z (2 ^ a); omega
    rw [hz_eq]; omega
  -- XOR-linearity of `Φ`!
  have hΦ_xor : ∀ w1 w2, w1 < 2 ^ (2 * m) → w2 < 2 ^ (2 * m) → Φ (w1 ^^^ w2) = Φ w1 ^^^ Φ w2 := by
    intro w1 w2 hw1 hw2; dsimp only [Φ]
    have hg_xor : (w1 ^^^ w2) % 16 = w1 % 16 ^^^ w2 % 16 := by
      have h1 := Nat.div_add_mod w1 16; have h2 := Nat.div_add_mod w2 16
      have h := xor_add_mul_pow (r := 4) (a1 := w1 % 16) (b1 := w1 / 16) (a2 := w2 % 16) (b2 := w2 / 16)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have hw1' : w1 = w1 % 16 + 2 ^ 4 * (w1 / 16) := by omega
      have hw2' : w2 = w2 % 16 + 2 ^ 4 * (w2 / 16) := by omega
      (conv => lhs; rw [hw1', hw2', h])
      exact add_mul_pow_mod (r := 4) (xor_lt_two_pow (r := 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    have hz_xor : (w1 ^^^ w2) / 16 = w1 / 16 ^^^ w2 / 16 := by
      have h := xor_add_mul_pow (r := 4) (a1 := w1 % 16) (b1 := w1 / 16) (a2 := w2 % 16) (b2 := w2 / 16)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      have hw1' : w1 = w1 % 16 + 2 ^ 4 * (w1 / 16) := by omega
      have hw2' : w2 = w2 % 16 + 2 ^ 4 * (w2 / 16) := by omega
      (conv => lhs; rw [hw1', hw2', h])
      exact add_mul_pow_div (r := 4) (xor_lt_two_pow (r := 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
    have hx_xor : (w1 / 16 ^^^ w2 / 16) % 2 ^ a = w1 / 16 % 2 ^ a ^^^ w2 / 16 % 2 ^ a := by
      have h := xor_add_mul_pow (r := a) (a1 := w1 / 16 % 2 ^ a) (b1 := w1 / 16 / 2 ^ a)
        (a2 := w2 / 16 % 2 ^ a) (b2 := w2 / 16 / 2 ^ a) (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.mod_lt _ (Nat.two_pow_pos a))
      have h1' : w1 / 16 = w1 / 16 % 2 ^ a + 2 ^ a * (w1 / 16 / 2 ^ a) := by have := Nat.div_add_mod (w1 / 16) (2 ^ a); omega
      have h2' : w2 / 16 = w2 / 16 % 2 ^ a + 2 ^ a * (w2 / 16 / 2 ^ a) := by have := Nat.div_add_mod (w2 / 16) (2 ^ a); omega
      (conv => lhs; rw [h1', h2', h])
      exact add_mul_pow_mod (r := a) (xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.mod_lt _ (Nat.two_pow_pos a)))
    have hy_xor : (w1 / 16 ^^^ w2 / 16) / 2 ^ a = w1 / 16 / 2 ^ a ^^^ w2 / 16 / 2 ^ a := by
      have h := xor_add_mul_pow (r := a) (a1 := w1 / 16 % 2 ^ a) (b1 := w1 / 16 / 2 ^ a)
        (a2 := w2 / 16 % 2 ^ a) (b2 := w2 / 16 / 2 ^ a) (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.mod_lt _ (Nat.two_pow_pos a))
      have h1' : w1 / 16 = w1 / 16 % 2 ^ a + 2 ^ a * (w1 / 16 / 2 ^ a) := by have := Nat.div_add_mod (w1 / 16) (2 ^ a); omega
      have h2' : w2 / 16 = w2 / 16 % 2 ^ a + 2 ^ a * (w2 / 16 / 2 ^ a) := by have := Nat.div_add_mod (w2 / 16) (2 ^ a); omega
      (conv => lhs; rw [h1', h2', h])
      exact add_mul_pow_div (r := a) (xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.mod_lt _ (Nat.two_pow_pos a)))
    rw [hg_xor, hz_xor, hx_xor, hy_xor, hp.2.2.1]
    have hlt_u : ∀ w, w < 2 ^ (2 * m) →
        embU j0 j1 (w / 16 % 2 ^ a) ^^^ w % 16 / 2 % 2 * Q2 ^^^ w % 16 / 4 % 2 * (Q2 - 1) ^^^ w % 16 / 8 % 2 * d < H := by
      intro w hw
      have h1 : embU j0 j1 (w / 16 % 2 ^ a) < H :=
        Nat.lt_trans (hp.1 (w / 16 % 2 ^ a) (Nat.mod_lt (w / 16) (Nat.two_pow_pos a))) hQ2lt
      have h2 : w % 16 / 2 % 2 * Q2 < H := by rcases (by omega : w % 16 / 2 % 2 = 0 ∨ w % 16 / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
      have h3 : w % 16 / 4 % 2 * (Q2 - 1) < H := by rcases (by omega : w % 16 / 4 % 2 = 0 ∨ w % 16 / 4 % 2 = 1) with h | h <;> simp [h] <;> omega
      have h4 : w % 16 / 8 % 2 * d < H := by rcases (by omega : w % 16 / 8 % 2 = 0 ∨ w % 16 / 8 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow h1 h2) h3) h4
    rw [hpack_xor _ _ _ _ (hlt_u w1 hw1) (hlt_u w2 hw2)]
    have hbit_g : ∀ j, j < 4 → ((w1 % 16 ^^^ w2 % 16) / 2 ^ j) % 2 = (w1 % 16 / 2 ^ j % 2 + w2 % 16 / 2 ^ j % 2) % 2 := fun j _ =>
      b_bit_xor_eq j (w1 % 16) (w2 % 16)
    have hcmul : ∀ a1 a2 t : Nat, a1 < 2 → a2 < 2 → ((a1 + a2) % 2) * t = a1 * t ^^^ a2 * t := fun a1 a2 t h1 h2 => by
      rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl <;>
      rcases (by omega : a2 = 0 ∨ a2 = 1) with rfl | rfl <;> simp [Nat.xor_self]
    have hb0 : (w1 % 16 ^^^ w2 % 16) % 2 = (w1 % 16 % 2 + w2 % 16 % 2) % 2 := by simpa using hbit_g 0 (by decide)
    have hb1 : (w1 % 16 ^^^ w2 % 16) / 2 % 2 = (w1 % 16 / 2 % 2 + w2 % 16 / 2 % 2) % 2 := by simpa using hbit_g 1 (by decide)
    have hb2 : (w1 % 16 ^^^ w2 % 16) / 4 % 2 = (w1 % 16 / 4 % 2 + w2 % 16 / 4 % 2) % 2 := by simpa using hbit_g 2 (by decide)
    have hb3 : (w1 % 16 ^^^ w2 % 16) / 8 % 2 = (w1 % 16 / 8 % 2 + w2 % 16 / 8 % 2) % 2 := by simpa using hbit_g 3 (by decide)
    rw [hb0, hb1, hb2, hb3,
        hcmul _ _ (H - 1) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        hcmul _ _ Q2 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        hcmul _ _ (Q2 - 1) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        hcmul _ _ d (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    congr 1
    · exact xor_reord4 _ _ _ _ _ _ _ _
    · congr 1; exact xor_reord6 _ _ _ _ _ _ _ _ _ _ _ _
  -- Eigenfunction action of `G_16` on `pack2D m F (Φ (g + 16 * z))`!
  -- `g0 = (0, H-1)` has sign `+1`; `g1 = (Q2, Q2)` has sign `e4`; `g2 = (Q2-1, Q2-1)` has sign `e4`; `g3 = (d, d)` has sign `+1`!
  -- So `eG g := if (g / 2 % 2 + g / 4 % 2) % 2 = 0 then 1 else e4`!
  let eG : Nat → Int := fun g => if (g / 2 % 2 + g / 4 % 2) % 2 = 0 then 1 else e4
  have heG_pm1 : ∀ g, eG g = 1 ∨ eG g = -1 := fun g => by dsimp only [eG]; split; exact Or.inl rfl; exact he4
  have heG_xor : ∀ g h, g < 16 → h < 16 → eG (g ^^^ h) = eG g * eG h := by
    intro g h _ _; dsimp only [eG]
    have hb1 : (g ^^^ h) / 2 % 2 = (g / 2 % 2 + h / 2 % 2) % 2 := b_bit_xor_eq 1 g h
    have hb2 : (g ^^^ h) / 4 % 2 = (g / 4 % 2 + h / 4 % 2) % 2 := b_bit_xor_eq 2 g h
    rw [hb1, hb2]; exact b_eG_xor_step (g / 2 % 2) (g / 4 % 2) (h / 2 % 2) (h / 4 % 2) e4 he4
  let Fq : Nat → Int := pack2D_ab a (fun x y => F (embU j0 j1 x) (embU j0 j1 x ^^^ y))
  have hF_eval : ∀ g z, g < 16 → z < Nq → pack2D m F (Φ (g + 16 * z)) = eG g * Fq z := by
    intro g z hg hz
    have hw : g + 16 * z < 2 ^ (2 * m) := by rw [hK16]; omega
    have hx : z % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    have hy : z / 2 ^ a < Q2 := by dsimp only [Nq] at hz; rw [Nat.pow_add] at hz; exact Nat.div_lt_of_lt_mul hz
    have hu0 : embU j0 j1 (z % 2 ^ a) < Q2 := hp.1 _ hx
    have hv0 : embU j0 j1 (z % 2 ^ a) ^^^ (z / 2 ^ a) < Q2 := xor_lt_two_pow hu0 hy
    have hm16 : (g + 16 * z) % 16 = g := by omega
    have hd16 : (g + 16 * z) / 16 = z := by omega
    dsimp only [Φ, Fq]; unfold pack2D pack2D_ab; rw [hm16, hd16]
    let u0 := embU j0 j1 (z % 2 ^ a); let v0 := u0 ^^^ (z / 2 ^ a)
    have hlt_u : u0 ^^^ g / 2 % 2 * Q2 ^^^ g / 4 % 2 * (Q2 - 1) ^^^ g / 8 % 2 * d < H := by
      have h2 : g / 2 % 2 * Q2 < H := by rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
      have h3 : g / 4 % 2 * (Q2 - 1) < H := by rcases (by omega : g / 4 % 2 = 0 ∨ g / 4 % 2 = 1) with h | h <;> simp [h] <;> omega
      have h4 : g / 8 % 2 * d < H := by rcases (by omega : g / 8 % 2 = 0 ∨ g / 8 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow (xor_lt_two_pow (xor_lt_two_pow (by omega) h2) h3) h4
    rw [show 2 ^ m = H from rfl, add_mul_pow_mod (r := m) hlt_u, add_mul_pow_div (r := m) hlt_u]
    -- Peel off `d`, `Q2 - 1`, `Q2`, and `H - 1` one by one!
    have hQm1_act : ∀ u v, u < H → v < H → F (u ^^^ (Q2 - 1)) (v ^^^ (Q2 - 1)) = e4 * F u v := by
      intro u v hu hv
      have heq : ∀ x, x ^^^ (Q2 - 1) = (x ^^^ Q2) ^^^ (H - 1) := fun x => by
        rw [← hQ_xor_Qm1, Nat.xor_assoc x Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1), Nat.xor_self, Nat.zero_xor]
      rw [heq u, heq v, hF1 _ _ (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow (xor_lt_two_pow hv hQ2lt) hHm1_lt),
          hF2 _ _ (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow hv hQ2lt), hF4 u v hu hv]
    have step_d : ∀ u v, u < H → v < H → F (u ^^^ g / 8 % 2 * d) (v ^^^ g / 8 % 2 * d) = F u v := fun u v hu hv => by
      rcases (by omega : g / 8 % 2 = 0 ∨ g / 8 % 2 = 1) with h | h
      · simp [h]
      · simp only [h, Nat.one_mul]; exact hF3 u v hu hv
    have step_Qm : ∀ u v, u < H → v < H → F (u ^^^ g / 4 % 2 * (Q2 - 1)) (v ^^^ g / 4 % 2 * (Q2 - 1)) =
        (if g / 4 % 2 = 0 then 1 else e4) * F u v := fun u v hu hv => by
      rcases (by omega : g / 4 % 2 = 0 ∨ g / 4 % 2 = 1) with h | h
      · simp [h]
      · simp only [h, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.one_mul]; exact hQm1_act u v hu hv
    have step_Q : ∀ u v, u < H → v < H → F (u ^^^ g / 2 % 2 * Q2) (v ^^^ g / 2 % 2 * Q2) =
        (if g / 2 % 2 = 0 then 1 else e4) * F u v := fun u v hu hv => by
      rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h
      · simp [h]
      · simp only [h, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.one_mul]; exact hF4 u v hu hv
    have step_H : ∀ u v, u < H → v < H → F u (v ^^^ g % 2 * (H - 1)) = F u v := fun u v hu hv => by
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h
      · simp [h]
      · simp only [h, Nat.one_mul]; exact hF2 u v hu hv
    have hu0H : u0 < H := Nat.lt_trans hu0 hQ2lt
    have hv0H : v0 < H := Nat.lt_trans hv0 hQ2lt
    have hlt_u2 : u0 ^^^ g / 2 % 2 * Q2 < H := by
      have h2 : g / 2 % 2 * Q2 < H := by rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow hu0H h2
    have hlt_u3 : u0 ^^^ g / 2 % 2 * Q2 ^^^ g / 4 % 2 * (Q2 - 1) < H := by
      have h3 : g / 4 % 2 * (Q2 - 1) < H := by rcases (by omega : g / 4 % 2 = 0 ∨ g / 4 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow hlt_u2 h3
    have hlt_v1 : v0 ^^^ g % 2 * (H - 1) < H := by
      have h1 : g % 2 * (H - 1) < H := by rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow hv0H h1
    have hlt_v2 : v0 ^^^ g % 2 * (H - 1) ^^^ g / 2 % 2 * Q2 < H := by
      have h2 : g / 2 % 2 * Q2 < H := by rcases (by omega : g / 2 % 2 = 0 ∨ g / 2 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow hlt_v1 h2
    have hlt_v3 : v0 ^^^ g % 2 * (H - 1) ^^^ g / 2 % 2 * Q2 ^^^ g / 4 % 2 * (Q2 - 1) < H := by
      have h3 : g / 4 % 2 * (Q2 - 1) < H := by rcases (by omega : g / 4 % 2 = 0 ∨ g / 4 % 2 = 1) with h | h <;> simp [h] <;> omega
      exact xor_lt_two_pow hlt_v2 h3
    rw [step_d _ _ hlt_u3 hlt_v3, step_Qm _ _ hlt_u2 hlt_v2, step_Q _ _ hu0H hlt_v1, step_H _ _ hu0H hv0H]
    rw [← Int.mul_assoc]; congr 1; exact b_eG_eval_step g e4 he4
  -- Compute `auto1D (2*m) (pack2D m F) (Φ (h + 16 * cz)) = 16 * eG h * auto1D (a + b) Fq cz`!
  have hauto_eq : ∀ h cz, h < 16 → cz < Nq →
      auto1D (2 * m) (pack2D m F) (Φ (h + 16 * cz)) = 16 * eG h * auto1D (a + b) Fq cz := by
    intro h cz hh hcz
    have hw : h + 16 * cz < 2 ^ (2 * m) := by rw [hK16]; omega
    unfold auto1D
    have hre := sumInt_bij' (n := 2 ^ (2 * m))
      (f := fun x => pack2D m F x * pack2D m F (x ^^^ Φ (h + 16 * cz)))
      (g := fun w' => pack2D m F (Φ w') * pack2D m F (Φ w' ^^^ Φ (h + 16 * cz)))
      Φ Ψ hΦ_lt hΨ_lt hΦΨ hΨΦ (fun _ _ => rfl)
    rw [hre, hK16, sumInt_mul_split 16 Nq, sumInt_swap]
    have hpt : ∀ g z, g < 16 → z < Nq →
        pack2D m F (Φ (g + 16 * z)) * pack2D m F (Φ (g + 16 * z) ^^^ Φ (h + 16 * cz)) =
        eG h * (Fq z * Fq (z ^^^ cz)) := by
      intro g z hg hz
      have hw' : g + 16 * z < 2 ^ (2 * m) := by rw [hK16]; omega
      rw [← hΦ_xor _ _ hw' hw]
      have hxor_gz : (g + 16 * z) ^^^ (h + 16 * cz) = (g ^^^ h) + 16 * (z ^^^ cz) :=
        xor_add_mul_pow (r := 4) (a1 := g) (b1 := z) (a2 := h) (b2 := cz) hg hh
      have hgh16 : g ^^^ h < 16 := xor_lt_two_pow (r := 4) hg hh
      have hzcNq : z ^^^ cz < Nq := xor_lt_two_pow (r := a + b) hz hcz
      rw [hxor_gz, hF_eval g z hg hz, hF_eval (g ^^^ h) (z ^^^ cz) hgh16 hzcNq,
          heG_xor g h hg hh]
      exact b_ring_auto_e (eG g) (eG h) (Fq z) (Fq (z ^^^ cz)) (heG_pm1 g)
    have hcongr : sumInt 16 (fun g => sumInt Nq (fun z => pack2D m F (Φ (g + 16 * z)) * pack2D m F (Φ (g + 16 * z) ^^^ Φ (h + 16 * cz)))) =
        sumInt 16 (fun _ => eG h * sumInt Nq (fun z => Fq z * Fq (z ^^^ cz))) :=
      sumInt_congr (fun g hg => by rw [sumInt_congr (fun z hz => hpt g z hg hz), sumInt_mul_left])
    rw [hcongr, sumInt_const]; change 16 * (eG h * sumInt Nq _) = 16 * eG h * sumInt Nq _; rw [Int.mul_assoc]
  -- Sum squares over all `c < 2^(2*m)` via `Φ`!
  have hsum_sq : sumInt (2 ^ (2 * m)) (fun c => auto1D (2 * m) (pack2D m F) c * auto1D (2 * m) (pack2D m F) c) =
      4096 * A4 (a + b) Fq := by
    have hre := sumInt_bij' (n := 2 ^ (2 * m))
      (f := fun c => auto1D (2 * m) (pack2D m F) c * auto1D (2 * m) (pack2D m F) c)
      (g := fun w => auto1D (2 * m) (pack2D m F) (Φ w) * auto1D (2 * m) (pack2D m F) (Φ w))
      Φ Ψ hΦ_lt hΨ_lt hΦΨ hΨΦ (fun _ _ => rfl)
    rw [hre, hK16, sumInt_mul_split 16 Nq, sumInt_swap]
    have hcongr : sumInt 16 (fun h => sumInt Nq (fun cz =>
        auto1D (2 * m) (pack2D m F) (Φ (h + 16 * cz)) * auto1D (2 * m) (pack2D m F) (Φ (h + 16 * cz)))) =
        sumInt 16 (fun _ => 256 * A4 (a + b) Fq) :=
      sumInt_congr (fun h hh => by
        unfold A4
        have h1 : sumInt Nq (fun cz => auto1D (2 * m) (pack2D m F) (Φ (h + 16 * cz)) * auto1D (2 * m) (pack2D m F) (Φ (h + 16 * cz))) =
            sumInt Nq (fun cz => 256 * auto1D (a + b) Fq cz ^ 2) :=
          sumInt_congr (fun cz hcz => by rw [hauto_eq h cz hh hcz]; exact b_ring_sq_eh (eG h) _ (heG_pm1 h))
        rw [h1, sumInt_mul_left])
    rw [hcongr, sumInt_const]; change (16 : Int) * (256 * A4 (a + b) Fq) = 4096 * A4 (a + b) Fq
    rw [← Int.mul_assoc]; rfl
  rw [hsum_sq]; exact b_ring_2_4096 M (A4 (a + b) Fq)

/-- **SECTION 4 PART (A)**:
    For ALL `k ≥ 7` and ALL `1 ≤ d ≤ Q2 - 2`, choosing `j0, j1 < m - 1` with `bit j0 d = 0, bit j1 d = 1`,
    let `bm_q := pack2D_ab (m - 3) (fun x y => bm_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ y))`.
    Then `16 ∣ (u00_val k d + u01_val k d - 2 * A4 (2*m - 4) bm_q - 12)` AND
    `sum_{bu, bv < H} wht2D m (bm_fn k d) bu bv ^ 4 = 32768 * M * A4 (2*m - 4) bm_q`! -/
theorem bulk_partA_mod16 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 4) - 2) :
    let m := k - 3; let H := 2 ^ m; let M : Int := (2 : Int) ^ (2 * k - 9)
    ∃ A_bm : Int,
      sumInt H (fun bu => sumInt H (fun bv => wht2D m (bm_fn k d) bu bv ^ 4)) = 32768 * M * A_bm ∧
      (16 : Int) ∣ (u00_val k d + u01_val k d - 2 * A_bm - 12) := by
  dsimp only
  let m := k - 3; let H := 2 ^ m; let Q2 := 2 ^ (k - 4); let a := m - 3; let b := m - 1
  let M : Int := (2 : Int) ^ (2 * k - 9)
  have hm4 : m ≥ 4 := by omega
  have hQ2_eq : 2 ^ (m - 1) = Q2 := by dsimp only [Q2, m]; congr 1
  have hM_eq : (2 : Int) ^ (2 * m - 3) = M := by dsimp only [M, m]; congr 1; omega
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos (k - 4)
  have hd_lt_Q2 : d < Q2 := by omega
  have hQm1_lt : Q2 - 1 < Q2 := by omega
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hQ2lt : Q2 < H := by omega
  have hHm1_lt : H - 1 < H := by omega
  -- Pick `j0, j1 < m - 1` with `bit j0 d = 0` and `bit j1 d = 1`!
  rcases exists_set_bit (r := m - 1) (by rw [hQ2_eq]; exact hd_lt_Q2) (by omega) with ⟨j1, hj1, hbd1⟩
  have hd'_ne : d ^^^ (Q2 - 1) ≠ 0 := by rw [xor_pow_sub_one_eq_sub hd_lt_Q2]; omega
  rcases exists_set_bit (r := m - 1) (by rw [hQ2_eq]; exact xor_lt_two_pow hd_lt_Q2 hQm1_lt) hd'_ne with ⟨j0, hj0, hbd0'⟩
  have hbd0 : bit j0 d = 0 := by
    rw [b_bit_xor_eq, show bit j0 (Q2 - 1) = 1 from by rw [← hQ2_eq]; exact bit_pow_sub_one j0 (m - 1) hj0] at hbd0'
    have := b_bit_lt2 j0 d; omega
  have hp := embU_piU_props m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1
  dsimp only at hp; rw [hQ2_eq] at hp
  have hpr := a_bp_bm_props k d hk hd_lt_Q2; dsimp only at hpr
  have hsl := slices_4_props k d hk hd1 hd2; dsimp only at hsl
  -- Apply `G16_W4_eq_A4` to `F_add := a + bp`, `F_sub := a - bp`, and `bm_fn k d`!
  let F_add : Nat → Nat → Int := fun u v => a_fn k d u v + bp_fn k d u v
  let F_sub : Nat → Nat → Int := fun u v => a_fn k d u v - bp_fn k d u v
  have hG_add := G16_W4_eq_A4 m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1 1 (Or.inl rfl) F_add
    (fun u v hu hv => by dsimp only [F_add]; rw [(hpr.2.1 u v hu hv).1, (hpr.2.2.1 u v hu hv).1])
    (fun u v hu hv => by dsimp only [F_add]; rw [(hpr.2.1 u v hu hv).2.1, (hpr.2.2.1 u v hu hv).2.1])
    (fun u v hu hv => by dsimp only [F_add]; rw [(hpr.2.1 u v hu hv).2.2.1, (hpr.2.2.1 u v hu hv).2.2.1])
    (fun u v hu hv => by dsimp only [F_add]; rw [hQ2_eq, Int.one_mul, (hpr.2.1 u v hu hv).2.2.2.1, (hpr.2.2.1 u v hu hv).2.2.2.1])
  have hG_sub := G16_W4_eq_A4 m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1 1 (Or.inl rfl) F_sub
    (fun u v hu hv => by dsimp only [F_sub]; rw [(hpr.2.1 u v hu hv).1, (hpr.2.2.1 u v hu hv).1])
    (fun u v hu hv => by dsimp only [F_sub]; rw [(hpr.2.1 u v hu hv).2.1, (hpr.2.2.1 u v hu hv).2.1])
    (fun u v hu hv => by dsimp only [F_sub]; rw [(hpr.2.1 u v hu hv).2.2.1, (hpr.2.2.1 u v hu hv).2.2.1])
    (fun u v hu hv => by dsimp only [F_sub]; rw [hQ2_eq, Int.one_mul, (hpr.2.1 u v hu hv).2.2.2.1, (hpr.2.2.1 u v hu hv).2.2.2.1])
  have hG_bm := G16_W4_eq_A4 m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1 (-1) (Or.inr rfl) (bm_fn k d)
    (fun u v hu hv => (hpr.2.2.2 u v hu hv).1)
    (fun u v hu hv => (hpr.2.2.2 u v hu hv).2.1)
    (fun u v hu hv => (hpr.2.2.2 u v hu hv).2.2.1)
    (fun u v hu hv => by rw [hQ2_eq, Int.neg_one_mul]; exact (hpr.2.2.2 u v hu hv).2.2.2.1)
  dsimp only at hG_add hG_sub hG_bm; rw [hQ2_eq, hM_eq] at hG_add hG_sub hG_bm
  let ap_q : Nat → Nat → Int := fun x y => a_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ y)
  let bp_q : Nat → Nat → Int := fun x y => bp_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ y)
  let bm_q : Nat → Nat → Int := fun x y => bm_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ y)
  let A_add := A4 (a + b) (pack2D_ab a (fun x y => ap_q x y + bp_q x y))
  let A_sub := A4 (a + b) (pack2D_ab a (fun x y => ap_q x y - bp_q x y))
  let A_bm := A4 (a + b) (pack2D_ab a bm_q)
  -- Relate `u00_sum` and `u01_sum` to `A_add`, `A_sub`, `A_bm` via disjoint Fourier supports (`chi = +1` vs `-1`)!
  have hsplit_pow4 : ∀ (s eps : Int) (F1 : Nat → Nat → Int),
      (s = 1 ∨ s = -1) → (eps = 1 ∨ eps = -1) →
      (∀ bu bv, bu < H → bv < H → (16 : Int) ∣ wht2D m F1 bu bv) →
      (∀ bu bv, bu < H → bv < H → chi m bu Q2 * chi m bv Q2 ≠ 1 → wht2D m F1 bu bv = 0) →
      ∀ (G : Nat → Nat → Int), (∀ u v, u < H → v < H → G u v = s * (F1 u v + eps * bm_fn k d u v)) →
      65536 * sumInt H (fun bu => sumInt H (fun bv => (wht2D m G bu bv / 16) ^ 4)) =
      sumInt H (fun bu => sumInt H (fun bv => wht2D m F1 bu bv ^ 4)) +
      sumInt H (fun bu => sumInt H (fun bv => wht2D m (bm_fn k d) bu bv ^ 4)) := by
    intro s eps F1 hs heps h16_1 hvan_1 G hG_eq
    rw [← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro bu hbu
    rw [← sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr; intro bv hbv
    have hwG : wht2D m G bu bv = s * (wht2D m F1 bu bv + eps * wht2D m (bm_fn k d) bu bv) := by
      rw [wht2D_congr hG_eq bu bv]
      unfold wht2D
      have h1 : sumInt H (fun u => sumInt H (fun v => s * (F1 u v + eps * bm_fn k d u v) * chi m bu u * chi m bv v)) =
          s * sumInt H (fun u => sumInt H (fun v => F1 u v * chi m bu u * chi m bv v + eps * (bm_fn k d u v * chi m bu u * chi m bv v))) := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro u _
        rw [← sumInt_mul_left]; apply sumInt_congr; intro v _
        exact b_ring_lin_wht s (F1 u v) eps (bm_fn k d u v) (chi m bu u) (chi m bv v)
      rw [h1]; congr 1
      rw [sumInt_congr (fun u _ => by rw [sumInt_add, sumInt_mul_left]), sumInt_add, sumInt_mul_left]
    rw [hwG]
    rcases h16_1 bu bv hbu hbv with ⟨q1, hq1⟩
    rcases hG_bm.1 bu bv hbu hbv with ⟨q2, hq2⟩
    have hc_pm : chi m bu Q2 * chi m bv Q2 = 1 ∨ chi m bu Q2 * chi m bv Q2 = -1 := by
      rcases signBit_cases (dot2 m bu Q2) with h1 | h1 <;> rcases signBit_cases (dot2 m bv Q2) with h2 | h2 <;>
        (unfold chi; rw [h1, h2]; decide)
    rcases hc_pm with hc1 | hcm1
    · have h0 := hG_bm.2.1 bu bv hbu hbv (by rw [hc1]; decide)
      rw [h0, hq1]; rcases hs with rfl | rfl <;> rcases heps with rfl | rfl <;>
        (simp only [Int.mul_zero, Int.add_zero, Int.one_mul, Int.neg_one_mul];
         first
         | (rw [b_div16_mul, b_ring_pow4_16]; exact (Int.add_zero _).symm)
         | (rw [b_div16_neg, b_ring_neg_pow4, b_ring_pow4_16]; exact (Int.add_zero _).symm))
    · have h0 := hvan_1 bu bv hbu hbv (by rw [hcm1]; decide)
      rw [h0, hq2]; rcases hs with rfl | rfl <;> rcases heps with rfl | rfl <;>
        (simp only [Int.zero_add, Int.one_mul, Int.neg_one_mul, Int.neg_neg];
         first
         | (rw [b_div16_mul, b_ring_pow4_16]; exact (Int.zero_add _).symm)
         | (rw [b_div16_neg, b_ring_neg_pow4, b_ring_pow4_16]; exact (Int.zero_add _).symm))
  have hu00_65 : 65536 * u00_sum k d = 32768 * M * A_sub + 32768 * M * A_bm := by
    unfold u00_sum
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1'
    · have h := hsplit_pow4 1 (-1) F_sub (Or.inl rfl) (Or.inr rfl) hG_sub.1 hG_sub.2.1 (g00_fn k d) (fun u v hu hv => by
        rw [((g00_g01_eq_a_b k d u v hk).1 hd0).1, (hpr.1 u v hu hv).2.2.2.2]; dsimp only [F_sub]; omega)
      rw [h, hG_sub.2.2, hG_bm.2.2]
    · have h := hsplit_pow4 (-1) (-1) F_sub (Or.inr rfl) (Or.inr rfl) hG_sub.1 hG_sub.2.1 (g00_fn k d) (fun u v hu hv => by
        rw [((g00_g01_eq_a_b k d u v hk).2 hd1').1, (hpr.1 u v hu hv).2.2.2.2]; dsimp only [F_sub]; omega)
      rw [h, hG_sub.2.2, hG_bm.2.2]
  have hu01_65 : 65536 * u01_sum k d = 32768 * M * A_add + 32768 * M * A_bm := by
    unfold u01_sum
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1'
    · have h := hsplit_pow4 1 1 F_add (Or.inl rfl) (Or.inl rfl) hG_add.1 hG_add.2.1 (g01_fn k d) (fun u v hu hv => by
        rw [((g00_g01_eq_a_b k d u v hk).1 hd0).2, (hpr.1 u v hu hv).2.2.2.2]; dsimp only [F_add]; omega)
      rw [h, hG_add.2.2, hG_bm.2.2]
    · have h := hsplit_pow4 (-1) 1 F_add (Or.inr rfl) (Or.inl rfl) hG_add.1 hG_add.2.1 (g01_fn k d) (fun u v hu hv => by
        rw [((g00_g01_eq_a_b k d u v hk).2 hd1').2, (hpr.1 u v hu hv).2.2.2.2]; dsimp only [F_add]; omega)
      rw [h, hG_add.2.2, hG_bm.2.2]
  have hMpos : 0 < M := by dsimp only [M]; have := Nat.two_pow_pos (2 * k - 9); exact_mod_cast this
  have hpair := pair_sq4_eq_uns2 k d hk hd1 (by show d ≤ H - 2; omega)
  rcases hpair.1 with ⟨v0, hv0⟩; rcases hpair.2.1 with ⟨v1, hv1⟩
  have hval_sum : 2 * (u00_val k d + u01_val k d) = A_add + A_sub + 2 * A_bm := by
    have h1 := Int.eq_of_mul_eq_mul_left (by decide : (32768 : Int) ≠ 0)
      (b_ring_u00_u01_rel M (u00_sum k d) (u01_sum k d) A_add A_sub A_bm hu00_65 hu01_65)
    rw [hv0, hv1] at h1
    have h2 := Int.eq_of_mul_eq_mul_left (by omega : M ≠ 0) (b_ring_M_cancel M v0 v1 _ h1)
    have hv0_eq : u00_val k d = v0 := by unfold u00_val; rw [hv0]; exact Int.mul_ediv_cancel_left v0 (by omega)
    have hv1_eq : u01_val k d = v1 := by unfold u01_val; rw [hv1]; exact Int.mul_ediv_cancel_left v1 (by omega)
    rw [hv0_eq, hv1_eq]; exact h2
  -- Now apply `lemma_tau_prod_lhs_mod16 a b` to `(ap_q, bp_q, bm_q)` with `φ := piU Q2 d j0 j1`!
  have hQ_xor_Qm1 : Q2 ^^^ (Q2 - 1) = H - 1 := by
    have := xor_add_mul_pow (r := k - 4) (a1 := Q2 - 1) (b1 := 0) (a2 := 0) (b2 := 1) hQm1_lt hQ2pos
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.xor_zero, Nat.zero_xor] at this
    rw [Nat.xor_comm]; show (Q2 - 1) ^^^ Q2 = H - 1; rw [show (Q2 - 1) ^^^ Q2 = (Q2 - 1) + Q2 from this]; omega
  have hτ_gen : ∀ (F : Nat → Nat → Int) (e4 : Int), (e4 = 1 ∨ e4 = -1) →
      (∀ u v, u < H → v < H → F (u ^^^ (H - 1)) v = F u v ∧ F u (v ^^^ (H - 1)) = F u v ∧
        F (u ^^^ d) (v ^^^ d) = F u v ∧ F (u ^^^ Q2) (v ^^^ Q2) = e4 * F u v ∧ F v u = F u v) →
      ∀ x y, x < 2 ^ a → y < Q2 →
        F (embU j0 j1 (x ^^^ piU Q2 d j0 j1 y)) (embU j0 j1 (x ^^^ piU Q2 d j0 j1 y) ^^^ y) *
        F (embU j0 j1 (x ^^^ piU Q2 d j0 j1 y)) (embU j0 j1 (x ^^^ piU Q2 d j0 j1 y) ^^^ y) =
        F (embU j0 j1 x) (embU j0 j1 x ^^^ y) * F (embU j0 j1 x) (embU j0 j1 x ^^^ y) := by
    intro F e4 he4 hFs x y hx hy
    rw [hp.2.2.1, hp.2.2.2.2.1 y]
    -- Write `redU Q2 d j0 j1 y = y ^^^ c0 * (Q2 - 1) ^^^ c1 * d` (`c0, c1 ∈ {0, 1}`):
    have hrf : ∃ c0 c1 : Nat, c0 < 2 ∧ c1 < 2 ∧ redU Q2 d j0 j1 y = y ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
      unfold redU; rw [Nat.mod_eq_of_lt hy]; dsimp only
      by_cases h0 : bit j0 y = 0
      · simp only [h0, ↓reduceIte]
        by_cases h1 : bit j1 y = 0
        · simp only [h1, ↓reduceIte]; exact ⟨0, 0, by decide, by decide, by simp⟩
        · simp only [h1, ↓reduceIte]; exact ⟨0, 1, by decide, by decide, by simp⟩
      · simp only [h0, ↓reduceIte]
        by_cases h1 : bit j1 (y ^^^ (Q2 - 1)) = 0
        · simp only [h1, ↓reduceIte]; exact ⟨1, 0, by decide, by decide, by simp⟩
        · simp only [h1, ↓reduceIte]; exact ⟨1, 1, by decide, by decide, by simp⟩
    rcases hrf with ⟨c0, c1, hc0, hc1, hred_eq⟩
    let u := embU j0 j1 x; let v := u ^^^ y
    have huQ : u < Q2 := hp.1 x hx; have hvQ : v < Q2 := xor_lt_two_pow huQ hy
    have hu' : u ^^^ redU Q2 d j0 j1 y = v ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
      rw [hred_eq]; dsimp only [v]; rw [← Nat.xor_assoc, ← Nat.xor_assoc]
    have hv' : (u ^^^ redU Q2 d j0 j1 y) ^^^ y = u ^^^ c0 * (Q2 - 1) ^^^ c1 * d := by
      rw [hu']; dsimp only [v]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases u.testBit i <;> cases y.testBit i <;> cases (c0 * (Q2 - 1)).testBit i <;> cases (c1 * d).testBit i <;> rfl
    rw [hv', hu']
    have hQm1_act : ∀ p q, p < H → q < H → F (p ^^^ (Q2 - 1)) (q ^^^ (Q2 - 1)) = e4 * F p q := by
      intro p q hp' hq'
      have heq : ∀ z, z ^^^ (Q2 - 1) = (z ^^^ Q2) ^^^ (H - 1) := fun z => by
        rw [← hQ_xor_Qm1, Nat.xor_assoc z Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1), Nat.xor_self, Nat.zero_xor]
      rw [heq p, heq q, (hFs _ _ (xor_lt_two_pow hp' hQ2lt) (xor_lt_two_pow (xor_lt_two_pow hq' hQ2lt) hHm1_lt)).1,
          (hFs _ _ (xor_lt_two_pow hp' hQ2lt) (xor_lt_two_pow hq' hQ2lt)).2.1, (hFs p q hp' hq').2.2.2.1]
    have hstep1 : F (v ^^^ c0 * (Q2 - 1) ^^^ c1 * d) (u ^^^ c0 * (Q2 - 1) ^^^ c1 * d) =
        F (v ^^^ c0 * (Q2 - 1)) (u ^^^ c0 * (Q2 - 1)) := by
      rcases (by omega : c1 = 0 ∨ c1 = 1) with rfl | rfl
      · simp
      · simp only [Nat.one_mul]
        have h1 : v ^^^ c0 * (Q2 - 1) < H := by
          rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl
          · simp only [Nat.zero_mul, Nat.xor_zero]; omega
          · simp only [Nat.one_mul]; exact xor_lt_two_pow (by omega) (by omega)
        have h2 : u ^^^ c0 * (Q2 - 1) < H := by
          rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl
          · simp only [Nat.zero_mul, Nat.xor_zero]; omega
          · simp only [Nat.one_mul]; exact xor_lt_two_pow (by omega) (by omega)
        exact (hFs _ _ h1 h2).2.2.1
    rw [hstep1]
    rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.xor_zero]; rw [(hFs u v (by omega) (by omega)).2.2.2.2]
    · simp only [Nat.one_mul]; rw [hQm1_act v u (by omega) (by omega), (hFs u v (by omega) (by omega)).2.2.2.2]
      rcases he4 with rfl | rfl
      · simp only [Int.one_mul]; rfl
      · rw [Int.neg_one_mul]; exact b_ring_neg_sq _
  -- Slice 0 and Slice 2 odd counts on `[0, 2^a)` via `sumInt_Gu_fold`!
  have hSl0_q : sumInt (2 ^ a) (fun x => bm_q x 0 * bm_q x 0) % 2 = 1 := by
    have hfold := sumInt_Gu_fold m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1
      (fun u => bm_fn k d u u * bm_fn k d u u)
      (fun u hu => by rw [hQ2_eq, (hpr.2.2.2 u u hu hu).2.2.2.1]; exact b_ring_neg_sq _)
      (fun u hu => by
        rw [hQ2_eq]
        have heq : u ^^^ (Q2 - 1) = (u ^^^ Q2) ^^^ (H - 1) := by
          rw [← hQ_xor_Qm1, Nat.xor_assoc u Q2 (Q2 ^^^ (Q2 - 1)), ← Nat.xor_assoc Q2 Q2 (Q2 - 1), Nat.xor_self, Nat.zero_xor]
        rw [heq, (hpr.2.2.2 (u ^^^ Q2) ((u ^^^ Q2) ^^^ (H - 1)) (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow (xor_lt_two_pow hu hQ2lt) hHm1_lt)).1,
            (hpr.2.2.2 (u ^^^ Q2) (u ^^^ Q2) (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow hu hQ2lt)).2.1,
            (hpr.2.2.2 u u hu hu).2.2.2.1]; exact b_ring_neg_sq _)
      (fun u hu => by rw [(hpr.2.2.2 u u hu hu).2.2.1])
    have heq : sumInt (2 ^ a) (fun x => bm_q x 0 * bm_q x 0) =
        sumInt (2 ^ a) (fun x => bm_fn k d (embU j0 j1 x) (embU j0 j1 x) * bm_fn k d (embU j0 j1 x) (embU j0 j1 x)) :=
      sumInt_congr (fun x _ => by dsimp only [bm_q]; rw [Nat.xor_zero])
    rw [heq]; have hodd := hsl.2.1; rw [hfold] at hodd
    have hdiv : (8 * sumInt (2 ^ a) (fun x => bm_fn k d (embU j0 j1 x) (embU j0 j1 x) * bm_fn k d (embU j0 j1 x) (embU j0 j1 x))) / 8 =
        sumInt (2 ^ a) (fun x => bm_fn k d (embU j0 j1 x) (embU j0 j1 x) * bm_fn k d (embU j0 j1 x) (embU j0 j1 x)) := by omega
    rw [hdiv] at hodd; exact hodd
  have hQm1_H : Q2 - 1 < H := Nat.lt_trans hQm1_lt hQ2lt
  have hSl2_q : sumInt (2 ^ a) (fun x => ap_q x (Q2 - 1) * ap_q x (Q2 - 1)) % 2 = 1 := by
    have hfold := sumInt_Gu_fold m d j0 j1 hm4 hd1 (by rw [hQ2_eq]; exact hd2) hj0 hj1 hbd0 hbd1
      (fun u => a_fn k d u (u ^^^ (Q2 - 1)) * a_fn k d u (u ^^^ (Q2 - 1)))
      (fun u hu => by
        rw [hQ2_eq]; have hcomm : (u ^^^ Q2) ^^^ (Q2 - 1) = (u ^^^ (Q2 - 1)) ^^^ Q2 := by rw [Nat.xor_assoc, Nat.xor_comm Q2 (Q2 - 1), ← Nat.xor_assoc]
        rw [hcomm, (hpr.2.1 u (u ^^^ (Q2 - 1)) hu (xor_lt_two_pow hu hQm1_H)).2.2.2.1])
      (fun u hu => by
        rw [hQ2_eq]
        have h1 : (u ^^^ (Q2 - 1)) ^^^ (Q2 - 1) = u := xor_cancel_right u (Q2 - 1)
        rw [h1, (hpr.2.1 (u ^^^ (Q2 - 1)) u (xor_lt_two_pow hu hQm1_H) hu).2.2.2.2])
      (fun u hu => by
        have hcomm : (u ^^^ d) ^^^ (Q2 - 1) = (u ^^^ (Q2 - 1)) ^^^ d := by rw [Nat.xor_assoc, Nat.xor_comm d (Q2 - 1), ← Nat.xor_assoc]
        rw [hcomm, (hpr.2.1 u (u ^^^ (Q2 - 1)) hu (xor_lt_two_pow hu hQm1_H)).2.2.1])
    have hodd := hsl.2.2.2.2.2.1; rw [hfold] at hodd
    have hdiv : (8 * sumInt (2 ^ a) (fun x => a_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ (Q2 - 1)) * a_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ (Q2 - 1)))) / 8 =
        sumInt (2 ^ a) (fun x => a_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ (Q2 - 1)) * a_fn k d (embU j0 j1 x) (embU j0 j1 x ^^^ (Q2 - 1))) := by omega
    rw [hdiv] at hodd; exact hodd
  have hd_sub : d ^^^ (Q2 - 1) = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt_Q2
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - 4)
  have hdist : d ≠ 0 ∧ Q2 - 1 ≠ 0 ∧ d ^^^ (Q2 - 1) ≠ 0 ∧ d ≠ Q2 - 1 ∧ d ≠ d ^^^ (Q2 - 1) ∧ Q2 - 1 ≠ d ^^^ (Q2 - 1) := by
    refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
    intro heq; have := congrArg (fun z => d ^^^ z) heq; rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; omega
  have hyQ : ∀ y, y < 2 ^ b → y < Q2 := fun y hy => by dsimp only [b] at hy; rwa [hQ2_eq] at hy
  have heH : ∀ x, x < 2 ^ a → embU j0 j1 x < 2 ^ (k - 3) := fun x hx => Nat.lt_trans (hp.1 x hx) hQ2lt
  have hevH : ∀ x y, x < 2 ^ a → y < 2 ^ b → embU j0 j1 x ^^^ y < 2 ^ (k - 3) := fun x y hx hy =>
    Nat.lt_trans (xor_lt_two_pow (hp.1 x hx) (hyQ y hy)) hQ2lt
  have h32 := lemma_tau_prod_lhs_mod16 a b (by omega) (by omega) (piU Q2 d j0 j1) d (Q2 - 1) (d ^^^ (Q2 - 1))
    (fun y _ => hp.2.2.2.2.2.1 y)
    (fun y1 y2 hy1 hy2 => (hp.2.2.2.2.2.2.2.1 y1 y2 (hyQ y1 hy1) (hyQ y2 hy2)).2)
    (by rw [hQ2_eq]; exact hd_lt_Q2) (by rw [hQ2_eq]; exact hQm1_lt) (by rw [hQ2_eq]; exact xor_lt_two_pow hd_lt_Q2 hQm1_lt)
    hdist
    (fun y hy => hp.2.2.2.2.2.2.2.2.1 y (hyQ y hy))
    (fun x hx => by rw [hQ2_eq]; exact hp.2.2.2.2.2.2.2.2.2 x hx)
    ap_q bp_q bm_q
    (fun x y hx hy => (hpr.1 _ _ (heH x hx) (hevH x y hx hy)).1)
    (fun x y hx hy => (hpr.1 _ _ (heH x hx) (hevH x y hx hy)).2.1)
    (fun x y hx hy => (hpr.1 _ _ (heH x hx) (hevH x y hx hy)).2.2.1)
    (fun x y hx hy => (hpr.1 _ _ (heH x hx) (hevH x y hx hy)).2.2.2.1)
    (fun x y hx hy => hτ_gen (a_fn k d) 1 (Or.inl rfl) (fun u v hu hv => by simpa using hpr.2.1 u v hu hv) x y hx (hyQ y hy))
    (fun x y hx hy => hτ_gen (bp_fn k d) 1 (Or.inl rfl) (fun u v hu hv => by simpa using hpr.2.2.1 u v hu hv) x y hx (hyQ y hy))
    (fun x y hx hy => hτ_gen (bm_fn k d) (-1) (Or.inr rfl) (fun u v hu hv => by
      have := hpr.2.2.2 u v hu hv; exact ⟨this.1, this.2.1, this.2.2.1, by rw [Int.neg_one_mul]; exact this.2.2.2.1, this.2.2.2.2⟩) x y hx (hyQ y hy))
    (fun x hx => by dsimp only [bp_q]; rw [Nat.xor_zero]; exact hsl.1 _ (heH x hx))
    hSl0_q
    (fun x hx => hsl.2.2.1 _ (heH x hx))
    (by rcases hsl.2.2.2.1 with hL | hR
        · exact Or.inl (fun x hx => hL _ (heH x hx))
        · exact Or.inr (fun x hx => hR _ (heH x hx)))
    (fun x hx => hsl.2.2.2.2.1 _ (heH x hx))
    hSl2_q
    (fun x hx => hsl.2.2.2.2.2.2 _ (heH x hx))
  refine ⟨A_bm, hG_bm.2.2, ?_⟩
  rcases h32 with ⟨q32, hq32⟩
  exact ⟨q32, b_int_partA_finish (u00_val k d) (u01_val k d) A_add A_sub A_bm q32 hval_sum hq32⟩

-- ============================================================================
-- SECTION 4 (PART 3): LEVEL-(k - 1) `Jhalf` REDUCTION, `G_8` TRANSVERSAL,
--                     AND `16 ∣ (A_bm(d') - A_bm(d))` (`bulk_partB_mod16`)
-- ============================================================================

/-- Normalized `{0, ±1}`-valued level-`(k - 1)` `J_{0,1}` slice governing `bm_fn k d`. -/
@[inline] def Jhalf (k d u0 v0 : Nat) : Int :=
  Jmode (k - 1) d d 0 (1 - d % 2) 0 1 u0 v0 / 2

private theorem b_div2_mul_sign (s x : Int) (hs : s = 1 ∨ s = -1) (hx : x = 0 ∨ x = 2 ∨ x = -2) :
    (s * x) / 2 = s * (x / 2) := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide

private theorem b_two_mul_div2 (x : Int) (hx : x = 0 ∨ x = 2 ∨ x = -2) : 2 * (x / 2) = x := by
  rcases hx with rfl | rfl | rfl <;> decide

private theorem b_div2_pm1 (x : Int) (hx : x = 0 ∨ x = 2 ∨ x = -2) :
    x / 2 = 0 ∨ x / 2 = 1 ∨ x / 2 = -1 := by
  rcases hx with rfl | rfl | rfl <;> decide

private theorem b_chi_one (r u : Nat) (hr : r ≥ 1) : chi r 1 u = signBit (u % 2) := by
  unfold chi
  have hzero : ∀ n y : Nat, dot2 n 0 y = 0 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ t ih => intro y; unfold dot2; simp [ih]
  have hr' : r = (r - 1) + 1 := by omega
  have hdot : dot2 r 1 u = u % 2 := by
    rw [hr']; unfold dot2; rw [show (1 : Nat) / 2 = 0 by decide, hzero]; omega
  rw [hdot]

private theorem b_uns2_bulk_finish (S1 S2 A1 A2 : Int)
    (h8_1 : (8 : Int) ∣ (S1 + 2)) (h8_2 : (8 : Int) ∣ (S2 + 2))
    (hA1 : (16 : Int) ∣ (S1 - 2 * A1 - 12)) (hA2 : (16 : Int) ∣ (S2 - 2 * A2 - 12))
    (hB : (16 : Int) ∣ (A2 - A1)) :
    ((S1 + 2) / 8) % 2 = ((S2 + 2) / 8) % 2 := by
  rcases h8_1 with ⟨r1, hr1⟩; rcases h8_2 with ⟨r2, hr2⟩
  rcases hA1 with ⟨q1, hq1⟩; rcases hA2 with ⟨q2, hq2⟩; rcases hB with ⟨qB, hqB⟩
  have h1 : (S1 + 2) / 8 = r1 := by rw [hr1]; exact Int.mul_ediv_cancel_left r1 (by decide)
  have h2 : (S2 + 2) / 8 = r2 := by rw [hr2]; exact Int.mul_ediv_cancel_left r2 (by decide)
  rw [h1, h2]; omega

private theorem b_ring_32_4096 (M A : Int) (qM : Int) (hM : M = 4 * qM) :
    32 * (4096 * (qM * A)) = 32768 * M * A := by grind

private theorem b_sumInt_mod2_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i % 2 = g i % 2) : sumInt n f % 2 = sumInt n g % 2 := by
  induction n with
  | zero => rfl
  | succ t ih =>
    unfold sumInt
    have ih' := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    omega

private theorem b_even_div4K_mod2 (K x : Int) (hK : 0 < K) (h8 : (8 * K) ∣ x) : (x / (4 * K)) % 2 = 0 := by
  rcases h8 with ⟨q, hq⟩
  have h : x = (4 * K) * (2 * q) := by grind
  rw [h, Int.mul_ediv_cancel_left (2 * q) (by omega)]; omega

/-- **LEVEL-`(k - 1)` TOP-BIT REDUCTION OF `bm_fn k d`**:
    For ALL `k ≥ 7` and `1 ≤ d ≤ Q2 - 2`,
    `sum_{bu, bv < H} wht2D m (bm_fn k d) bu bv ^ 4 = 32 * sum_{bu0, bv0 < Q2} wht2D (m - 1) (Jhalf k d) bu0 bv0 ^ 4`. -/
theorem bm_W4_eq_Jhalf_W4 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 4) - 2) :
    let m := k - 3; let r := k - 4; let H := 2 ^ m; let Q2 := 2 ^ r
    sumInt H (fun bu => sumInt H (fun bv => wht2D m (bm_fn k d) bu bv ^ 4)) =
    32 * sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => wht2D r (Jhalf k d) bu0 bv0 ^ 4)) := by
  dsimp only
  let m := k - 3; let r := k - 4; let H := 2 ^ m; let Q2 := 2 ^ r
  have hm_eq : m = r + 1 := by omega
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos r
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ m = 2 * 2 ^ r; rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
  have hQ2lt : Q2 < H := by omega
  have hd_lt : d < Q2 := by dsimp only [Q2, r]; omega
  have hpr := a_bp_bm_props k d hk hd_lt; dsimp only at hpr
  -- `2 * bm_fn k d u v = b_fn k d u v - b_fn k d (u ^^^ Q2) (v ^^^ Q2)`!
  have h2bm : ∀ u v, u < H → v < H → 2 * bm_fn k d u v = b_fn k d u v - b_fn k d (u ^^^ Q2) (v ^^^ Q2) := by
    intro u v hu hv
    have h1 := (hpr.1 u v hu hv).2.2.2.2
    have h2 := (hpr.1 (u ^^^ Q2) (v ^^^ Q2) (xor_lt_two_pow hu hQ2lt) (xor_lt_two_pow hv hQ2lt)).2.2.2.2
    rw [(hpr.2.2.1 u v hu hv).2.2.2.1, (hpr.2.2.2 u v hu hv).2.2.2.1] at h2
    omega
  have hadd_xor : ∀ x, x < Q2 → x + Q2 = x ^^^ Q2 := fun x hx => by
    have h := xor_add_mul_pow (r := r) (a1 := x) (b1 := 0) (a2 := 0) (b2 := 1) hx hQ2pos
    simpa [Q2] using h.symm
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (r - 1) := by
      show 2 ^ r = 2 * 2 ^ (r - 1); have hr : r = (r - 1) + 1 := by omega
      conv => lhs; rw [hr, Nat.pow_succ, Nat.mul_comm]
    omega
  have hJvals : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
      Jmode (k - 1) d d 0 (1 - d % 2) 0 1 u0 v0 = 0 ∨
      Jmode (k - 1) d d 0 (1 - d % 2) 0 1 u0 v0 = 2 ∨
      Jmode (k - 1) d d 0 (1 - d % 2) 0 1 u0 v0 = -2 := by
    intro u0 v0 hu0 hv0
    have h := (family3_Jdom_props (k - 1) d d (by omega)
      (by show d < 2 ^ (k - 1 - 3); rw [show k - 1 - 3 = r by omega]; exact hd_lt)
      (by show d < 2 ^ (k - 1 - 3); rw [show k - 1 - 3 = r by omega]; exact hd_lt) rfl).2 0 0 1
      (by decide) (by decide) (by decide) u0 v0
      (by rw [show k - 1 - 3 = r by omega]; exact hu0) (by rw [show k - 1 - 3 = r by omega]; exact hv0)
    simpa only [↓reduceIte] using h
  -- Split `sumInt H (sumInt H W^4)` into the 4 top-bit quadrants `(ax, ay) ∈ {0, 1}^2`!
  have hsplit : sumInt H (fun bu => sumInt H (fun bv => wht2D m (bm_fn k d) bu bv ^ 4)) =
      sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 =>
        wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 0) ^ 4 +
        wht2D m (bm_fn k d) (bu0 + Q2 * 1) (bv0 + Q2 * 0) ^ 4 +
        wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 1) ^ 4 +
        wht2D m (bm_fn k d) (bu0 + Q2 * 1) (bv0 + Q2 * 1) ^ 4)) := by
    rw [hH2Q, sumInt_double]
    have hinner : ∀ bu, sumInt (2 * Q2) (fun bv => wht2D m (bm_fn k d) bu bv ^ 4) =
        sumInt Q2 (fun bv0 => wht2D m (bm_fn k d) bu (bv0 + Q2 * 0) ^ 4 + wht2D m (bm_fn k d) bu (bv0 + Q2 * 1) ^ 4) := by
      intro bu; rw [sumInt_double]; apply sumInt_congr; intro bv0 _
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_comm bv0 Q2]
    apply sumInt_congr; intro bu0 _
    rw [hinner bu0, hinner (Q2 + bu0), ← sumInt_add]
    apply sumInt_congr; intro bv0 _
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_comm bu0 Q2]; omega
  -- Evaluate each quadrant `(ax, ay)` via `wht2D_topbit_split r`:
  have hQ00 : ∀ bu0 bv0, bu0 < Q2 → bv0 < Q2 → wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 0) = 0 := by
    intro bu0 bv0 hbu0 hbv0; rw [hm_eq, wht2D_topbit_split r (bm_fn k d) bu0 bv0 0 0 hbu0 hbv0]
    have h0 : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
        bm_fn k d u0 v0 + signBit 0 * bm_fn k d (u0 + Q2) v0 +
        signBit 0 * bm_fn k d u0 (v0 + Q2) + signBit (0 + 0) * bm_fn k d (u0 + Q2) (v0 + Q2) = 0 := by
      intro u0 v0 hu0 hv0
      rw [hadd_xor u0 hu0, hadd_xor v0 hv0]
      have huH : u0 < H := Nat.lt_trans hu0 hQ2lt; have hvH : v0 < H := Nat.lt_trans hv0 hQ2lt
      have h1 := (hpr.2.2.2 u0 v0 huH hvH).2.2.2.1
      have h2 := (hpr.2.2.2 (u0 ^^^ Q2) v0 (xor_lt_two_pow huH hQ2lt) hvH).2.2.2.1
      rw [xor_cancel_right] at h2
      simp only [signBit, Nat.add_zero, Nat.zero_mod, ↓reduceIte, Int.one_mul]; rw [h1, h2]; omega
    rw [wht2D_congr h0]; unfold wht2D
    simp only [Int.zero_mul]; rw [sumInt_congr (fun _ _ => sumInt_const Q2 0), sumInt_const]; rfl
  have hQ11 : ∀ bu0 bv0, bu0 < Q2 → bv0 < Q2 → wht2D m (bm_fn k d) (bu0 + Q2 * 1) (bv0 + Q2 * 1) = 0 := by
    intro bu0 bv0 hbu0 hbv0; rw [hm_eq, wht2D_topbit_split r (bm_fn k d) bu0 bv0 1 1 hbu0 hbv0]
    have h0 : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
        bm_fn k d u0 v0 + signBit 1 * bm_fn k d (u0 + Q2) v0 +
        signBit 1 * bm_fn k d u0 (v0 + Q2) + signBit (1 + 1) * bm_fn k d (u0 + Q2) (v0 + Q2) = 0 := by
      intro u0 v0 hu0 hv0
      rw [hadd_xor u0 hu0, hadd_xor v0 hv0]
      have huH : u0 < H := Nat.lt_trans hu0 hQ2lt; have hvH : v0 < H := Nat.lt_trans hv0 hQ2lt
      have h1 := (hpr.2.2.2 u0 v0 huH hvH).2.2.2.1
      have h2 := (hpr.2.2.2 (u0 ^^^ Q2) v0 (xor_lt_two_pow huH hQ2lt) hvH).2.2.2.1
      rw [xor_cancel_right] at h2
      simp only [signBit, show (1 : Nat) % 2 = 1 by decide, show (1 + 1) % 2 = 0 by decide,
                 show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.one_mul, Int.neg_one_mul]
      rw [h1, h2]; omega
    rw [wht2D_congr h0]; unfold wht2D
    simp only [Int.zero_mul]; rw [sumInt_congr (fun _ _ => sumInt_const Q2 0), sumInt_const]; rfl
  have hQ_sym : ∀ bu bv, bu < H → bv < H → wht2D m (bm_fn k d) bu bv = wht2D m (bm_fn k d) bv bu := by
    intro bu bv _ _; unfold wht2D; rw [sumInt_swap]
    apply sumInt_congr; intro v hv; apply sumInt_congr; intro u hu
    rw [(hpr.2.2.2 u v hu hv).2.2.2.2]; exact Int.mul_right_comm _ _ _
  have hQ01 : ∀ bu0 bv0, bu0 < Q2 → bv0 < Q2 →
      wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 1) =
      2 * wht2D r (Jhalf k d) (bu0 ^^^ 1) (bv0 ^^^ 1) := by
    intro bu0 bv0 hbu0 hbv0; rw [hm_eq, wht2D_topbit_split r (bm_fn k d) bu0 bv0 0 1 hbu0 hbv0]
    have hpt : ∀ u0 v0, u0 < Q2 → v0 < Q2 →
        bm_fn k d u0 v0 + signBit 0 * bm_fn k d (u0 + Q2) v0 +
        signBit 1 * bm_fn k d u0 (v0 + Q2) + signBit (0 + 1) * bm_fn k d (u0 + Q2) (v0 + Q2) =
        2 * (chi r 1 u0 * chi r 1 v0 * Jhalf k d u0 v0) := by
      intro u0 v0 hu0 hv0
      rw [hadd_xor u0 hu0, hadd_xor v0 hv0]
      have huH : u0 < H := Nat.lt_trans hu0 hQ2lt; have hvH : v0 < H := Nat.lt_trans hv0 hQ2lt
      have h1 := (hpr.2.2.2 u0 v0 huH hvH).2.2.2.1
      have h2 := (hpr.2.2.2 (u0 ^^^ Q2) v0 (xor_lt_two_pow huH hQ2lt) hvH).2.2.2.1
      rw [xor_cancel_right] at h2
      have hfold : bm_fn k d u0 v0 + signBit 0 * bm_fn k d (u0 ^^^ Q2) v0 +
          signBit 1 * bm_fn k d u0 (v0 ^^^ Q2) + signBit (0 + 1) * bm_fn k d (u0 ^^^ Q2) (v0 ^^^ Q2) =
          2 * bm_fn k d u0 v0 + 2 * bm_fn k d (u0 ^^^ Q2) v0 := by
        simp only [signBit, Nat.zero_add, Nat.zero_mod, show (1 : Nat) % 2 = 1 by decide,
                   show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.one_mul, Int.neg_one_mul]
        rw [h1, h2]; omega
      rw [hfold, h2bm u0 v0 huH hvH, h2bm (u0 ^^^ Q2) v0 (xor_lt_two_pow huH hQ2lt) hvH,
          xor_cancel_right]
      have hmod_q : ∀ x, (x ^^^ Q2) % 2 = x % 2 := fun x => by rw [xor_mod2_b, hQ2_ev]; omega
      have hb_exp : b_fn k d u0 v0 - b_fn k d (u0 ^^^ Q2) (v0 ^^^ Q2) +
          (b_fn k d (u0 ^^^ Q2) v0 - b_fn k d u0 (v0 ^^^ Q2)) =
          signBit (u0 % 2 + v0 % 2) * Jmode (k - 1) d d 0 (1 - d % 2) 0 1 u0 v0 := by
        unfold b_fn Jmode; dsimp only
        have hpow : 2 ^ (k - 1 - 3) = Q2 := rfl
        rw [hpow, hadd_xor u0 hu0, hadd_xor v0 hv0, hmod_q u0, hmod_q v0]
        simp only [signBit_eq_pm1, pm1, Nat.zero_add, Nat.zero_mod, show (1 : Nat) % 2 = 1 by decide,
                   show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.one_mul, Int.neg_one_mul]
        split <;> omega
      rw [hb_exp, b_chi_one r u0 (by omega), b_chi_one r v0 (by omega), ← signBit_add (u0 % 2) (v0 % 2)]
      unfold Jhalf
      have h2J := b_two_mul_div2 _ (hJvals u0 v0 hu0 hv0)
      rw [Int.mul_left_comm 2 (signBit (u0 % 2 + v0 % 2)), h2J]
    rw [wht2D_congr hpt]; unfold wht2D
    rw [← sumInt_mul_left]; apply sumInt_congr; intro u0 hu0
    rw [← sumInt_mul_left]; apply sumInt_congr; intro v0 hv0
    rw [chi_xor_left r bu0 1 u0, chi_xor_left r bv0 1 v0]
    exact by grind
  rw [hsplit]
  have h1lt : 1 < Q2 := by omega
  have hsum_01 : sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 =>
      wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 0) ^ 4 +
      wht2D m (bm_fn k d) (bu0 + Q2 * 1) (bv0 + Q2 * 0) ^ 4 +
      wht2D m (bm_fn k d) (bu0 + Q2 * 0) (bv0 + Q2 * 1) ^ 4 +
      wht2D m (bm_fn k d) (bu0 + Q2 * 1) (bv0 + Q2 * 1) ^ 4)) =
      sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => 16 * wht2D r (Jhalf k d) (bu0 ^^^ 1) (bv0 ^^^ 1) ^ 4)) +
      sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => 16 * wht2D r (Jhalf k d) (bv0 ^^^ 1) (bu0 ^^^ 1) ^ 4)) := by
    rw [← sumInt_add]; apply sumInt_congr; intro bu0 hbu0
    rw [← sumInt_add]; apply sumInt_congr; intro bv0 hbv0
    rw [hQ00 bu0 bv0 hbu0 hbv0, hQ11 bu0 bv0 hbu0 hbv0,
        hQ_sym (bu0 + Q2 * 1) (bv0 + Q2 * 0) (by omega) (by omega),
        hQ01 bu0 bv0 hbu0 hbv0, hQ01 bv0 bu0 hbv0 hbu0,
        b_ring_pow4_2, b_ring_pow4_2]
    simp only [show (0 : Int) ^ 4 = 0 by decide, Int.zero_add, Int.add_zero]
    exact Int.add_comm _ _
  rw [hsum_01]
  have hre1 : sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => 16 * wht2D r (Jhalf k d) (bu0 ^^^ 1) (bv0 ^^^ 1) ^ 4)) =
      16 * sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => wht2D r (Jhalf k d) bu0 bv0 ^ 4)) := by
    rw [sumInt_xor_reindex r 1 h1lt (fun bu0 => sumInt Q2 (fun bv0 => 16 * wht2D r (Jhalf k d) bu0 (bv0 ^^^ 1) ^ 4))]
    rw [sumInt_congr (fun bu0 _ => by
          rw [sumInt_xor_reindex r 1 h1lt (fun bv0 => 16 * wht2D r (Jhalf k d) bu0 bv0 ^ 4), sumInt_mul_left]),
        sumInt_mul_left]
  have hre2 : sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => 16 * wht2D r (Jhalf k d) (bv0 ^^^ 1) (bu0 ^^^ 1) ^ 4)) =
      16 * sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => wht2D r (Jhalf k d) bu0 bv0 ^ 4)) := by
    rw [sumInt_swap]; exact hre1
  rw [hre1, hre2]; dsimp only [Q2, r]; omega

/-- **SECTION 4 PART (B) (`bulk_partB_mod16`)**:
    For ALL `k ≥ 7` and `1 ≤ d ≤ Q2 - 2`, letting `d' = d ^^^ (Q2 - 1)`,
    the `bm_fn` quartic invariants `A_bm(d)` and `A_bm(d')` satisfy **`16 ∣ (A_bm(d') - A_bm(d))`**! -/
theorem bulk_partB_mod16 (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 4) - 2)
    (A1 A2 : Int)
    (hA1 : sumInt (2 ^ (k - 3)) (fun bu => sumInt (2 ^ (k - 3)) (fun bv => wht2D (k - 3) (bm_fn k d) bu bv ^ 4)) =
           32768 * (2 : Int) ^ (2 * k - 9) * A1)
    (hA2 : sumInt (2 ^ (k - 3)) (fun bu => sumInt (2 ^ (k - 3)) (fun bv => wht2D (k - 3) (bm_fn k (d ^^^ (2 ^ (k - 4) - 1))) bu bv ^ 4)) =
           32768 * (2 : Int) ^ (2 * k - 9) * A2) :
    (16 : Int) ∣ (A2 - A1) := by
  let m := k - 3; let r := k - 4; let Q2 := 2 ^ r; let d' := d ^^^ (Q2 - 1)
  let M : Int := (2 : Int) ^ (2 * k - 9)
  have hr3 : r ≥ 3 := by omega
  have hQ2pos : 0 < Q2 := Nat.two_pow_pos r
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hr3
  have hd_lt : d < Q2 := by dsimp only [Q2, r]; omega
  have hQm1_lt : Q2 - 1 < Q2 := by dsimp only [Q2, r]; omega
  have hd'_sub : d' = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt
  have hd'1 : 1 ≤ d' := by dsimp only [Q2, r] at hd'_sub ⊢; omega
  have hd'2 : d' ≤ Q2 - 2 := by dsimp only [Q2, r] at hd'_sub ⊢; omega
  have hd'_lt : d' < Q2 := by omega
  have hK2r : 2 ^ (2 * r) = Q2 * Q2 := by dsimp only [Q2]; rw [Nat.two_mul, Nat.pow_add]
  have hpack_lt : ∀ w, w < 2 ^ (2 * r) → w % Q2 < Q2 ∧ w / Q2 < Q2 := fun w hw => by
    refine ⟨Nat.mod_lt _ hQ2pos, ?_⟩; rw [hK2r] at hw; exact Nat.div_lt_of_lt_mul hw
  have hpack_xor : ∀ u1 v1 u2 v2, u1 < Q2 → u2 < Q2 →
      (u1 + Q2 * v1) ^^^ (u2 + Q2 * v2) = (u1 ^^^ u2) + Q2 * (v1 ^^^ v2) := fun u1 v1 u2 v2 hu1 hu2 =>
    xor_add_mul_pow (r := r) hu1 hu2
  -- Shared `G_8 = <s1', s2', s3'>` subgroup on `[0, 2^(2*r))` via `G8_shifts_props r d`:
  let s1' := Q2 - 1; let s2' := Q2 * (Q2 - 1); let s3' := d + Q2 * d
  have hG8 := G8_shifts_props r d hr3 hd1 hd2; dsimp only at hG8
  rcases wht_three_symm_transversal (2 * r) s1' s2' s3' (by omega) hG8.1 hG8.2.1 hG8.2.2.1
      hG8.2.2.2.1 hG8.2.2.2.2.1 hG8.2.2.2.2.2 with ⟨emb', hemb'_lt, hemb'_red⟩
  -- Helper: `{0, ±2}` values and `G_8` symmetries of `Jhalf k x` for any `1 ≤ x ≤ Q2 - 2`:
  have hJvals : ∀ x u0 v0, x < Q2 → u0 < Q2 → v0 < Q2 →
      Jmode (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0 = 0 ∨
      Jmode (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0 = 2 ∨
      Jmode (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0 = -2 := by
    intro x u0 v0 hx hu0 hv0
    have h := (family3_Jdom_props (k - 1) x x (by omega)
      (by show x < 2 ^ (k - 1 - 3); rw [show k - 1 - 3 = r by omega]; exact hx)
      (by show x < 2 ^ (k - 1 - 3); rw [show k - 1 - 3 = r by omega]; exact hx) rfl).2 0 0 1
      (by decide) (by decide) (by decide) u0 v0
      (by rw [show k - 1 - 3 = r by omega]; exact hu0) (by rw [show k - 1 - 3 = r by omega]; exact hv0)
    simpa only [↓reduceIte] using h
  have hJsym_u : ∀ x u0 v0, x < Q2 → u0 < Q2 → v0 < Q2 →
      Jhalf k x (u0 ^^^ (Q2 - 1)) v0 = (-1) * Jhalf k x u0 v0 := by
    intro x u0 v0 hx hu0 hv0; unfold Jhalf
    have hu := Jmode_symm_ubar (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0 (by omega)
      (by rw [show k - 1 - 3 = r by omega]; exact hx) (by rw [show k - 1 - 3 = r by omega]; exact hu0) (by omega)
    dsimp only at hu; rw [show k - 1 - 3 = r by omega] at hu
    have hs : signBit (1 - x % 2 + x % 2 + 0) = -1 := by unfold signBit; split <;> omega
    rw [hu, hs]; exact b_div2_mul_sign (-1) _ (Or.inr rfl) (hJvals x u0 v0 hx hu0 hv0)
  have hJsym_v : ∀ x u0 v0, x < Q2 → u0 < Q2 → v0 < Q2 →
      Jhalf k x u0 (v0 ^^^ (Q2 - 1)) = 1 * Jhalf k x u0 v0 := by
    intro x u0 v0 hx hu0 hv0; unfold Jhalf
    have hv := Jmode_symm_vbar (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0 (by omega)
      (by rw [show k - 1 - 3 = r by omega]; exact hx) (by rw [show k - 1 - 3 = r by omega]; exact hv0) (by omega)
    dsimp only at hv; rw [show k - 1 - 3 = r by omega] at hv
    have hs : signBit (1 - x % 2 + x % 2 + 1) = 1 := by unfold signBit; split <;> omega
    rw [hv, hs, Int.one_mul, Int.one_mul]
  have hJsym_x : ∀ x u0 v0, x < Q2 → u0 < Q2 → v0 < Q2 →
      Jhalf k x (u0 ^^^ x) (v0 ^^^ x) = 1 * Jhalf k x u0 v0 := by
    intro x u0 v0 hx hu0 hv0; unfold Jhalf
    have hsh := Jmode_symm_shift (k - 1) x x 0 (1 - x % 2) 0 1 u0 v0
      (by rw [show k - 1 - 3 = r by omega]; exact hx) (by rw [show k - 1 - 3 = r by omega]; exact hx)
      (by rw [show k - 1 - 3 = r by omega]; exact hu0) (by rw [show k - 1 - 3 = r by omega]; exact hv0) (by omega)
    rw [hsh, Nat.zero_mul]; simp only [signBit, Nat.zero_mod, ↓reduceIte, Int.one_mul]
  -- Check `pack2D r (Jhalf k d)` has `G_8` signs `(-1, +1, +1)` and `pack2D r (Jhalf k d')` has `(-1, +1, -1)`!
  have hpack_s1 : ∀ x w, x < Q2 → w < 2 ^ (2 * r) →
      pack2D r (Jhalf k x) (w ^^^ s1') = (-1) * pack2D r (Jhalf k x) w := by
    intro x w hx hw; have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
    have hw_eq : w = w % Q2 + Q2 * (w / Q2) := by have := Nat.div_add_mod w Q2; omega
    have hx' : w ^^^ s1' = (w % Q2 ^^^ (Q2 - 1)) + Q2 * (w / Q2) := by
      (conv => lhs; rw [hw_eq]); have := hpack_xor (w % Q2) (w / Q2) (Q2 - 1) 0 hu hQm1_lt; simpa [s1'] using this
    rw [hx', show 2 ^ r = Q2 from rfl, add_mul_pow_mod (xor_lt_two_pow hu hQm1_lt),
        add_mul_pow_div (xor_lt_two_pow hu hQm1_lt)]; exact hJsym_u x _ _ hx hu hv
  have hpack_s2 : ∀ x w, x < Q2 → w < 2 ^ (2 * r) →
      pack2D r (Jhalf k x) (w ^^^ s2') = 1 * pack2D r (Jhalf k x) w := by
    intro x w hx hw; have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
    have hw_eq : w = w % Q2 + Q2 * (w / Q2) := by have := Nat.div_add_mod w Q2; omega
    have hx' : w ^^^ s2' = w % Q2 + Q2 * (w / Q2 ^^^ (Q2 - 1)) := by
      (conv => lhs; rw [hw_eq]); have := hpack_xor (w % Q2) (w / Q2) 0 (Q2 - 1) hu hQ2pos; simpa [s2'] using this
    rw [hx', show 2 ^ r = Q2 from rfl, add_mul_pow_mod hu, add_mul_pow_div hu]; exact hJsym_v x _ _ hx hu hv
  have hpack_s3_d : ∀ w, w < 2 ^ (2 * r) →
      pack2D r (Jhalf k d) (w ^^^ s3') = 1 * pack2D r (Jhalf k d) w := by
    intro w hw; have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
    have hw_eq : w = w % Q2 + Q2 * (w / Q2) := by have := Nat.div_add_mod w Q2; omega
    have hx' : w ^^^ s3' = (w % Q2 ^^^ d) + Q2 * (w / Q2 ^^^ d) := by
      (conv => lhs; rw [hw_eq]); have := hpack_xor (w % Q2) (w / Q2) d d hu hd_lt; simpa [s3'] using this
    rw [hx', show 2 ^ r = Q2 from rfl, add_mul_pow_mod (xor_lt_two_pow hu hd_lt),
        add_mul_pow_div (xor_lt_two_pow hu hd_lt)]; exact hJsym_x d _ _ hd_lt hu hv
  have hpack_s3_d' : ∀ w, w < 2 ^ (2 * r) →
      pack2D r (Jhalf k d') (w ^^^ s3') = (-1) * pack2D r (Jhalf k d') w := by
    intro w hw; have ⟨hu, hv⟩ := hpack_lt w hw; unfold pack2D
    have hw_eq : w = w % Q2 + Q2 * (w / Q2) := by have := Nat.div_add_mod w Q2; omega
    have hx' : w ^^^ s3' = (w % Q2 ^^^ d) + Q2 * (w / Q2 ^^^ d) := by
      (conv => lhs; rw [hw_eq]); have := hpack_xor (w % Q2) (w / Q2) d d hu hd_lt; simpa [s3'] using this
    rw [hx', show 2 ^ r = Q2 from rfl, add_mul_pow_mod (xor_lt_two_pow hu hd_lt),
        add_mul_pow_div (xor_lt_two_pow hu hd_lt)]
    have hcomp : ∀ z, z ^^^ d = (z ^^^ d') ^^^ (Q2 - 1) := fun z => by
      dsimp only [d']; rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hcomp (w % Q2), hcomp (w / Q2),
        hJsym_u d' (w % Q2 ^^^ d') (w / Q2 ^^^ d' ^^^ (Q2 - 1)) hd'_lt (xor_lt_two_pow hu hd'_lt)
          (xor_lt_two_pow (xor_lt_two_pow hv hd'_lt) hQm1_lt),
        hJsym_v d' (w % Q2 ^^^ d') (w / Q2 ^^^ d') hd'_lt (xor_lt_two_pow hu hd'_lt) (xor_lt_two_pow hv hd'_lt),
        hJsym_x d' (w % Q2) (w / Q2) hd'_lt hu hv]
    simp only [Int.one_mul]
  -- Reduce BOTH `Jhalf k d` and `Jhalf k d'` via the SAME `emb'`!
  let fq1 : Nat → Int := fun y => pack2D r (Jhalf k d) (emb' y)
  let fq2 : Nat → Int := fun y => pack2D r (Jhalf k d') (emb' y)
  have hM4 : M = 4 * ((2 ^ (2 * r - 3) : Nat) : Int) := by
    dsimp only [M]
    have hN : 2 ^ (2 * k - 9) = 4 * 2 ^ (2 * r - 3) := by
      have h : 2 * k - 9 = 2 + (2 * r - 3) := by omega
      conv => lhs; rw [h, Nat.pow_add]
    have hZ : ((2 ^ (2 * k - 9) : Nat) : Int) = ((4 * 2 ^ (2 * r - 3) : Nat) : Int) := congrArg Nat.cast hN
    simpa [Int.natCast_mul, Int.natCast_pow] using hZ
  have hMpos : 0 < M := by dsimp only [M]; have := Nat.two_pow_pos (2 * k - 9); exact_mod_cast this
  have hred_eq : ∀ (x : Nat) (e3 : Int), x < Q2 → (e3 = 1 ∨ e3 = -1) →
      (∀ w, w < 2 ^ (2 * r) → pack2D r (Jhalf k x) (w ^^^ s3') = e3 * pack2D r (Jhalf k x) w) →
      32 * sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => wht2D r (Jhalf k x) bu0 bv0 ^ 4)) =
      32768 * M * A4 (2 * r - 3) (fun y => pack2D r (Jhalf k x) (emb' y)) := by
    intro x e3 hx he3 hs3x
    have hred := (hemb'_red (-1) 1 e3 (Or.inr rfl) (Or.inl rfl) he3 (pack2D r (Jhalf k x))
      (hpack_s1 x · hx) (hpack_s2 x · hx) hs3x).2.1 (fun z => z ^ 4) (by decide)
    have h2D : sumInt Q2 (fun bu0 => sumInt Q2 (fun bv0 => wht2D r (Jhalf k x) bu0 bv0 ^ 4)) =
        sumInt (2 ^ (2 * r)) (fun w => wht (2 * r) (pack2D r (Jhalf k x)) w ^ 4) := by
      conv => rhs; rw [hK2r, sumInt_mul_split Q2 Q2, sumInt_swap]
      apply sumInt_congr; intro bu0 hbu0; apply sumInt_congr; intro bv0 _
      rw [wht2D_eq_wht r (Jhalf k x) bu0 bv0 hbu0]
    rw [h2D, hred]
    have h4096 : sumInt (2 ^ (2 * r - 3)) (fun b' => (8 * wht (2 * r - 3) (fun y => pack2D r (Jhalf k x) (emb' y)) b') ^ 4) =
        4096 * sumInt (2 ^ (2 * r - 3)) (fun b' => wht (2 * r - 3) (fun y => pack2D r (Jhalf k x) (emb' y)) b' ^ 4) := by
      rw [sumInt_congr (fun b' _ => b_ring_pow4_8 _), sumInt_mul_left]
    rw [h4096, sum_wht_fourth_eq_auto_sq]
    exact b_ring_32_4096 M (A4 (2 * r - 3) (fun y => pack2D r (Jhalf k x) (emb' y))) ((2 ^ (2 * r - 3) : Nat) : Int) hM4
  have hA1_eq : A1 = A4 (2 * r - 3) fq1 := by
    have h1 := bm_W4_eq_Jhalf_W4 k d hk hd1 hd2; dsimp only at h1
    rw [hA1] at h1
    have h2 := hred_eq d 1 hd_lt (Or.inl rfl) hpack_s3_d
    rw [h2] at h1
    exact Int.eq_of_mul_eq_mul_left (by omega : 32768 * M ≠ 0) h1
  have hA2_eq : A2 = A4 (2 * r - 3) fq2 := by
    have h1 := bm_W4_eq_Jhalf_W4 k d' hk hd'1 hd'2; dsimp only at h1
    rw [hA2] at h1
    have h2 := hred_eq d' (-1) hd'_lt (Or.inr rfl) hpack_s3_d'
    rw [h2] at h1
    exact Int.eq_of_mul_eq_mul_left (by omega : 32768 * M ≠ 0) h1
  -- Pointwise `fq2 y = P01_fn (k - 1) (emb' y % Q2) (emb' y / Q2) * fq1 y` via `Jmode_comp_P_ratio (k - 1)`!
  let sP : Nat → Int := fun y => P01_fn (k - 1) (emb' y % Q2) (emb' y / Q2)
  have hfq2_eq : ∀ y, y < 2 ^ (2 * r - 3) → fq2 y = sP y * fq1 y := by
    intro y hy
    have ⟨hu0, hv0⟩ := hpack_lt (emb' y) (hemb'_lt y hy)
    dsimp only [fq1, fq2, sP]; unfold pack2D Jhalf
    have hpar_d' : 1 - d' % 2 = d % 2 := by
      have hQm1_odd : (Q2 - 1) % 2 = 1 := by
        have : Q2 = 2 * 2 ^ (r - 1) := by
          show 2 ^ r = 2 * 2 ^ (r - 1); have : r = (r - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        omega
      dsimp only [d']; rw [xor_mod2_b, hQm1_odd]; omega
    rw [show 2 ^ r = Q2 from rfl, hpar_d']
    have hrat := (Jmode_comp_P_ratio (k - 1) d (emb' y % Q2) (emb' y / Q2) (by omega)
      (by rw [show k - 1 - 3 = r by omega]; exact hd_lt)
      (by rw [show k - 1 - 3 = r by omega]; exact hu0)
      (by rw [show k - 1 - 3 = r by omega]; exact hv0)).2.2.1
    rw [show k - 1 - 3 = r by omega] at hrat
    rw [hrat]
    have hs_pm : P01_fn (k - 1) (emb' y % Q2) (emb' y / Q2) = 1 ∨ P01_fn (k - 1) (emb' y % Q2) (emb' y / Q2) = -1 := by
      unfold P01_fn; exact signBit_cases _
    exact b_div2_mul_sign _ _ hs_pm (hJvals d (emb' y % Q2) (emb' y / Q2) hd_lt hu0 hv0)
  have hA2_congr : A4 (2 * r - 3) fq2 = A4 (2 * r - 3) (fun y => sP y * fq1 y) := by
    unfold A4; apply sumInt_congr; intro c hc; congr 1
    unfold auto1D; apply sumInt_congr; intro y hy
    rw [hfq2_eq y hy, hfq2_eq (y ^^^ c) (xor_lt_two_pow hy hc)]
  rw [hA1_eq, hA2_eq, hA2_congr]
  exact lemma_single_sign_cancel_mod16 (2 * r - 3) fq1 sP
    (fun y hy => by
      have ⟨hu0, hv0⟩ := hpack_lt (emb' y) (hemb'_lt y hy)
      dsimp only [fq1]; unfold pack2D Jhalf; rw [show 2 ^ r = Q2 from rfl]
      exact b_div2_pm1 _ (hJvals d (emb' y % Q2) (emb' y / Q2) hd_lt hu0 hv0))
    (fun y _ => by dsimp only [sP]; unfold P01_fn; exact signBit_cases _)

/-- **SECTION 4 MASTER THEOREM (`uns2_bulk_symm`, ALL `k ≥ 7`, `1 ≤ d ≤ Q2 - 2`)**:
    For every bulk shift `1 ≤ d ≤ Q2 - 2` and its complement `d' = d ^^^ (Q2 - 1)`,
    `((u00_val k d + u01_val k d + 2) / 8) % 2 = ((u00_val k d' + u01_val k d' + 2) / 8) % 2`! -/
theorem uns2_bulk_symm (k d : Nat) (hk : k ≥ 7) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ (k - 4) - 2) :
    let Q2 := 2 ^ (k - 4); let d' := d ^^^ (Q2 - 1)
    ((u00_val k d + u01_val k d + 2) / 8) % 2 =
    ((u00_val k d' + u01_val k d' + 2) / 8) % 2 := by
  dsimp only
  let Q2 := 2 ^ (k - 4); let H := 2 ^ (k - 3); let d' := d ^^^ (Q2 - 1)
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - 4)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hd_lt : d < Q2 := by omega
  have hd'_sub : d' = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd_lt
  have hd'1 : 1 ≤ d' := by omega
  have hd'2 : d' ≤ Q2 - 2 := by omega
  have hp1 := (pair_sq4_eq_uns2 k d hk hd1 (by show d ≤ H - 2; omega)).2.2.1
  have hp2 := (pair_sq4_eq_uns2 k d' hk hd'1 (by show d' ≤ H - 2; omega)).2.2.1
  rcases bulk_partA_mod16 k d hk hd1 hd2 with ⟨A1, hA1_eq, hA1_16⟩
  rcases bulk_partA_mod16 k d' hk hd'1 hd'2 with ⟨A2, hA2_eq, hA2_16⟩
  have hB16 := bulk_partB_mod16 k d hk hd1 hd2 A1 A2 hA1_eq hA2_eq
  exact b_uns2_bulk_finish (u00_val k d + u01_val k d) (u00_val k d' + u01_val k d') A1 A2 hp1 hp2 hA1_16 hA2_16 hB16

-- ============================================================================
-- SECTION 5: MASTER THEOREM G (`sum_diag_sq4_mod2`, ALL `k ≥ 7`)
-- ============================================================================

/-- **MASTER THEOREM G (`sum_diag_sq4_mod2`, ALL `k ≥ 7`)**:
    The diagonal fourth-moment odd-parity sum vanishes mod 2 for EVERY `k ≥ 7`:
    `∑_{d < 2^(k-3)} (odd_sqdiff_sub k d d / (4 * 2^(2k - 6))) % 2 ≡ 0 (mod 2)`! -/
theorem sum_diag_sq4_mod2 (k : Nat) (hk : k ≥ 7) :
    (sumInt (2 ^ (k - 3)) (fun d => (odd_sqdiff_sub k d d / (4 * (2 : Int) ^ (2 * k - 6))) % 2)) % 2 = 0 := by
  let H := 2 ^ (k - 3); let Q2 := 2 ^ (k - 4); let K : Int := (2 : Int) ^ (2 * k - 6)
  have hQ2ge8 : Q2 ≥ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k - 4)
  have hH2Q : H = 2 * Q2 := by
    show 2 ^ (k - 3) = 2 * 2 ^ (k - 4); have h : k - 3 = (k - 4) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
  have hKpos : 0 < K := by dsimp only [K]; have := Nat.two_pow_pos (2 * k - 6); exact_mod_cast this
  let f : Nat → Int := fun d => odd_sqdiff_sub k d d / (4 * K)
  let g : Nat → Int := fun d => f d % 2
  -- Pair `d` with `d ^^^ (H - 1)` over `d < Q2`!
  have hpair_sum : sumInt H g = sumInt Q2 (fun d => g d + g (d ^^^ (H - 1))) := by
    change sumInt H g = _
    (conv => lhs; rw [hH2Q, sumInt_double, sumInt_add])
    have hre : sumInt Q2 (fun d => g (Q2 + d)) = sumInt Q2 (fun d => g (d ^^^ (H - 1))) := by
      have h1 := sumInt_xor_reindex (k - 4) (Q2 - 1) (by omega) (fun d => g (Q2 + d))
      change sumInt (2 ^ (k - 4)) (fun d => g (Q2 + d)) = _
      rw [← h1]; apply sumInt_congr; intro d hd
      have harg : Q2 + (d ^^^ (Q2 - 1)) = d ^^^ (H - 1) := by
        rw [xor_pow_sub_one_eq_sub hd, xor_pow_sub_one_eq_sub (by omega : d < H)]; omega
      rw [harg]
    rw [hre, ← sumInt_add]
  let P : Nat → Int := fun d => (f d + f (d ^^^ (H - 1))) % 2
  have hmod_eq : sumInt H g % 2 = sumInt Q2 P % 2 := by
    rw [hpair_sum]
    exact b_sumInt_mod2_congr Q2 (fun d => g d + g (d ^^^ (H - 1))) P (fun d _ => by dsimp only [g, P]; omega)
  rw [hmod_eq]
  -- Evaluate `P 0 = 0`, `P (Q2 - 1) = 0`, and `P (d ^^^ (Q2 - 1)) = P d` for ALL `d < Q2`!
  have hP0 : P 0 = 0 := by
    dsimp only [P, f]; rw [Nat.zero_xor]
    have h8 := odd_sqdiff_00_div_8K k hk
    have h0 := (Wmode_00_moments k (by omega)).2.1
    have hH := (Wmode_Hm1_Hm1_structure k (by omega)).2.2.1
    have he0 : (odd_sqdiff_sub k 0 0 / (4 * K)) % 2 = 0 := by rw [h0]; exact b_even_div4K_mod2 K _ hKpos h8
    have heH : (odd_sqdiff_sub k (H - 1) (H - 1) / (4 * K)) % 2 = 0 := by rw [hH]; exact b_even_div4K_mod2 K _ hKpos h8
    omega
  have hPQm1 : P (Q2 - 1) = 0 := by
    dsimp only [P, f]
    have hcomp1 : (Q2 - 1) ^^^ (H - 1) = Q2 := by rw [xor_pow_sub_one_eq_sub (by omega : Q2 - 1 < H)]; omega
    have hcomp2 : Q2 ^^^ (H - 1) = Q2 - 1 := by rw [xor_pow_sub_one_eq_sub (by omega : Q2 < H)]; omega
    rw [hcomp1, Int.add_comm]
    have hpr := (pair_sq4_eq_uns2 k Q2 hk (by omega) (by show Q2 ≤ H - 2; omega)).2.2.2
    rw [hcomp2] at hpr
    rw [hpr]; exact uns2_mid_zero k hk
  let σ : Nat → Nat := fun d => d ^^^ (Q2 - 1)
  have hinv_P : ∀ d, d < Q2 → P (σ d) = P d := by
    intro d hd
    have hσ_sub : σ d = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd
    by_cases hd0 : d = 0
    · rw [hd0]; have : σ 0 = Q2 - 1 := by dsimp only [σ]; exact Nat.zero_xor _
      rw [this, hP0, hPQm1]
    · by_cases hdq : d = Q2 - 1
      · rw [hdq]; have : σ (Q2 - 1) = 0 := by dsimp only [σ]; exact Nat.xor_self _
        rw [this, hP0, hPQm1]
      · have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ Q2 - 2 := by omega
        have hd'1 : 1 ≤ σ d := by omega
        have hd'2 : σ d ≤ Q2 - 2 := by omega
        have hp1 := (pair_sq4_eq_uns2 k d hk hd1 (by show d ≤ H - 2; omega)).2.2.2
        have hp2 := (pair_sq4_eq_uns2 k (σ d) hk hd'1 (by show σ d ≤ H - 2; omega)).2.2.2
        dsimp only [P, f] at hp1 hp2 ⊢
        rw [hp1, hp2]; exact (uns2_bulk_symm k d hk hd1 hd2).symm
  have hQ2_ev : Q2 % 2 = 0 := by
    have : Q2 = 2 * 2 ^ (k - 5) := by
      show 2 ^ (k - 4) = 2 * 2 ^ (k - 5); have : k - 4 = (k - 5) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hdvd2 : (2 : Int) ∣ sumInt Q2 P :=
    two_dvd_sumInt_involution Q2 σ P
      (fun d hd => xor_lt_two_pow hd (by omega))
      (fun d _ => xor_cancel_right d (Q2 - 1))
      (fun d hd heq => by have : σ d = Q2 - 1 - d := xor_pow_sub_one_eq_sub hd; omega)
      hinv_P
  rcases hdvd2 with ⟨q, hq⟩; rw [hq]; omega

end MultiplicationMagic
