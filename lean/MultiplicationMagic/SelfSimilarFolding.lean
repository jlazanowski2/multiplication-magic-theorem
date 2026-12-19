/-
  MultiplicationMagic/SelfSimilarFolding.lean
  COMPLETE ZERO-SORRY UNIVERSAL PROOF OF THE SELF-SIMILAR BINARY FOLDING THEOREM
  IN PURE LEAN 4 (FOR ALL k >= 7 -> INFINITY!):

    [1] b_sq_odd_all    : ∀ k ≥ 6, b_sq k % 2 = 1
    [2] S_up_step       : ∀ m ≥ 5, S_up m % 2 = (S_up (m - 1) + anti m) % 2
    [3] D_k_pair_step   : ∀ k ≥ 10, ∀ r odd < 2^(k-6),
                          (D_k k r + D_k k (2^(k-5) - r)) % 4 =
                          (D_k (k - 1) r + 2 * f_m (k - 3) r (2^(k-5) - r) + 2) % 4
    [4] Phi_mod4_eq_one : ∀ k ≥ 7, Phi k % 4 = 1

  This is the exact arithmetic heart proving 8K | sq(0) (C_k = 0) for ALL k >= 7 -> infinity!
  Zero Mathlib dependencies, zero `sorry`, zero `native_decide`!
-/
import MultiplicationMagic.Basic

namespace MultiplicationMagic

/-- `bit_{k-2}(x + 2^{k-3})`, the shifted carry bit appearing in `K4_mid` / `Phi(k)`. -/
@[inline] def bk2Shift (k x : Nat) : Nat := bit (k - 2) (x + 2 ^ (k - 3))

/-- The self-similar 2-variable folding kernel:
    `f_m(a, b) = a0*b0 ^ bit_m(a*b) ^ (a0 ^ b0) * bit_{m-1}(a*b)`,
    where `a0 = bit 1 a`, `b0 = bit 1 b`. -/
@[inline] def f_m (m a b : Nat) : Nat :=
  let a0 := (a / 2) % 2
  let b0 := (b / 2) % 2
  let ab := a * b
  ((a0 * b0) + bit m ab + ((a0 + b0) % 2) * bit (m - 1) ab) % 2

/-- `b_sq(k) = ∑_{i < 2^{k-4}} bit_{k-1}((2i+1)^2)` (the `c = 0` parity sum). -/
def b_sq (k : Nat) : Nat :=
  sumNat (2 ^ (k - 4)) (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)))

/-- Upper-triangle sum `S_up(m) = ∑_{0 ≤ i < j < 2^{m-3}} f_m(2i+1, 2j+1)`. -/
def S_up (m : Nat) : Nat :=
  let n := 2 ^ (m - 3)
  sumNat n (fun i => sumNat n (fun j => if i < j then f_m m (2 * i + 1) (2 * j + 1) else 0))

/-- Anti-diagonal strip `anti(m) = ∑_{i < 2^{m-4}} f_m(2i+1, 2^{m-2} - (2i+1))`. -/
def anti (m : Nat) : Nat :=
  sumNat (2 ^ (m - 4)) (fun i => f_m m (2 * i + 1) (2 ^ (m - 2) - (2 * i + 1)))

/-- Diagonal 4-corner + square-bit weight `D_k(r)` for odd `r < 2^{k-5}` (`L = 2^{k-4}`). -/
@[inline] def D_k (k r : Nat) : Nat :=
  let L := 2 ^ (k - 4)
  (bk2Shift k (r * r)
   + bk2Shift k ((L - r) * (L - r))
   + 2 * bk2Shift k (r * (L - r))
   + 2 * bit (k - 1) (r * r)
   + 2 * bit (k - 1) ((L - r) * (L - r))) % 4

/-- Full diagonal sum `diag4_r2(k) = ∑_{i < 2^{k-6}} D_k(2i+1)`. -/
def diag4_r2 (k : Nat) : Nat :=
  sumNat (2 ^ (k - 6)) (fun i => D_k k (2 * i + 1))

/-- Full `Phi(k) = ∑_{a,b ∈ O_L} bit_{k-2}(a*b + 2^{k-3}) + 2 * ∑_{r ∈ O_L} bit_{k-1}(r^2)` (`L = 2^{k-4}`). -/
def Phi (k : Nat) : Nat :=
  let n := 2 ^ (k - 5)
  sumNat n (fun i => sumNat n (fun j => bk2Shift k ((2 * i + 1) * (2 * j + 1))))
  + 2 * sumNat n (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)))

-- ============================================================================
-- Helper lemmas for bit extraction under scaling by `S = 2^s` and mod `2^p`
-- ============================================================================

theorem bit_mod_two_pow {j p n : Nat} (hj : j < p) : bit j (n % 2 ^ p) = bit j n := by
  simp only [bit_eq_div_mod]
  have hpow : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (p - j) := Nat.two_pow_pos _
  have h1 : n % (2 ^ j * 2 ^ (p - j)) / 2 ^ j = (n / 2 ^ j) % 2 ^ (p - j) := by
    have hdiv := Nat.div_add_mod n (2 ^ j)
    have hq := Nat.div_add_mod (n / 2 ^ j) (2 ^ (p - j))
    have hlt : n % 2 ^ j < 2 ^ j := Nat.mod_lt n (Nat.two_pow_pos j)
    have hlt2 : (n / 2 ^ j) % 2 ^ (p - j) < 2 ^ (p - j) := Nat.mod_lt _ hpos
    have hlt3 : 2 ^ j * ((n / 2 ^ j) % 2 ^ (p - j)) + n % 2 ^ j < 2 ^ j * 2 ^ (p - j) := by
      have : ((n / 2 ^ j) % 2 ^ (p - j) + 1) ≤ 2 ^ (p - j) := hlt2
      have hm := Nat.mul_le_mul_left (2 ^ j) this
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    have hmod_eq : n % (2 ^ j * 2 ^ (p - j)) = 2 ^ j * ((n / 2 ^ j) % 2 ^ (p - j)) + n % 2 ^ j := by
      have hn : n = (2 ^ j * 2 ^ (p - j)) * ((n / 2 ^ j) / 2 ^ (p - j)) +
          (2 ^ j * ((n / 2 ^ j) % 2 ^ (p - j)) + n % 2 ^ j) := by
        calc n = 2 ^ j * (n / 2 ^ j) + n % 2 ^ j := hdiv.symm
          _ = 2 ^ j * (2 ^ (p - j) * ((n / 2 ^ j) / 2 ^ (p - j)) + (n / 2 ^ j) % 2 ^ (p - j)) + n % 2 ^ j := by
              rw [hq]
          _ = (2 ^ j * 2 ^ (p - j)) * ((n / 2 ^ j) / 2 ^ (p - j)) +
              (2 ^ j * ((n / 2 ^ j) % 2 ^ (p - j)) + n % 2 ^ j) := by
              rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      conv => lhs; rw [hn]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
    rw [hmod_eq, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [hpow, h1]
  have h2dvd : 2 ∣ 2 ^ (p - j) := by
    have hge1 : p - j ≥ 1 := by omega
    refine ⟨2 ^ (p - j - 1), ?_⟩
    have : p - j = (p - j - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  rcases h2dvd with ⟨c, hc⟩
  rw [hc, Nat.mod_mul_right_mod]

theorem bit_add_shift {j s q rem : Nat} (hj : s ≤ j) (hrem : rem < 2 ^ s) :
    bit j (q * 2 ^ s + rem) = bit (j - s) q := by
  simp only [bit_eq_div_mod]
  have hpow : 2 ^ j = 2 ^ s * 2 ^ (j - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hq : (q * 2 ^ s + rem) / 2 ^ s = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt hrem, Nat.add_zero]
  rw [hq]

-- ============================================================================
-- PART 1: UNIVERSAL PROOF OF b_sq(k) % 2 = 1 FOR ALL k >= 6!
-- ============================================================================

/-- Exact 16-case local identity for `b_sq(k) = b_sq(k-1) (mod 2)` (`k ≥ 7`), pure kernel `rfl`! -/
def check_b_sq_local : Bool :=
  allRange 2 (fun r4 =>
    allRange 8 (fun q8 =>
      let r := 2 * r4 + 1
      let qp := (q8 + 8 - 2 * r) % 8
      ((q8 / 4) % 2 + (qp / 4) % 2) % 2 == (1 + r4 + (q8 / 2) % 2) % 2))

theorem check_b_sq_local_true : check_b_sq_local = true := rfl

theorem b_sq_local_table (r4 q8 : Nat) (hr : r4 < 2) (hq : q8 < 8) :
    ((q8 / 4) % 2 + (((q8 + 8 - 2 * (2 * r4 + 1)) % 8) / 4) % 2) % 2 =
    (1 + r4 + (q8 / 2) % 2) % 2 := by
  have h1 := allRange_sound check_b_sq_local_true r4 hr
  have h2 := allRange_sound h1 q8 hq
  simpa using h2

/-- Pairing `r` with `2^{k-3} - r` proves `b_sq(k) % 2 = b_sq(k - 1) % 2` for ALL `k ≥ 7`! -/
theorem b_sq_step (k : Nat) (hk : k ≥ 7) : b_sq k % 2 = b_sq (k - 1) % 2 := by
  unfold b_sq
  have hpow : 2 ^ (k - 4) = 2 * 2 ^ (k - 5) := by
    have : k - 4 = (k - 5) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, sumNat_pair_ends]
  have hk_prev : k - 1 - 4 = k - 5 := by omega
  have hk_bit : k - 1 - 1 = k - 2 := by omega
  rw [hk_prev, hk_bit]
  -- Pointwise for each i < 2^{k-5}:
  --   (bit (k-1) (r^2) + bit (k-1) ((2^{k-3} - r)^2)) % 2 = (1 + a0 + bit (k-2) (r^2)) % 2!
  have hpt : ∀ i, i < 2 ^ (k - 5) →
      (bit (k - 1) ((2 * i + 1) * (2 * i + 1)) +
       bit (k - 1) ((2 * (2 * 2 ^ (k - 5) - 1 - i) + 1) * (2 * (2 * 2 ^ (k - 5) - 1 - i) + 1))) % 2 =
      (1 + i % 2 + bit (k - 2) ((2 * i + 1) * (2 * i + 1))) % 2 := by
    intro i hi
    let r := 2 * i + 1
    let L2 := 2 ^ (k - 3)
    have hL2 : 2 * (2 * 2 ^ (k - 5) - 1 - i) + 1 = L2 - r := by
      have : L2 = 4 * 2 ^ (k - 5) := by
        show 2 ^ (k - 3) = 4 * 2 ^ (k - 5)
        have h2 : k - 3 = (k - 5) + 2 := by omega
        rw [h2, Nat.pow_add, Nat.mul_comm]
      omega
    rw [hL2]
    let S := 2 ^ (k - 3)
    have hSpos : 0 < S := Nat.two_pow_pos _
    have hS_even : 2 ∣ S := by
      refine ⟨2 ^ (k - 4), ?_⟩
      have : k - 3 = (k - 4) + 1 := by omega
      show 2 ^ (k - 3) = 2 * 2 ^ (k - 4)
      rw [this, Nat.pow_succ, Nat.mul_comm]
    -- Scale by S = 2^{k-3}: 2^{k-2} = 2*S, 2^{k-1} = 4*S, 2^k = 8*S!
    have h2k : 2 ^ k = 8 * S := by
      have : k = (k - 3) + 3 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    have h2km1 : 2 ^ (k - 1) = 4 * S := by
      have : k - 1 = (k - 3) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    have h2km2 : 2 ^ (k - 2) = 2 * S := by
      have : k - 2 = (k - 3) + 1 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    -- Write r^2 = q * S + rem with 0 < rem < S (rem odd since r^2 odd & S even!)
    let q := (r * r) / S
    let rem := (r * r) % S
    have hrr : r * r = q * S + rem := by
      have := Nat.div_add_mod (r * r) S; rw [Nat.mul_comm] at this; exact this.symm
    have hrem_lt : rem < S := Nat.mod_lt _ hSpos
    have hrem_pos : 0 < rem := by
      have hodd : (r * r) % 2 = 1 := by
        have : r % 2 = 1 := by omega
        rw [Nat.mul_mod, this]
      rcases hS_even with ⟨Sh, hSh⟩
      have hrm : rem % 2 = 1 := by
        have h := congrArg (· % 2) hrr
        have h2s : q * S = 2 * (q * Sh) := by rw [hSh]; grind
        rw [hodd, h2s] at h; omega
      omega
    -- Wait: (L2 - r)^2 = S^2 - 2*S*r + r^2! Since k >= 7, 8 ∣ S, so 8*S ∣ S^2!
    have h8_dvd_S : 8 ∣ S := by
      refine ⟨2 ^ (k - 6), ?_⟩
      have : k - 3 = (k - 6) + 3 := by omega
      show 2 ^ (k - 3) = 8 * 2 ^ (k - 6)
      rw [this, Nat.pow_add, Nat.mul_comm]
    have hcomp_mod : ((L2 - r) * (L2 - r)) % (8 * S) =
        (((q % 8) + 8 - 2 * (r % 4)) % 8) * S + rem := by
      have hr_le : r ≤ L2 := by
        have : L2 = 4 * 2 ^ (k - 5) := by
          show 2 ^ (k - 3) = 4 * 2 ^ (k - 5)
          have h2 : k - 3 = (k - 5) + 2 := by omega
          rw [h2, Nat.pow_add, Nat.mul_comm]
        omega
      -- Pure Nat addition identity: (L2 - r)^2 + 2*S*r = S^2 + r^2!
      have hadd : (L2 - r) * (L2 - r) + 2 * S * r = S * S + r * r := by
        have hL2S : L2 = S := rfl
        rw [hL2S]
        have h1 : (S - r) * (S - r) + 2 * (S - r) * r + r * r = S * S := by
          have hs : S = (S - r) + r := (Nat.sub_add_cancel hr_le).symm
          calc (S - r) * (S - r) + 2 * (S - r) * r + r * r
              = ((S - r) + r) * ((S - r) + r) := by grind
            _ = S * S := by rw [← hs]
        have h2 : 2 * S * r = 2 * (S - r) * r + 2 * (r * r) := by
          have hs : S = (S - r) + r := (Nat.sub_add_cancel hr_le).symm
          calc 2 * S * r = 2 * ((S - r) + r) * r := by rw [← hs]
            _ = 2 * (S - r) * r + 2 * (r * r) := by grind
        omega
      -- Now reduce mod (8*S)!
      rcases h8_dvd_S with ⟨tS, htS⟩
      have hSS : S * S = (8 * S) * tS := by rw [htS]; grind
      have h2Sr : 2 * S * r = (8 * S) * (r / 4) + 2 * (r % 4) * S := by
        have hd := Nat.div_add_mod r 4
        calc 2 * S * r = 2 * S * (4 * (r / 4) + r % 4) := by rw [hd]
          _ = (8 * S) * (r / 4) + 2 * (r % 4) * S := by grind
      have hq8 : q * S = (8 * S) * (q / 8) + (q % 8) * S := by
        have hd := Nat.div_add_mod q 8
        calc q * S = (8 * (q / 8) + q % 8) * S := by rw [hd]
          _ = (8 * S) * (q / 8) + (q % 8) * S := by grind
      -- Note: 2*(r%4) <= 6 < 8, so (q%8) + 8 - 2*(r%4) is well-defined in Nat!
      have hr4_lt : 2 * (r % 4) ≤ 8 := by omega
      have hlt_rhs : (((q % 8) + 8 - 2 * (r % 4)) % 8) * S + rem < 8 * S := by
        have h1 : ((q % 8) + 8 - 2 * (r % 4)) % 8 < 8 := Nat.mod_lt _ (by decide)
        have h2 : (((q % 8) + 8 - 2 * (r % 4)) % 8 + 1) ≤ 8 := h1
        have hm := Nat.mul_le_mul_right S h2
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      -- Show ((L2-r)^2) ≡ rhs (mod 8*S) by adding 2*(r%4)*S to both sides!
      have hmod_eq : ((L2 - r) * (L2 - r) + 2 * (r % 4) * S) % (8 * S) =
          ((((q % 8) + 8 - 2 * (r % 4)) % 8) * S + rem + 2 * (r % 4) * S) % (8 * S) := by
        have hL : ((L2 - r) * (L2 - r) + 2 * S * r) % (8 * S) =
            ((L2 - r) * (L2 - r) + 2 * (r % 4) * S) % (8 * S) := by
          rw [h2Sr, ← Nat.add_assoc, Nat.add_comm ((L2 - r) * (L2 - r)), Nat.add_assoc, Nat.mul_add_mod]
        rw [← hL, hadd, hSS, hrr, hq8]
        have hL2 : ((8 * S) * tS + ((8 * S) * (q / 8) + (q % 8) * S + rem)) % (8 * S) =
            ((q % 8) * S + rem) % (8 * S) := by
          have : (8 * S) * tS + ((8 * S) * (q / 8) + (q % 8) * S + rem) =
              (8 * S) * (tS + q / 8) + ((q % 8) * S + rem) := by grind
          rw [this, Nat.mul_add_mod]
        rw [hL2]
        -- Compare ((q%8)*S + rem) with ((((q%8)+8-2*(r%4))%8)*S + rem + 2*(r%4)*S) mod 8*S!
        by_cases hge : (q % 8) ≥ 2 * (r % 4)
        · have hm8 : ((q % 8) + 8 - 2 * (r % 4)) % 8 = (q % 8) - 2 * (r % 4) := by omega
          rw [hm8]
          have hcan : ((q % 8) - 2 * (r % 4)) * S + rem + 2 * (r % 4) * S = (q % 8) * S + rem := by
            have : ((q % 8) - 2 * (r % 4) + 2 * (r % 4)) * S = (q % 8) * S := by
              rw [Nat.sub_add_cancel hge]
            rw [Nat.add_mul] at this; omega
          rw [hcan]
        · have hm8 : ((q % 8) + 8 - 2 * (r % 4)) % 8 = (q % 8) + 8 - 2 * (r % 4) := by omega
          rw [hm8]
          have hcan : ((q % 8) + 8 - 2 * (r % 4)) * S + rem + 2 * (r % 4) * S =
              (8 * S) * 1 + ((q % 8) * S + rem) := by
            have : ((q % 8) + 8 - 2 * (r % 4) + 2 * (r % 4)) * S = ((q % 8) + 8) * S := by
              rw [Nat.sub_add_cancel (by omega)]
            rw [Nat.add_mul, Nat.add_mul] at this; omega
          rw [hcan, Nat.mul_add_mod]
      have hres := mod_add_cancel (by omega : 0 < 8 * S) hmod_eq
      rw [Nat.mod_eq_of_lt hlt_rhs] at hres
      exact hres
    -- Now extract bit (k-1) and bit (k-2) via bit_mod_two_pow & bit_add_shift!
    have hb1_r : bit (k - 1) (r * r) = ((q % 8) / 4) % 2 := by
      rw [← bit_mod_two_pow (p := k) (by omega), h2k]
      have hrm : (r * r) % (8 * S) = (q % 8) * S + rem := by
        have hq8 : q * S = (8 * S) * (q / 8) + (q % 8) * S := by
          have hd := Nat.div_add_mod q 8
          calc q * S = (8 * (q / 8) + q % 8) * S := by rw [hd]
            _ = (8 * S) * (q / 8) + (q % 8) * S := by grind
        have hlt : (q % 8) * S + rem < 8 * S := by
          have h1 : q % 8 + 1 ≤ 8 := Nat.mod_lt q (by decide)
          have hm := Nat.mul_le_mul_right S h1
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        rw [hrr, hq8, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hrm, bit_add_shift (s := k - 3) (by omega) hrem_lt]
      have : k - 1 - (k - 3) = 2 := by omega
      rw [this, bit_eq_div_mod]
    have hb2_r : bit (k - 2) (r * r) = ((q % 8) / 2) % 2 := by
      rw [← bit_mod_two_pow (p := k) (by omega), h2k]
      have hrm : (r * r) % (8 * S) = (q % 8) * S + rem := by
        have hq8 : q * S = (8 * S) * (q / 8) + (q % 8) * S := by
          have hd := Nat.div_add_mod q 8
          calc q * S = (8 * (q / 8) + q % 8) * S := by rw [hd]
            _ = (8 * S) * (q / 8) + (q % 8) * S := by grind
        have hlt : (q % 8) * S + rem < 8 * S := by
          have h1 : q % 8 + 1 ≤ 8 := Nat.mod_lt q (by decide)
          have hm := Nat.mul_le_mul_right S h1
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        rw [hrr, hq8, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hrm, bit_add_shift (s := k - 3) (by omega) hrem_lt]
      have : k - 2 - (k - 3) = 1 := by omega
      rw [this, bit_eq_div_mod]
    have hb1_c : bit (k - 1) ((L2 - r) * (L2 - r)) = ((((q % 8) + 8 - 2 * (r % 4)) % 8) / 4) % 2 := by
      rw [← bit_mod_two_pow (p := k) (by omega), h2k, hcomp_mod, bit_add_shift (s := k - 3) (by omega) hrem_lt]
      have : k - 1 - (k - 3) = 2 := by omega
      rw [this, bit_eq_div_mod]
    rw [hb1_r, hb2_r, hb1_c]
    have hr4 : r % 4 = 2 * (i % 2) + 1 := by omega
    rw [hr4]
    exact b_sq_local_table (i % 2) (q % 8) (Nat.mod_lt i (by decide)) (Nat.mod_lt q (by decide))
  rw [sumNat_mod, sumNat_congr hpt, ← sumNat_mod]
  -- Now ∑_{i < 2^{k-5}} (1 + i%2 + bit (k-2) ((2i+1)^2)) % 2:
  --   Since k >= 7, 2^{k-5} >= 4 is divisible by 4, so ∑ (1 + i%2) is EVEN!
  have hsplit : sumNat (2 ^ (k - 5)) (fun i => 1 + i % 2 + bit (k - 2) ((2 * i + 1) * (2 * i + 1))) =
      sumNat (2 ^ (k - 5)) (fun i => 1 + i % 2) +
      sumNat (2 ^ (k - 5)) (fun i => bit (k - 2) ((2 * i + 1) * (2 * i + 1))) := sumNat_add _ _ _
  rw [hsplit]
  have hev_lin : sumNat (2 ^ (k - 5)) (fun i => 1 + i % 2) % 2 = 0 := by
    have h4 : 2 ^ (k - 5) = 2 * (2 * 2 ^ (k - 7)) := by
      have : k - 5 = (k - 7) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]; omega
    have h2 : ∀ n, sumNat (2 * n) (fun i => 1 + i % 2) = 3 * n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, sumNat, sumNat, ih]; omega
    rw [h4, h2]; omega
  omega

/-- **THEOREM (UNIVERSAL PARITY OF SQUARES `b_sq`)**: For EVERY `k ≥ 6`, `b_sq k % 2 = 1`! -/
theorem b_sq_odd_all (k : Nat) (hk : k ≥ 6) : b_sq k % 2 = 1 :=
  le_ind (P := fun n => b_sq n % 2 = 1) (k := 6) rfl (fun m hm ih => by
    have hstep := b_sq_step (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    rw [hstep, ih]) k hk

-- ============================================================================
-- PART 2: UNIVERSAL SELF-SIMILAR BINARY FOLDING `S_up(m) == S_up(m-1) ^ anti(m)` (ALL m >= 5)
-- ============================================================================

/-- Exact 512-case self-similar fold kernel in units of `S = 2^{m-4}` (`mod 32`, `0 < rem < S`, `m ≥ 5`),
    pure kernel `rfl` via `allRange`! -/
def check_self_similar_fold : Bool :=
  allRange 4 (fun alpha =>
    allRange 4 (fun beta =>
      allRange 32 (fun q =>
        let a0 := alpha % 2
        let b0 := beta % 2
        let fsc (P u0 v0 : Nat) : Nat :=
          (u0 * v0 + (P / 16) % 2 + ((u0 + v0) % 2) * ((P / 8) % 2)) % 2
        let P00 := q
        let P01 := (8 * alpha + 3 + 32 - q) % 32
        let P10 := (8 * beta  + 3 + 32 - q) % 32
        let P11 := (q + 64 - 8 * (alpha + beta + 1)) % 32
        (fsc P00 a0 b0 + fsc P01 a0 (1 - b0) + fsc P10 (1 - a0) b0 + fsc P11 (1 - a0) (1 - b0)) % 2 ==
        (a0 * b0 + (q / 8) % 2 + ((a0 + b0) % 2) * ((q / 4) % 2)) % 2)))

theorem check_self_similar_fold_true : check_self_similar_fold = true := rfl

theorem self_similar_fold_kernel (alpha beta q : Nat)
    (ha : alpha < 4) (hb : beta < 4) (hq : q < 32) :
    let a0 := alpha % 2
    let b0 := beta % 2
    let fsc (P u0 v0 : Nat) : Nat :=
      (u0 * v0 + (P / 16) % 2 + ((u0 + v0) % 2) * ((P / 8) % 2)) % 2
    let P00 := q
    let P01 := (8 * alpha + 3 + 32 - q) % 32
    let P10 := (8 * beta  + 3 + 32 - q) % 32
    let P11 := (q + 64 - 8 * (alpha + beta + 1)) % 32
    (fsc P00 a0 b0 + fsc P01 a0 (1 - b0) + fsc P10 (1 - a0) b0 + fsc P11 (1 - a0) (1 - b0)) % 2 =
    (a0 * b0 + (q / 8) % 2 + ((a0 + b0) % 2) * ((q / 4) % 2)) % 2 := by
  have h1 := allRange_sound check_self_similar_fold_true alpha ha
  have h2 := allRange_sound h1 beta hb
  have h3 := allRange_sound h2 q hq
  simpa using h3

/-- Helper: Symmetry `f_m m a b = f_m m b a`. -/
theorem f_m_comm (m a b : Nat) : f_m m a b = f_m m b a := by
  unfold f_m; dsimp only
  rw [Nat.mul_comm a b, Nat.mul_comm ((a / 2) % 2) ((b / 2) % 2), Nat.add_comm ((a / 2) % 2) ((b / 2) % 2)]

/-- Pointwise 4-corner self-similar identity for ANY `m ≥ 5` and ANY odd `a, b < 2^{m-3}`:
    `f_m m a b + f_m m a (M - b) + f_m m (M - a) b + f_m m (M - a) (M - b) ≡ f_m (m-1) a b (mod 2)`
    where `M = 2^{m-2}`! -/
theorem f_m_four_corner (m a b : Nat) (hm : m ≥ 5)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1)
    (ha_lt : a < 2 ^ (m - 3)) (hb_lt : b < 2 ^ (m - 3)) :
    (f_m m a b + f_m m a (2 ^ (m - 2) - b) +
     f_m m (2 ^ (m - 2) - a) b + f_m m (2 ^ (m - 2) - a) (2 ^ (m - 2) - b)) % 2 =
    f_m (m - 1) a b := by
  let M := 2 ^ (m - 2)
  let S := 2 ^ (m - 4)
  have hM_eq : M = 4 * S := by
    show 2 ^ (m - 2) = 4 * 2 ^ (m - 4)
    have : m - 2 = (m - 4) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2m1 : 2 ^ (m + 1) = 32 * S := by
    have : m + 1 = (m - 4) + 5 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hSpos : 0 < S := Nat.two_pow_pos _
  have h2_dvd_S : 2 ∣ S := by
    refine ⟨2 ^ (m - 5), ?_⟩
    have : m - 4 = (m - 5) + 1 := by omega
    show 2 ^ (m - 4) = 2 * 2 ^ (m - 5)
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hM2_dvd : 32 * S ∣ M * M := by
    rcases h2_dvd_S with ⟨Sh, hSh⟩
    refine ⟨Sh, ?_⟩
    rw [hM_eq, hSh]; grind
  -- Write a = 2*alpha + 1, b = 2*beta + 1, a*b = q*S + rem (0 < rem < S since a*b odd & 2 | S!)
  let alpha := a / 2
  let beta := b / 2
  have ha_eq : a = 2 * alpha + 1 := by omega
  have hb_eq : b = 2 * beta + 1 := by omega
  let q := (a * b) / S
  let rem := (a * b) % S
  have hab : a * b = q * S + rem := by
    have := Nat.div_add_mod (a * b) S; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : rem < S := Nat.mod_lt _ hSpos
  have hrem_pos : 0 < rem := by
    have hodd : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hb_odd]
    rcases h2_dvd_S with ⟨Sh, hSh⟩
    have : rem % 2 = 1 := by
      have h := congrArg (· % 2) hab
      have h2s : q * S = 2 * (q * Sh) := by rw [hSh]; grind
      rw [hodd, h2s] at h; omega
    omega
  have ha_le : a ≤ M := by
    have : M = 2 * 2 ^ (m - 3) := by
      show 2 ^ (m - 2) = 2 * 2 ^ (m - 3)
      have : m - 2 = (m - 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hb_le : b ≤ M := by
    have : M = 2 * 2 ^ (m - 3) := by
      show 2 ^ (m - 2) = 2 * 2 ^ (m - 3)
      have : m - 2 = (m - 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  -- Parity of (M - a)/2 and (M - b)/2: since 8 | M (m >= 5), ((M - a)/2) % 2 = 1 - alpha % 2!
  have h8_dvd_M : 8 ∣ M := by
    rcases h2_dvd_S with ⟨Sh, hSh⟩
    refine ⟨Sh, ?_⟩; rw [hM_eq, hSh]; grind
  have ha_par : ((M - a) / 2) % 2 = 1 - alpha % 2 := by
    rcases h8_dvd_M with ⟨t, ht⟩; omega
  have hb_par : ((M - b) / 2) % 2 = 1 - beta % 2 := by
    rcases h8_dvd_M with ⟨t, ht⟩; omega
  -- Helper cancellation mod 32*S:
  have hcancel : ∀ A B C : Nat, (A + C) % (32 * S) = (B + C) % (32 * S) → A % (32 * S) = B % (32 * S) :=
    fun _ _ _ hAB => mod_add_cancel (by omega : 0 < 32 * S) hAB
  -- Compute all 4 products mod 32*S in terms of q32 = q % 32, a4 = alpha % 4, b4 = beta % 4!
  let q32 := q % 32
  let a4 := alpha % 4
  let b4 := beta % 4
  have hq32 : q * S = (32 * S) * (q / 32) + q32 * S := by
    have hd := Nat.div_add_mod q 32
    calc q * S = (32 * (q / 32) + q32) * S := by rw [hd]
      _ = (32 * S) * (q / 32) + q32 * S := by grind
  have hP00 : (a * b) % (32 * S) = q32 * S + rem := by
    have hlt : q32 * S + rem < 32 * S := by
      have : q32 + 1 ≤ 32 := Nat.mod_lt q (by decide)
      have hm := Nat.mul_le_mul_right S this
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hab, hq32, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hP01 : (a * (M - b)) % (32 * S) = ((8 * a4 + 3 + 32 - q32) % 32) * S + (S - rem) := by
    have hadd : a * (M - b) + a * b = a * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb_le]
    have haM : a * M = (32 * S) * (alpha / 4) + (8 * a4 + 4) * S := by
      have hd : alpha = 4 * (alpha / 4) + a4 := (Nat.div_add_mod alpha 4).symm
      grind
    have hlt : ((8 * a4 + 3 + 32 - q32) % 32) * S + (S - rem) < 32 * S := by
      have : (8 * a4 + 3 + 32 - q32) % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : (a * (M - b) + a * b) % (32 * S) =
        ((((8 * a4 + 3 + 32 - q32) % 32) * S + (S - rem)) + a * b) % (32 * S) := by
      rw [hadd, haM, Nat.mul_add_mod]
      conv => rhs; rw [Nat.add_mod, hP00, Nat.mod_eq_of_lt hlt]
      have hre : ((8 * a4 + 3 + 32 - q32) % 32) * S + (S - rem) + (q32 * S + rem) =
          (((8 * a4 + 3 + 32 - q32) % 32) + q32 + 1) * S := by
        have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
        calc ((8 * a4 + 3 + 32 - q32) % 32) * S + (S - rem) + (q32 * S + rem)
            = ((8 * a4 + 3 + 32 - q32) % 32) * S + q32 * S + ((S - rem) + rem) := by omega
          _ = ((8 * a4 + 3 + 32 - q32) % 32) * S + q32 * S + S := by rw [hsr]
          _ = (((8 * a4 + 3 + 32 - q32) % 32) + q32 + 1) * S := by grind
      rw [hre]
      have hc32 : (((8 * a4 + 3 + 32 - q32) % 32) + q32 + 1) % 32 = (8 * a4 + 4) % 32 := by
        have hq_lt : q32 < 32 := Nat.mod_lt q (by decide)
        have ha_lt : a4 < 4 := Nat.mod_lt alpha (by decide)
        omega
      have hdiv_mod : ∀ X : Nat, (X * S) % (32 * S) = (X % 32) * S := by
        intro X
        have hd := Nat.div_add_mod X 32
        have h1 : X * S = (32 * S) * (X / 32) + (X % 32) * S := by
          calc X * S = (32 * (X / 32) + X % 32) * S := by rw [hd]
            _ = (32 * S) * (X / 32) + (X % 32) * S := by grind
        have h2 : (X % 32) * S < 32 * S := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (by decide)) hSpos
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [hdiv_mod, hdiv_mod, hc32]
    have hres := hcancel _ _ (a * b) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  have hP10 : ((M - a) * b) % (32 * S) = ((8 * b4 + 3 + 32 - q32) % 32) * S + (S - rem) := by
    have hadd : (M - a) * b + a * b = b * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha_le, Nat.mul_comm]
    have hbM : b * M = (32 * S) * (beta / 4) + (8 * b4 + 4) * S := by
      have hd : beta = 4 * (beta / 4) + b4 := (Nat.div_add_mod beta 4).symm
      grind
    have hlt : ((8 * b4 + 3 + 32 - q32) % 32) * S + (S - rem) < 32 * S := by
      have : (8 * b4 + 3 + 32 - q32) % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : ((M - a) * b + a * b) % (32 * S) =
        ((((8 * b4 + 3 + 32 - q32) % 32) * S + (S - rem)) + a * b) % (32 * S) := by
      rw [hadd, hbM, Nat.mul_add_mod]
      conv => rhs; rw [Nat.add_mod, hP00, Nat.mod_eq_of_lt hlt]
      have hre : ((8 * b4 + 3 + 32 - q32) % 32) * S + (S - rem) + (q32 * S + rem) =
          (((8 * b4 + 3 + 32 - q32) % 32) + q32 + 1) * S := by
        have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
        calc ((8 * b4 + 3 + 32 - q32) % 32) * S + (S - rem) + (q32 * S + rem)
            = ((8 * b4 + 3 + 32 - q32) % 32) * S + q32 * S + ((S - rem) + rem) := by omega
          _ = ((8 * b4 + 3 + 32 - q32) % 32) * S + q32 * S + S := by rw [hsr]
          _ = (((8 * b4 + 3 + 32 - q32) % 32) + q32 + 1) * S := by grind
      rw [hre]
      have hc32 : (((8 * b4 + 3 + 32 - q32) % 32) + q32 + 1) % 32 = (8 * b4 + 4) % 32 := by
        have hq_lt : q32 < 32 := Nat.mod_lt q (by decide)
        have hb_lt : b4 < 4 := Nat.mod_lt beta (by decide)
        omega
      have hdiv_mod : ∀ X : Nat, (X * S) % (32 * S) = (X % 32) * S := by
        intro X
        have hd := Nat.div_add_mod X 32
        have h1 : X * S = (32 * S) * (X / 32) + (X % 32) * S := by
          calc X * S = (32 * (X / 32) + X % 32) * S := by rw [hd]
            _ = (32 * S) * (X / 32) + (X % 32) * S := by grind
        have h2 : (X % 32) * S < 32 * S := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (by decide)) hSpos
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [hdiv_mod, hdiv_mod, hc32]
    have hres := hcancel _ _ (a * b) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  have hP11 : ((M - a) * (M - b)) % (32 * S) =
      ((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) * S + rem := by
    have hadd : (M - a) * (M - b) + (a + b) * M = M * M + a * b := by
      have ha1 : M = (M - a) + a := (Nat.sub_add_cancel ha_le).symm
      have hb1 : M = (M - b) + b := (Nat.sub_add_cancel hb_le).symm
      have hMM : M * M = (M - a) * (M - b) + (M - a) * b + a * (M - b) + a * b := by
        calc M * M = ((M - a) + a) * ((M - b) + b) := by rw [← ha1, ← hb1]
          _ = (M - a) * (M - b) + (M - a) * b + a * (M - b) + a * b := by grind
      have habM : (a + b) * M = (M - a) * b + a * (M - b) + 2 * (a * b) := by
        calc (a + b) * M = a * ((M - b) + b) + b * ((M - a) + a) := by
              rw [Nat.add_mul]
              conv => lhs; arg 1; rw [hb1]
              conv => lhs; arg 2; rw [ha1]
          _ = (M - a) * b + a * (M - b) + 2 * (a * b) := by grind
      omega
    have habM_mod : (a + b) * M = (32 * S) * (alpha / 4 + beta / 4) + (8 * (a4 + b4 + 1)) * S := by
      have hda : alpha = 4 * (alpha / 4) + a4 := (Nat.div_add_mod alpha 4).symm
      have hdb : beta = 4 * (beta / 4) + b4 := (Nat.div_add_mod beta 4).symm
      grind
    have hlt : ((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) * S + rem < 32 * S := by
      have : (q32 + 64 - 8 * (a4 + b4 + 1)) % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hlt00 : q32 * S + rem < 32 * S := by
      have : q32 + 1 ≤ 32 := Nat.mod_lt q (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : ((M - a) * (M - b) + (a + b) * M) % (32 * S) =
        (((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) * S + rem + (a + b) * M) % (32 * S) := by
      rw [hadd]
      rcases hM2_dvd with ⟨tM, htM⟩
      rw [htM, Nat.mul_add_mod, hP00]
      rw [habM_mod]
      have hre : ((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) * S + rem +
          ((32 * S) * (alpha / 4 + beta / 4) + 8 * (a4 + b4 + 1) * S) =
          (32 * S) * (alpha / 4 + beta / 4) +
          ((((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) * S + rem) := by grind
      rw [hre, Nat.mul_add_mod]
      have hc32 : (((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) % 32 = q32 := by
        have hq_lt : q32 < 32 := Nat.mod_lt q (by decide)
        have ha_lt : a4 < 4 := Nat.mod_lt alpha (by decide)
        have hb_lt : b4 < 4 := Nat.mod_lt beta (by decide)
        omega
      have hd := Nat.div_add_mod (((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) 32
      have hsplit : (((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) * S + rem =
          (32 * S) * ((((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) / 32) + (q32 * S + rem) := by
        rw [hc32] at hd
        calc (((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) * S + rem
            = (32 * ((((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) / 32) + q32) * S + rem := by rw [hd]
          _ = (32 * S) * ((((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) + 8 * (a4 + b4 + 1)) / 32) + (q32 * S + rem) := by grind
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt00]
    have hres := hcancel _ _ ((a + b) * M) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  -- Extract bit m, bit (m-1), bit (m-2) for all 4 products using bit_mod_two_pow & bit_add_shift!
  have hbit_extract : ∀ X P r' : Nat, r' < S → X % (32 * S) = P * S + r' →
      bit m X = (P / 16) % 2 ∧ bit (m - 1) X = (P / 8) % 2 ∧ bit (m - 2) X = (P / 4) % 2 := by
    intro X P r' hr' hX
    refine ⟨?_, ?_, ?_⟩
    · rw [← bit_mod_two_pow (p := m + 1) (by omega), h2m1, hX, bit_add_shift (s := m - 4) (by omega) hr']
      have : m - (m - 4) = 4 := by omega
      rw [this, bit_eq_div_mod]
    · rw [← bit_mod_two_pow (p := m + 1) (by omega), h2m1, hX, bit_add_shift (s := m - 4) (by omega) hr']
      have : m - 1 - (m - 4) = 3 := by omega
      rw [this, bit_eq_div_mod]
    · rw [← bit_mod_two_pow (p := m + 1) (by omega), h2m1, hX, bit_add_shift (s := m - 4) (by omega) hr']
      have : m - 2 - (m - 4) = 2 := by omega
      rw [this, bit_eq_div_mod]
  have hSrem_lt : S - rem < S := by omega
  have hb00 := hbit_extract (a * b) q32 rem hrem_lt hP00
  have hb01 := hbit_extract (a * (M - b)) ((8 * a4 + 3 + 32 - q32) % 32) (S - rem) hSrem_lt hP01
  have hb10 := hbit_extract ((M - a) * b) ((8 * b4 + 3 + 32 - q32) % 32) (S - rem) hSrem_lt hP10
  have hb11 := hbit_extract ((M - a) * (M - b)) ((q32 + 64 - 8 * (a4 + b4 + 1)) % 32) rem hrem_lt hP11
  -- Apply the 512-case kernel theorem!
  unfold f_m; dsimp only
  change (((a / 2 % 2 * (b / 2 % 2) + bit m (a * b) + (a / 2 % 2 + b / 2 % 2) % 2 * bit (m - 1) (a * b)) % 2 +
           (a / 2 % 2 * ((M - b) / 2 % 2) + bit m (a * (M - b)) + (a / 2 % 2 + (M - b) / 2 % 2) % 2 * bit (m - 1) (a * (M - b))) % 2 +
           ((M - a) / 2 % 2 * (b / 2 % 2) + bit m ((M - a) * b) + ((M - a) / 2 % 2 + b / 2 % 2) % 2 * bit (m - 1) ((M - a) * b)) % 2 +
           ((M - a) / 2 % 2 * ((M - b) / 2 % 2) + bit m ((M - a) * (M - b)) + ((M - a) / 2 % 2 + (M - b) / 2 % 2) % 2 * bit (m - 1) ((M - a) * (M - b))) % 2) % 2 =
          (a / 2 % 2 * (b / 2 % 2) + bit (m - 1) (a * b) + (a / 2 % 2 + b / 2 % 2) % 2 * bit (m - 1 - 1) (a * b)) % 2)
  have ha0_eq : (a / 2) % 2 = a4 % 2 := by clear hP00 hP01 hP10 hP11 hbit_extract hb00 hb01 hb10 hb11; omega
  have hb0_eq : (b / 2) % 2 = b4 % 2 := by clear hP00 hP01 hP10 hP11 hbit_extract hb00 hb01 hb10 hb11; omega
  have ha1_eq : ((M - a) / 2) % 2 = 1 - a4 % 2 := by clear hP00 hP01 hP10 hP11 hbit_extract hb00 hb01 hb10 hb11; rw [ha_par]; omega
  have hb1_eq : ((M - b) / 2) % 2 = 1 - b4 % 2 := by clear hP00 hP01 hP10 hP11 hbit_extract hb00 hb01 hb10 hb11; rw [hb_par]; omega
  have hm_m2 : m - 1 - 1 = m - 2 := by omega
  rw [hm_m2, hb00.1, hb00.2.1, hb00.2.2, hb01.1, hb01.2.1, hb10.1, hb10.2.1, hb11.1, hb11.2.1,
      ha0_eq, hb0_eq, ha1_eq, hb1_eq]
  exact self_similar_fold_kernel a4 b4 q32
    (Nat.mod_lt alpha (by decide)) (Nat.mod_lt beta (by decide)) (Nat.mod_lt q (by decide))

/-- **THEOREM (UNIVERSAL SELF-SIMILAR BINARY FOLDING `S_up`)**:
    For EVERY `m ≥ 5`: `S_up m % 2 = (S_up (m - 1) + anti m) % 2`! -/
theorem S_up_step (m : Nat) (hm : m ≥ 5) : S_up m % 2 = (S_up (m - 1) + anti m) % 2 := by
  unfold S_up anti
  let h := 2 ^ (m - 4)
  have hn : 2 ^ (m - 3) = 2 * h := by
    have : m - 3 = (m - 4) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hm_prev : m - 1 - 3 = m - 4 := by omega
  rw [hn, hm_prev]
  -- Pair rows i with (2*h - 1 - i) and cols j with (2*h - 1 - j) on the 2h × 2h grid!
  -- Each off-diagonal (i < j < h) covers 4 upper-triangle cells: (i,j), (i, 2h-1-j), (j, 2h-1-i), (2h-1-j, 2h-1-i)!
  -- Each diagonal (i = j < h) covers 1 upper-triangle cell: (i, 2h-1-i) = anti-diagonal!
  let F (i j : Nat) : Nat := if i < j then f_m m (2 * i + 1) (2 * j + 1) else 0
  change sumNat (2 * h) (fun i => sumNat (2 * h) (fun j => F i j)) % 2 = _
  rw [sumNat_pair_ends h]
  have hrow : ∀ i, i < h →
      sumNat (2 * h) (fun j => F i j) + sumNat (2 * h) (fun j => F (2 * h - 1 - i) j) =
      sumNat h (fun j => F i j + F i (2 * h - 1 - j) + F (2 * h - 1 - i) j + F (2 * h - 1 - i) (2 * h - 1 - j)) := by
    intro i _
    rw [sumNat_pair_ends h (F i), sumNat_pair_ends h (F (2 * h - 1 - i)), ← sumNat_add]
    apply sumNat_congr; intro j _; omega
  rw [sumNat_congr hrow]
  -- Now split inner j-sum into j < i, j = i, j > i!
  -- Wait: for i, j < h:
  --   * if i < j: F i j = f(i,j), F i (2h-1-j) = f(i, j_bar), F (2h-1-i) j = 0, F (2h-1-i) (2h-1-j) = 0!
  --   * if j < i: F i j = 0, F i (2h-1-j) = f(i, j_bar), F (2h-1-i) j = 0, F (2h-1-i) (2h-1-j) = f(i_bar, j_bar)!
  --   * if i = j: F i i = 0, F i (2h-1-i) = f(i, i_bar), F (2h-1-i) i = 0, F (2h-1-i) (2h-1-i) = 0!
  -- Swap the (j < i) terms (i, j) <-> (j, i) so they combine with (i < j) into the 4-corner sum!!
  let G (i j : Nat) : Nat :=
    F i j + F i (2 * h - 1 - j) + F (2 * h - 1 - i) j + F (2 * h - 1 - i) (2 * h - 1 - j)
  have hsum_swap : ∀ (n : Nat) (A : Nat → Nat → Nat),
      sumNat n (fun i => sumNat n (fun j => A i j)) =
      sumNat n (fun j => sumNat n (fun i => A i j)) := by
    intro n A
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumNat]
      have h1 : ∀ m, sumNat m (fun i => sumNat k (fun j => A i j) + A i k) =
          sumNat m (fun i => sumNat k (fun j => A i j)) + sumNat m (fun i => A i k) :=
        fun m => sumNat_add m _ _
      rw [h1 k, ih]
      -- Need sumNat k (fun j => sumNat k (fun i => A i j) + A k j) = sumNat k (fun j => sumNat k (fun i => A i j)) + sumNat k (fun j => A k j)
      have h2 : sumNat k (fun j => sumNat k (fun i => A i j) + A k j) =
          sumNat k (fun j => sumNat k (fun i => A i j)) + sumNat k (fun j => A k j) :=
        sumNat_add k _ _
      rw [h2]; omega
  -- Split G i j into (i < j), (j < i), (i = j)!
  let G_lt (i j : Nat) : Nat := if i < j then G i j else 0
  let G_gt (i j : Nat) : Nat := if j < i then G i j else 0
  let G_eq (i j : Nat) : Nat := if i = j then G i j else 0
  have hG_split : ∀ i j, G i j = G_lt i j + G_gt i j + G_eq i j := by
    intro i j; simp only [G_lt, G_gt, G_eq]
    by_cases h1 : i < j
    · have h2 : ¬(j < i) := by omega
      have h3 : i ≠ j := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j < i
      · have h3 : i ≠ j := by omega
        simp [h1, h2, h3]
      · have h3 : i = j := by omega
        simp [h3]
  have htot : sumNat h (fun i => sumNat h (fun j => G i j)) =
      sumNat h (fun i => sumNat h (fun j => G_lt i j + G_gt j i)) +
      sumNat h (fun i => G i i) := by
    rw [sumNat_congr (fun i _ => sumNat_congr (fun j _ => hG_split i j))]
    simp only [sumNat_add]
    have hgt_sw : sumNat h (fun i => sumNat h (fun j => G_gt i j)) =
        sumNat h (fun i => sumNat h (fun j => G_gt j i)) := hsum_swap h G_gt
    have heq_diag : sumNat h (fun i => sumNat h (fun j => G_eq i j)) =
        sumNat h (fun i => G i i) := by
      apply sumNat_congr; intro i hi
      have hsingle : ∀ n k, k < n → ∀ v : Nat, sumNat n (fun j => if k = j then v else 0) = v := by
        intro n k hk v
        induction n with
        | zero => omega
        | succ m ih =>
          simp only [sumNat]
          by_cases hkm : k = m
          · subst hkm
            have h0 : sumNat k (fun j => if k = j then v else 0) = 0 := by
              rw [sumNat_congr (g := fun _ => 0)]
              · simp [sumNat_const]
              · intro j hj
                have hne : k ≠ j := by omega
                simp [hne]
            simp [h0]
          · rw [ih (by omega)]; simp [hkm]
      have hrew : ∀ j, G_eq i j = if i = j then G i i else 0 := by
        intro j; simp only [G_eq]; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [sumNat_congr (fun j _ => hrew j), hsingle h i hi]
    rw [hgt_sw, heq_diag]
  rw [htot]
  -- Evaluate G_lt i j + G_gt j i for i, j < h (using f_m_four_corner!) and G i i = anti!
  have hM_sub : ∀ x, x < h → 2 * (2 * h - 1 - x) + 1 = 2 ^ (m - 2) - (2 * x + 1) := by
    intro x hx
    have hM : 2 ^ (m - 2) = 4 * h := by
      show 2 ^ (m - 2) = 4 * 2 ^ (m - 4)
      have : m - 2 = (m - 4) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    omega
  have hdiag_eq : sumNat h (fun i => G i i) =
      sumNat h (fun i => f_m m (2 * i + 1) (2 ^ (m - 2) - (2 * i + 1))) := by
    apply sumNat_congr; intro i hi
    simp only [G, F]
    have h1 : ¬(i < i) := by omega
    have h2 : i < 2 * h - 1 - i := by omega
    have h3 : ¬(2 * h - 1 - i < i) := by omega
    have h4 : ¬(2 * h - 1 - i < 2 * h - 1 - i) := by omega
    simp [h1, h2, h3, h4, hM_sub i hi]
  have hoff_mod : sumNat h (fun i => sumNat h (fun j => G_lt i j + G_gt j i)) % 2 =
      sumNat h (fun i => sumNat h (fun j => if i < j then f_m (m - 1) (2 * i + 1) (2 * j + 1) else 0)) % 2 := by
    rw [sumNat_mod]
    conv => rhs; rw [sumNat_mod]
    congr 1
    apply sumNat_congr; intro i hi
    rw [sumNat_mod]
    conv => rhs; rw [sumNat_mod]
    congr 1
    apply sumNat_congr; intro j hj
    by_cases hij : i < j
    · simp only [G_lt, G_gt, G, F, hij, ↓reduceIte]
      have h1 : i < 2 * h - 1 - j := by omega
      have h2 : ¬(2 * h - 1 - i < j) := by omega
      have h3 : ¬(2 * h - 1 - i < 2 * h - 1 - j) := by omega
      have h4 : ¬(j < i) := by omega
      have h5 : j < 2 * h - 1 - i := by omega
      have h6 : ¬(2 * h - 1 - j < i) := by omega
      have h7 : 2 * h - 1 - j < 2 * h - 1 - i := by omega
      simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      rw [hM_sub i hi, hM_sub j hj]
      rw [f_m_comm m (2 * j + 1) (2 ^ (m - 2) - (2 * i + 1))]
      rw [f_m_comm m (2 ^ (m - 2) - (2 * j + 1)) (2 ^ (m - 2) - (2 * i + 1))]
      have ha_lt : 2 * i + 1 < 2 ^ (m - 3) := by omega
      have hb_lt : 2 * j + 1 < 2 ^ (m - 3) := by omega
      have h4c := f_m_four_corner m (2 * i + 1) (2 * j + 1) hm (by omega) (by omega) ha_lt hb_lt
      have hfm_lt : f_m (m - 1) (2 * i + 1) (2 * j + 1) < 2 := Nat.mod_lt _ (by decide)
      rw [← h4c]
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      -- Rearrange the 4 summands!
      have : f_m m (2 * i + 1) (2 * j + 1) + f_m m (2 * i + 1) (2 ^ (m - 2) - (2 * j + 1)) +
          (f_m m (2 ^ (m - 2) - (2 * i + 1)) (2 * j + 1) +
           f_m m (2 ^ (m - 2) - (2 * i + 1)) (2 ^ (m - 2) - (2 * j + 1))) =
          f_m m (2 * i + 1) (2 * j + 1) + f_m m (2 * i + 1) (2 ^ (m - 2) - (2 * j + 1)) +
          f_m m (2 ^ (m - 2) - (2 * i + 1)) (2 * j + 1) +
          f_m m (2 ^ (m - 2) - (2 * i + 1)) (2 ^ (m - 2) - (2 * j + 1)) := by omega
      rw [this]
    · simp [G_lt, G_gt, hij]
  rw [Nat.add_mod, hoff_mod, hdiag_eq, ← Nat.add_mod]

-- ============================================================================
-- PART 3: EXACT 4-CORNER INITIAL FOLD + DIAGONAL INDUCTION => Phi(k) % 4 = 1 (ALL k >= 7)!
-- ============================================================================

/-- Exact 256-case kernel for initial 4-corner folding of `bit_{k-2}(ab + 2^{k-3})` into `f_{k-3}(a, b)`,
    pure kernel `rfl` via `allRange`! -/
def check_initial_fold : Bool :=
  allRange 4 (fun a4 =>
    allRange 4 (fun b4 =>
      allRange 16 (fun q =>
        let bk2 (P : Nat) : Nat := (((P + 4) % 16) / 8) % 2
        let P00 := q
        let P01 := (4 * a4 + 1 + 16 - q) % 16
        let P10 := (4 * b4 + 1 + 16 - q) % 16
        let P11 := (q + 32 - 4 * (a4 + b4 + 1)) % 16
        let a0 := a4 % 2
        let b0 := b4 % 2
        (bk2 P00 + bk2 P11 + bk2 P01 + bk2 P10) % 2 ==
        (a0 * b0 + (q / 4) % 2 + ((a0 + b0) % 2) * ((q / 2) % 2)) % 2)))

theorem check_initial_fold_true : check_initial_fold = true := rfl

theorem initial_fold_kernel (a4 b4 q : Nat) (ha : a4 < 4) (hb : b4 < 4) (hq : q < 16) :
    let bk2 (P : Nat) : Nat := (((P + 4) % 16) / 8) % 2
    let P00 := q
    let P01 := (4 * a4 + 1 + 16 - q) % 16
    let P10 := (4 * b4 + 1 + 16 - q) % 16
    let P11 := (q + 32 - 4 * (a4 + b4 + 1)) % 16
    let a0 := a4 % 2
    let b0 := b4 % 2
    (bk2 P00 + bk2 P11 + bk2 P01 + bk2 P10) % 2 =
    (a0 * b0 + (q / 4) % 2 + ((a0 + b0) % 2) * ((q / 2) % 2)) % 2 := by
  have h1 := allRange_sound check_initial_fold_true a4 ha
  have h2 := allRange_sound h1 b4 hb
  have h3 := allRange_sound h2 q hq
  simpa using h3

/-- Exact 1024-case kernel for the universal diagonal induction
    `D_k(r) + D_k(2^{k-5} - r) ≡ D_{k-1}(r) + 2*f_{k-3}(r, 2^{k-5}-r) + 2 (mod 4)` (`ALL k ≥ 10`),
    pure kernel `rfl` via `allRange`! -/
def check_diag_induction : Bool :=
  allRange 8 (fun r8_idx =>
    allRange 128 (fun q =>
      let r16 := 2 * r8_idx + 1
      let bk2 (P : Nat) : Nat := (((P + 16) % 128) / 32) % 2
      let bk1 (P : Nat) : Nat := (P / 64) % 2
      let bk3 (P : Nat) : Nat := (((P + 8) % 32) / 16) % 2
      let bk2_raw (P : Nat) : Nat := (P / 32) % 2
      let P_r2   := q
      let P_Lmr2 := (q + 128 - (16 * r16) % 128) % 128
      let P_rLmr := ((8 * r16) % 128 + 127 - q) % 128
      let Dk_r   := (bk2 P_r2 + bk2 P_Lmr2 + 2 * bk2 P_rLmr + 2 * bk1 P_r2 + 2 * bk1 P_Lmr2) % 4
      let P_Mr2  := (q + 128 - (8 * r16) % 128) % 128
      let P_Mpr2 := (q + 8 * r16) % 128
      let P_Mprd := (127 - q) % 128
      let Dk_Mr  := (bk2 P_Mr2 + bk2 P_Mpr2 + 2 * bk2 P_Mprd + 2 * bk1 P_Mr2 + 2 * bk1 P_Mpr2) % 4
      let P_rMmr := ((4 * r16) % 32 + 31 - q % 32) % 32
      let Dkm1_r := (bk3 (P_r2 % 32) + bk3 (P_Mr2 % 32) + 2 * bk3 P_rMmr + 2 * bk2_raw P_r2 + 2 * bk2_raw P_Mr2) % 4
      let f_anti := ((P_rMmr / 16) % 2 + (P_rMmr / 8) % 2) % 2
      (Dk_r + Dk_Mr) % 4 == (Dkm1_r + 2 * f_anti + 2) % 4))

theorem check_diag_induction_true : check_diag_induction = true := rfl

theorem diag_induction_kernel (r8_idx q : Nat) (hr : r8_idx < 8) (hq : q < 128) :
    let r16 := 2 * r8_idx + 1
    let bk2 (P : Nat) : Nat := (((P + 16) % 128) / 32) % 2
    let bk1 (P : Nat) : Nat := (P / 64) % 2
    let bk3 (P : Nat) : Nat := (((P + 8) % 32) / 16) % 2
    let bk2_raw (P : Nat) : Nat := (P / 32) % 2
    let P_r2   := q
    let P_Lmr2 := (q + 128 - (16 * r16) % 128) % 128
    let P_rLmr := ((8 * r16) % 128 + 127 - q) % 128
    let Dk_r   := (bk2 P_r2 + bk2 P_Lmr2 + 2 * bk2 P_rLmr + 2 * bk1 P_r2 + 2 * bk1 P_Lmr2) % 4
    let P_Mr2  := (q + 128 - (8 * r16) % 128) % 128
    let P_Mpr2 := (q + 8 * r16) % 128
    let P_Mprd := (127 - q) % 128
    let Dk_Mr  := (bk2 P_Mr2 + bk2 P_Mpr2 + 2 * bk2 P_Mprd + 2 * bk1 P_Mr2 + 2 * bk1 P_Mpr2) % 4
    let P_rMmr := ((4 * r16) % 32 + 31 - q % 32) % 32
    let Dkm1_r := (bk3 (P_r2 % 32) + bk3 (P_Mr2 % 32) + 2 * bk3 P_rMmr + 2 * bk2_raw P_r2 + 2 * bk2_raw P_Mr2) % 4
    let f_anti := ((P_rMmr / 16) % 2 + (P_rMmr / 8) % 2) % 2
    (Dk_r + Dk_Mr) % 4 = (Dkm1_r + 2 * f_anti + 2) % 4 := by
  have h1 := allRange_sound check_diag_induction_true r8_idx hr
  have h2 := allRange_sound h1 q hq
  simpa using h2

/-- Pointwise initial 4-corner folding of `bk2Shift k` into `f_m (k - 3)` for ALL `k ≥ 8`! -/
theorem bk2Shift_four_corner (k a b : Nat) (hk : k ≥ 8)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1)
    (ha_lt : a < 2 ^ (k - 5)) (hb_lt : b < 2 ^ (k - 5)) :
    (bk2Shift k (a * b) + bk2Shift k ((2 ^ (k - 4) - a) * (2 ^ (k - 4) - b)) +
     bk2Shift k (a * (2 ^ (k - 4) - b)) + bk2Shift k ((2 ^ (k - 4) - a) * b)) % 2 =
    f_m (k - 3) a b := by
  let L := 2 ^ (k - 4)
  let S := 2 ^ (k - 5)
  have hL_eq : L = 2 * S := by
    show 2 ^ (k - 4) = 2 * 2 ^ (k - 5)
    have : k - 4 = (k - 5) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h2km1 : 2 ^ (k - 1) = 16 * S := by
    have : k - 1 = (k - 5) + 4 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2km3 : 2 ^ (k - 3) = 4 * S := by
    have : k - 3 = (k - 5) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hSpos : 0 < S := Nat.two_pow_pos _
  have h4_dvd_S : 4 ∣ S := by
    refine ⟨2 ^ (k - 7), ?_⟩
    have : k - 5 = (k - 7) + 2 := by omega
    show 2 ^ (k - 5) = 4 * 2 ^ (k - 7)
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2_dvd_S : 2 ∣ S := by rcases h4_dvd_S with ⟨t, ht⟩; exact ⟨2 * t, by omega⟩
  have hL2_dvd : 16 * S ∣ L * L := by
    rcases h4_dvd_S with ⟨t, ht⟩
    refine ⟨t, ?_⟩; rw [hL_eq, ht]; grind
  let alpha := a / 2
  let beta := b / 2
  have ha_eq : a = 2 * alpha + 1 := by omega
  have hb_eq : b = 2 * beta + 1 := by omega
  let q := (a * b) / S
  let rem := (a * b) % S
  have hab : a * b = q * S + rem := by
    have := Nat.div_add_mod (a * b) S; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : rem < S := Nat.mod_lt _ hSpos
  have hrem_pos : 0 < rem := by
    have hodd : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hb_odd]
    rcases h2_dvd_S with ⟨Sh, hSh⟩
    have : rem % 2 = 1 := by
      have h := congrArg (· % 2) hab
      have h2s : q * S = 2 * (q * Sh) := by rw [hSh]; grind
      rw [hodd, h2s] at h; omega
    omega
  have ha_le : a ≤ L := by rw [hL_eq]; omega
  have hb_le : b ≤ L := by rw [hL_eq]; omega
  have hcancel : ∀ A B C : Nat, (A + C) % (16 * S) = (B + C) % (16 * S) → A % (16 * S) = B % (16 * S) :=
    fun _ _ _ hAB => mod_add_cancel (by omega : 0 < 16 * S) hAB
  let q16 := q % 16
  let a4 := alpha % 4
  let b4 := beta % 4
  have hq16 : q * S = (16 * S) * (q / 16) + q16 * S := by
    have hd := Nat.div_add_mod q 16
    calc q * S = (16 * (q / 16) + q16) * S := by rw [hd]
      _ = (16 * S) * (q / 16) + q16 * S := by grind
  have hP00 : (a * b) % (16 * S) = q16 * S + rem := by
    have hlt : q16 * S + rem < 16 * S := by
      have : q16 + 1 ≤ 16 := Nat.mod_lt q (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hab, hq16, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv_mod : ∀ X : Nat, (X * S) % (16 * S) = (X % 16) * S := by
    intro X
    have hd := Nat.div_add_mod X 16
    have h1 : X * S = (16 * S) * (X / 16) + (X % 16) * S := by
      calc X * S = (16 * (X / 16) + X % 16) * S := by rw [hd]
        _ = (16 * S) * (X / 16) + (X % 16) * S := by grind
    have h2 : (X % 16) * S < 16 * S := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (by decide)) hSpos
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hP01 : (a * (L - b)) % (16 * S) = ((4 * a4 + 1 + 16 - q16) % 16) * S + (S - rem) := by
    have hadd : a * (L - b) + a * b = a * L := by rw [← Nat.mul_add, Nat.sub_add_cancel hb_le]
    have haL : a * L = (16 * S) * (alpha / 4) + (4 * a4 + 2) * S := by
      have hd : alpha = 4 * (alpha / 4) + a4 := (Nat.div_add_mod alpha 4).symm
      grind
    have hlt : ((4 * a4 + 1 + 16 - q16) % 16) * S + (S - rem) < 16 * S := by
      have : (4 * a4 + 1 + 16 - q16) % 16 + 1 ≤ 16 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : (a * (L - b) + a * b) % (16 * S) =
        (((4 * a4 + 1 + 16 - q16) % 16) * S + (S - rem) + a * b) % (16 * S) := by
      rw [hadd, haL, Nat.mul_add_mod]
      conv => rhs; rw [Nat.add_mod, hP00, Nat.mod_eq_of_lt hlt]
      have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
      have hre : ((4 * a4 + 1 + 16 - q16) % 16) * S + (S - rem) + (q16 * S + rem) =
          (((4 * a4 + 1 + 16 - q16) % 16) + q16 + 1) * S := by
        calc ((4 * a4 + 1 + 16 - q16) % 16) * S + (S - rem) + (q16 * S + rem)
            = ((4 * a4 + 1 + 16 - q16) % 16) * S + q16 * S + ((S - rem) + rem) := by omega
          _ = ((4 * a4 + 1 + 16 - q16) % 16) * S + q16 * S + S := by rw [hsr]
          _ = (((4 * a4 + 1 + 16 - q16) % 16) + q16 + 1) * S := by grind
      rw [hre, hdiv_mod, hdiv_mod]
      have hq_lt := Nat.mod_lt q (by decide : 0 < 16)
      have ha_lt := Nat.mod_lt alpha (by decide : 0 < 4)
      have hc : (((4 * a4 + 1 + 16 - q16) % 16) + q16 + 1) % 16 = (4 * a4 + 2) % 16 := by omega
      rw [hc]
    have hres := hcancel _ _ (a * b) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  have hP10 : ((L - a) * b) % (16 * S) = ((4 * b4 + 1 + 16 - q16) % 16) * S + (S - rem) := by
    have hadd : (L - a) * b + a * b = b * L := by rw [← Nat.add_mul, Nat.sub_add_cancel ha_le, Nat.mul_comm]
    have hbL : b * L = (16 * S) * (beta / 4) + (4 * b4 + 2) * S := by
      have hd : beta = 4 * (beta / 4) + b4 := (Nat.div_add_mod beta 4).symm
      grind
    have hlt : ((4 * b4 + 1 + 16 - q16) % 16) * S + (S - rem) < 16 * S := by
      have : (4 * b4 + 1 + 16 - q16) % 16 + 1 ≤ 16 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : ((L - a) * b + a * b) % (16 * S) =
        (((4 * b4 + 1 + 16 - q16) % 16) * S + (S - rem) + a * b) % (16 * S) := by
      rw [hadd, hbL, Nat.mul_add_mod]
      conv => rhs; rw [Nat.add_mod, hP00, Nat.mod_eq_of_lt hlt]
      have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
      have hre : ((4 * b4 + 1 + 16 - q16) % 16) * S + (S - rem) + (q16 * S + rem) =
          (((4 * b4 + 1 + 16 - q16) % 16) + q16 + 1) * S := by
        calc ((4 * b4 + 1 + 16 - q16) % 16) * S + (S - rem) + (q16 * S + rem)
            = ((4 * b4 + 1 + 16 - q16) % 16) * S + q16 * S + ((S - rem) + rem) := by omega
          _ = ((4 * b4 + 1 + 16 - q16) % 16) * S + q16 * S + S := by rw [hsr]
          _ = (((4 * b4 + 1 + 16 - q16) % 16) + q16 + 1) * S := by grind
      rw [hre, hdiv_mod, hdiv_mod]
      have hq_lt := Nat.mod_lt q (by decide : 0 < 16)
      have hb_lt := Nat.mod_lt beta (by decide : 0 < 4)
      have hc : (((4 * b4 + 1 + 16 - q16) % 16) + q16 + 1) % 16 = (4 * b4 + 2) % 16 := by omega
      rw [hc]
    have hres := hcancel _ _ (a * b) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  have hP11 : ((L - a) * (L - b)) % (16 * S) = ((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) * S + rem := by
    have hadd : (L - a) * (L - b) + (a + b) * L = L * L + a * b := by
      have ha1 : L = (L - a) + a := (Nat.sub_add_cancel ha_le).symm
      have hb1 : L = (L - b) + b := (Nat.sub_add_cancel hb_le).symm
      have hLL : L * L = (L - a) * (L - b) + (L - a) * b + a * (L - b) + a * b := by
        calc L * L = ((L - a) + a) * ((L - b) + b) := by rw [← ha1, ← hb1]
          _ = (L - a) * (L - b) + (L - a) * b + a * (L - b) + a * b := by grind
      have habL : (a + b) * L = (L - a) * b + a * (L - b) + 2 * (a * b) := by
        calc (a + b) * L = a * ((L - b) + b) + b * ((L - a) + a) := by
              rw [Nat.add_mul]
              conv => lhs; arg 1; rw [hb1]
              conv => lhs; arg 2; rw [ha1]
          _ = (L - a) * b + a * (L - b) + 2 * (a * b) := by grind
      omega
    have habL_mod : (a + b) * L = (16 * S) * (alpha / 4 + beta / 4) + (4 * (a4 + b4 + 1)) * S := by
      have hda : alpha = 4 * (alpha / 4) + a4 := (Nat.div_add_mod alpha 4).symm
      have hdb : beta = 4 * (beta / 4) + b4 := (Nat.div_add_mod beta 4).symm
      grind
    have hlt : ((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) * S + rem < 16 * S := by
      have : (q16 + 32 - 4 * (a4 + b4 + 1)) % 16 + 1 ≤ 16 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hlt00 : q16 * S + rem < 16 * S := by
      have : q16 + 1 ≤ 16 := Nat.mod_lt q (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : ((L - a) * (L - b) + (a + b) * L) % (16 * S) =
        (((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) * S + rem + (a + b) * L) % (16 * S) := by
      rw [hadd]; rcases hL2_dvd with ⟨tL, htL⟩
      rw [htL, Nat.mul_add_mod, hP00, habL_mod]
      have hre : ((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) * S + rem +
          ((16 * S) * (alpha / 4 + beta / 4) + 4 * (a4 + b4 + 1) * S) =
          (16 * S) * (alpha / 4 + beta / 4) +
          ((((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) * S + rem) := by grind
      rw [hre, Nat.mul_add_mod]
      have hq_lt := Nat.mod_lt q (by decide : 0 < 16)
      have ha_lt := Nat.mod_lt alpha (by decide : 0 < 4)
      have hb_lt := Nat.mod_lt beta (by decide : 0 < 4)
      have hc : (((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) % 16 = q16 := by omega
      have hd := Nat.div_add_mod (((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) 16
      rw [hc] at hd
      have hsp : (((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) * S + rem =
          (16 * S) * ((((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) / 16) + (q16 * S + rem) := by
        calc (((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) * S + rem
            = (16 * ((((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) / 16) + q16) * S + rem := by rw [hd]
          _ = (16 * S) * ((((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) + 4 * (a4 + b4 + 1)) / 16) + (q16 * S + rem) := by grind
      rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt00]
    have hres := hcancel _ _ ((a + b) * L) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  have hbk2_ex : ∀ X P r' : Nat, r' < S → X % (16 * S) = P * S + r' →
      bk2Shift k X = (((P + 4) % 16) / 8) % 2 := by
    intro X P r' hr' hX
    unfold bk2Shift
    rw [← bit_mod_two_pow (p := k - 1) (by omega), h2km1, h2km3]
    rw [Nat.add_mod, hX, Nat.mod_eq_of_lt (by omega : 4 * S < 16 * S)]
    have hadd_re : P * S + r' + 4 * S = (P + 4) * S + r' := by grind
    rw [hadd_re]
    have hd := Nat.div_add_mod (P + 4) 16
    have hsp : (P + 4) * S + r' = (16 * S) * ((P + 4) / 16) + ((P + 4) % 16) * S + r' := by
      calc (P + 4) * S + r' = (16 * ((P + 4) / 16) + (P + 4) % 16) * S + r' := by rw [hd]
        _ = (16 * S) * ((P + 4) / 16) + ((P + 4) % 16) * S + r' := by grind
    have hlt : ((P + 4) % 16) * S + r' < 16 * S := by
      have : (P + 4) % 16 + 1 ≤ 16 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hsp, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [bit_add_shift (s := k - 5) (by omega) hr']
    have : k - 2 - (k - 5) = 3 := by omega
    rw [this, bit_eq_div_mod]
  have hSrem_lt : S - rem < S := by omega
  have hb00 := hbk2_ex (a * b) q16 rem hrem_lt hP00
  have hb01 := hbk2_ex (a * (L - b)) ((4 * a4 + 1 + 16 - q16) % 16) (S - rem) hSrem_lt hP01
  have hb10 := hbk2_ex ((L - a) * b) ((4 * b4 + 1 + 16 - q16) % 16) (S - rem) hSrem_lt hP10
  have hb11 := hbk2_ex ((L - a) * (L - b)) ((q16 + 32 - 4 * (a4 + b4 + 1)) % 16) rem hrem_lt hP11
  have hf_ab : f_m (k - 3) a b = (a4 % 2 * (b4 % 2) + (q16 / 4) % 2 + ((a4 % 2 + b4 % 2) % 2) * ((q16 / 2) % 2)) % 2 := by
    unfold f_m; dsimp only
    have hm1 : bit (k - 3) (a * b) = (q16 / 4) % 2 := by
      rw [← bit_mod_two_pow (p := k - 1) (by omega), h2km1, hP00, bit_add_shift (s := k - 5) (by omega) hrem_lt]
      have : k - 3 - (k - 5) = 2 := by omega
      rw [this, bit_eq_div_mod]
    have hm2 : bit (k - 3 - 1) (a * b) = (q16 / 2) % 2 := by
      rw [← bit_mod_two_pow (p := k - 1) (by omega), h2km1, hP00, bit_add_shift (s := k - 5) (by omega) hrem_lt]
      have : k - 3 - 1 - (k - 5) = 1 := by omega
      rw [this, bit_eq_div_mod]
    have ha0 : (a / 2) % 2 = a4 % 2 := by clear hP00 hP01 hP10 hP11 hbk2_ex hb00 hb01 hb10 hb11 hm1 hm2; omega
    have hb0 : (b / 2) % 2 = b4 % 2 := by clear hP00 hP01 hP10 hP11 hbk2_ex hb00 hb01 hb10 hb11 hm1 hm2; omega
    rw [hm1, hm2, ha0, hb0]
  rw [hb00, hb01, hb10, hb11, hf_ab]
  exact initial_fold_kernel a4 b4 q16
    (Nat.mod_lt alpha (by decide)) (Nat.mod_lt beta (by decide)) (Nat.mod_lt q (by decide))

/-- Exact decomposition `Phi(k) % 4 = (2 * S_up(k - 3) + diag4_r2(k)) % 4` for ALL `k ≥ 8`! -/
theorem Phi_decomp (k : Nat) (hk : k ≥ 8) :
    Phi k % 4 = (2 * S_up (k - 3) + diag4_r2 k) % 4 := by
  unfold Phi S_up diag4_r2
  dsimp only
  let h := 2 ^ (k - 6)
  have hn : 2 ^ (k - 5) = 2 * h := by
    have : k - 5 = (k - 6) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hk_s : k - 3 - 3 = k - 6 := by omega
  rw [hn, hk_s]
  -- Pair the 2h × 2h sum of bk2Shift k into h × h 4-corner blocks (i, j) with 2*h - 1 - i, 2*h - 1 - j!
  let B (i j : Nat) : Nat := bk2Shift k ((2 * i + 1) * (2 * j + 1))
  let C4 (i j : Nat) : Nat := B i j + B i (2 * h - 1 - j) + B (2 * h - 1 - i) j + B (2 * h - 1 - i) (2 * h - 1 - j)
  have hfold_grid : sumNat (2 * h) (fun i => sumNat (2 * h) (fun j => B i j)) =
      sumNat h (fun i => sumNat h (fun j => C4 i j)) := by
    rw [sumNat_pair_ends h]
    apply sumNat_congr; intro i _
    rw [sumNat_pair_ends h (B i), sumNat_pair_ends h (B (2 * h - 1 - i)), ← sumNat_add]
    apply sumNat_congr; intro j _; simp only [C4]; omega
  rw [hfold_grid]
  -- Pair the 2h square-bit sum into h pairs {i, 2*h - 1 - i}!
  rw [sumNat_pair_ends h (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)))]
  -- Split the symmetric h × h sum of C4 i j into off-diagonal 2 * ∑_{i < j} C4 i j + diagonal ∑_i C4 i i!
  have hC4_sym : ∀ i j, C4 i j = C4 j i := by
    intro i j
    simp only [C4, B, Nat.mul_comm (2 * i + 1), Nat.mul_comm (2 * (2 * h - 1 - i) + 1)]
    omega
  have hsum_swap : ∀ (n : Nat) (A : Nat → Nat → Nat),
      sumNat n (fun i => sumNat n (fun j => A i j)) =
      sumNat n (fun j => sumNat n (fun i => A i j)) := by
    intro n A
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [sumNat, sumNat_add, ih]
      have heta : sumNat m (A m) = sumNat m (fun j => A m j) := rfl
      rw [heta]; omega
  let C_lt (i j : Nat) : Nat := if i < j then C4 i j else 0
  let C_gt (i j : Nat) : Nat := if j < i then C4 i j else 0
  let C_eq (i j : Nat) : Nat := if i = j then C4 i j else 0
  have hsplit_pt : ∀ i j, C4 i j = C_lt i j + C_gt i j + C_eq i j := by
    intro i j; simp only [C_lt, C_gt, C_eq]
    by_cases h1 : i < j
    · have h2 : ¬(j < i) := by omega
      have h3 : i ≠ j := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j < i
      · have h3 : i ≠ j := by omega
        simp [h1, h2, h3]
      · have h3 : i = j := by omega
        simp [h3]
  have hC_tot : sumNat h (fun i => sumNat h (fun j => C4 i j)) =
      2 * sumNat h (fun i => sumNat h (fun j => C_lt i j)) + sumNat h (fun i => C4 i i) := by
    rw [sumNat_congr (fun i _ => sumNat_congr (fun j _ => hsplit_pt i j))]
    simp only [sumNat_add]
    have hgt_eq : sumNat h (fun i => sumNat h (fun j => C_gt i j)) =
        sumNat h (fun i => sumNat h (fun j => C_lt i j)) := by
      rw [hsum_swap h C_gt]
      apply sumNat_congr; intro i _
      apply sumNat_congr; intro j _
      simp only [C_gt, C_lt, hC4_sym j i]
    have heq_diag : sumNat h (fun i => sumNat h (fun j => C_eq i j)) = sumNat h (fun i => C4 i i) := by
      apply sumNat_congr; intro i hi
      have hsingle : ∀ n x, x < n → ∀ v : Nat, sumNat n (fun j => if x = j then v else 0) = v := by
        intro n x hx v
        induction n with
        | zero => omega
        | succ m ih =>
          simp only [sumNat]
          by_cases hxm : x = m
          · subst hxm
            have h0 : sumNat x (fun j => if x = j then v else 0) = 0 := by
              rw [sumNat_congr (g := fun _ => 0)]
              · simp [sumNat_const]
              · intro j hj
                have hne : x ≠ j := by omega
                simp [hne]
            simp [h0]
          · rw [ih (by omega)]; simp [hxm]
      have hrew : ∀ j, C_eq i j = if i = j then C4 i i else 0 := by
        intro j; simp only [C_eq]; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [sumNat_congr (fun j _ => hrew j), hsingle h i hi]
    have heta : (fun i => sumNat h (C_lt i)) = (fun i => sumNat h (fun j => C_lt i j)) := rfl
    rw [hgt_eq, heq_diag, heta]; omega
  rw [hC_tot]
  have hL_sub : ∀ x, x < h → 2 * (2 * h - 1 - x) + 1 = 2 ^ (k - 4) - (2 * x + 1) := by
    intro x hx
    have hL : 2 ^ (k - 4) = 4 * h := by
      show 2 ^ (k - 4) = 4 * 2 ^ (k - 6)
      have : k - 4 = (k - 6) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    omega
  -- Off-diagonal part mod 4: (2 * ∑ C_lt) % 4 = (2 * ∑ f_m (k-3)) % 4!
  have hoff : (2 * sumNat h (fun i => sumNat h (fun j => C_lt i j))) % 4 =
      (2 * sumNat h (fun i => sumNat h (fun j => if i < j then f_m (k - 3) (2 * i + 1) (2 * j + 1) else 0))) % 4 := by
    have hmod2 : sumNat h (fun i => sumNat h (fun j => C_lt i j)) % 2 =
        sumNat h (fun i => sumNat h (fun j => if i < j then f_m (k - 3) (2 * i + 1) (2 * j + 1) else 0)) % 2 := by
      rw [sumNat_mod]; conv => rhs; rw [sumNat_mod]
      congr 1; apply sumNat_congr; intro i hi
      rw [sumNat_mod]; conv => rhs; rw [sumNat_mod]
      congr 1; apply sumNat_congr; intro j hj
      by_cases hij : i < j
      · simp only [C_lt, C4, B, hij, ↓reduceIte]
        rw [hL_sub i hi, hL_sub j hj]
        have ha_lt : 2 * i + 1 < 2 ^ (k - 5) := by omega
        have hb_lt : 2 * j + 1 < 2 ^ (k - 5) := by omega
        have h4c := bk2Shift_four_corner k (2 * i + 1) (2 * j + 1) hk (by omega) (by omega) ha_lt hb_lt
        rw [← h4c, Nat.mod_mod]
        have : bk2Shift k ((2 * i + 1) * (2 * j + 1)) +
            bk2Shift k ((2 * i + 1) * (2 ^ (k - 4) - (2 * j + 1))) +
            bk2Shift k ((2 ^ (k - 4) - (2 * i + 1)) * (2 * j + 1)) +
            bk2Shift k ((2 ^ (k - 4) - (2 * i + 1)) * (2 ^ (k - 4) - (2 * j + 1))) =
            bk2Shift k ((2 * i + 1) * (2 * j + 1)) +
            bk2Shift k ((2 ^ (k - 4) - (2 * i + 1)) * (2 ^ (k - 4) - (2 * j + 1))) +
            bk2Shift k ((2 * i + 1) * (2 ^ (k - 4) - (2 * j + 1))) +
            bk2Shift k ((2 ^ (k - 4) - (2 * i + 1)) * (2 * j + 1)) := by omega
        rw [this]
      · simp [C_lt, hij]
    omega
  -- Diagonal part mod 4: (∑ C4 i i + 2 * ∑ (bit(r^2) + bit((L-r)^2))) % 4 = (∑ D_k (2i+1)) % 4!
  have hdiag : (sumNat h (fun i => C4 i i) +
      2 * sumNat h (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)) +
                             bit (k - 1) ((2 * (2 * h - 1 - i) + 1) * (2 * (2 * h - 1 - i) + 1)))) % 4 =
      sumNat h (fun i => D_k k (2 * i + 1)) % 4 := by
    rw [← sumNat_mul_left, ← sumNat_add, sumNat_mod]
    conv => rhs; rw [sumNat_mod]
    congr 1; apply sumNat_congr; intro i hi
    simp only [C4, B, D_k]
    rw [hL_sub i hi, Nat.mul_comm (2 ^ (k - 4) - (2 * i + 1)) (2 * i + 1), Nat.mod_mod]
    congr 1; omega
  have hre : (2 * sumNat h (fun i => sumNat h (fun j => C_lt i j)) + sumNat h (fun i => C4 i i) +
      2 * sumNat h (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)) +
                             bit (k - 1) ((2 * (2 * h - 1 - i) + 1) * (2 * (2 * h - 1 - i) + 1)))) =
      2 * sumNat h (fun i => sumNat h (fun j => C_lt i j)) +
      (sumNat h (fun i => C4 i i) +
       2 * sumNat h (fun i => bit (k - 1) ((2 * i + 1) * (2 * i + 1)) +
                              bit (k - 1) ((2 * (2 * h - 1 - i) + 1) * (2 * (2 * h - 1 - i) + 1)))) := by omega
  rw [hre, Nat.add_mod, hoff, hdiag, ← Nat.add_mod]

/-- Pointwise diagonal induction for ALL `k ≥ 10` and ALL odd `r < 2^{k-6}`:
    `(D_k k r + D_k k (2^{k-5} - r)) % 4 = (D_k (k - 1) r + 2 * f_m (k - 3) r (2^{k-5} - r) + 2) % 4`! -/
theorem D_k_pair_step (k r : Nat) (hk : k ≥ 10) (hr_odd : r % 2 = 1) (hr_lt : r < 2 ^ (k - 6)) :
    (D_k k r + D_k k (2 ^ (k - 5) - r)) % 4 =
    (D_k (k - 1) r + 2 * f_m (k - 3) r (2 ^ (k - 5) - r) + 2) % 4 := by
  let S := 2 ^ (k - 7)
  let M := 2 ^ (k - 5)
  let L := 2 ^ (k - 4)
  have hM_eq : M = 4 * S := by
    show 2 ^ (k - 5) = 4 * 2 ^ (k - 7)
    have : k - 5 = (k - 7) + 2 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have hL_eq : L = 8 * S := by
    show 2 ^ (k - 4) = 8 * 2 ^ (k - 7)
    have : k - 4 = (k - 7) + 3 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2k : 2 ^ k = 128 * S := by
    have : k = (k - 7) + 7 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2km2 : 2 ^ (k - 2) = 32 * S := by
    have : k - 2 = (k - 7) + 5 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2km3 : 2 ^ (k - 3) = 16 * S := by
    have : k - 3 = (k - 7) + 4 := by omega
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2km4 : 2 ^ (k - 4) = 8 * S := hL_eq
  have hSpos : 0 < S := Nat.two_pow_pos _
  have h8_dvd_S : 8 ∣ S := by
    refine ⟨2 ^ (k - 10), ?_⟩
    have : k - 7 = (k - 10) + 3 := by omega
    show 2 ^ (k - 7) = 8 * 2 ^ (k - 10)
    rw [this, Nat.pow_add, Nat.mul_comm]
  have h2_dvd_S : 2 ∣ S := by rcases h8_dvd_S with ⟨t, ht⟩; exact ⟨4 * t, by omega⟩
  have hM2_dvd : 128 * S ∣ M * M := by
    rcases h8_dvd_S with ⟨t, ht⟩; refine ⟨t, ?_⟩; rw [hM_eq, ht]; grind
  have hL2_dvd : 128 * S ∣ L * L := by
    rcases h8_dvd_S with ⟨t, ht⟩; refine ⟨4 * t, ?_⟩; rw [hL_eq, ht]; grind
  have hr_le_M : r ≤ M := by
    have : M = 2 * 2 ^ (k - 6) := by
      show 2 ^ (k - 5) = 2 * 2 ^ (k - 6)
      have : k - 5 = (k - 6) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hr_le_L : r ≤ L := by rw [hL_eq, hM_eq] at *; omega
  have hMr_le_L : M - r ≤ L := by rw [hL_eq, hM_eq] at *; omega
  have hL_sub_Mr : L - (M - r) = M + r := by rw [hL_eq, hM_eq] at *; omega
  let q := (r * r) / S
  let rem := (r * r) % S
  have hrr : r * r = q * S + rem := by
    have := Nat.div_add_mod (r * r) S; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : rem < S := Nat.mod_lt _ hSpos
  have hrem_pos : 0 < rem := by
    have hodd : (r * r) % 2 = 1 := by rw [Nat.mul_mod, hr_odd]
    rcases h2_dvd_S with ⟨Sh, hSh⟩
    have : rem % 2 = 1 := by
      have h := congrArg (· % 2) hrr
      have h2s : q * S = 2 * (q * Sh) := by rw [hSh]; grind
      rw [hodd, h2s] at h; omega
    omega
  have hSrem_lt : S - rem < S := by omega
  let q128 := q % 128
  let r16 := r % 16
  have hr16_eq : r16 = 2 * ((r / 2) % 8) + 1 := by omega
  have hr16_lt : r16 < 16 := Nat.mod_lt r (by decide)
  have hq128_lt : q128 < 128 := Nat.mod_lt q (by decide)
  have hcancel128 : ∀ A B C : Nat, (A + C) % (128 * S) = (B + C) % (128 * S) → A % (128 * S) = B % (128 * S) :=
    fun _ _ _ hAB => mod_add_cancel (by omega : 0 < 128 * S) hAB
  have hcancel32 : ∀ A B C : Nat, (A + C) % (32 * S) = (B + C) % (32 * S) → A % (32 * S) = B % (32 * S) :=
    fun _ _ _ hAB => mod_add_cancel (by omega : 0 < 32 * S) hAB
  have hdiv_mod128 : ∀ X : Nat, (X * S) % (128 * S) = (X % 128) * S := by
    intro X
    have hd := Nat.div_add_mod X 128
    have h1 : X * S = (128 * S) * (X / 128) + (X % 128) * S := by
      calc X * S = (128 * (X / 128) + X % 128) * S := by rw [hd]
        _ = (128 * S) * (X / 128) + (X % 128) * S := by grind
    have h2 : (X % 128) * S < 128 * S := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (by decide)) hSpos
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hdiv_mod32 : ∀ X : Nat, (X * S) % (32 * S) = (X % 32) * S := by
    intro X
    have hd := Nat.div_add_mod X 32
    have h1 : X * S = (32 * S) * (X / 32) + (X % 32) * S := by
      calc X * S = (32 * (X / 32) + X % 32) * S := by rw [hd]
        _ = (32 * S) * (X / 32) + (X % 32) * S := by grind
    have h2 : (X % 32) * S < 32 * S := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (by decide)) hSpos
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hP_r2 : (r * r) % (128 * S) = q128 * S + rem := by
    have h1 : r * r = (128 * S) * (q / 128) + (q128 * S + rem) := by
      have hd : q = 128 * (q / 128) + q128 := (Nat.div_add_mod q 128).symm
      grind
    have hlt : q128 * S + rem < 128 * S := by
      have : q128 + 1 ≤ 128 := hq128_lt
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hP_r2_32 : (r * r) % (32 * S) = (q128 % 32) * S + rem := by
    have h32_dvd : 128 * S = (32 * S) * 4 := by grind
    have h1 : (r * r) % (32 * S) = ((r * r) % (128 * S)) % (32 * S) := by
      rw [h32_dvd, Nat.mod_mul_right_mod]
    rw [h1, hP_r2]
    have hd := Nat.div_add_mod q128 32
    have h2 : q128 * S + rem = (32 * S) * (q128 / 32) + ((q128 % 32) * S + rem) := by
      calc q128 * S + rem = (32 * (q128 / 32) + q128 % 32) * S + rem := by rw [hd]
        _ = (32 * S) * (q128 / 32) + ((q128 % 32) * S + rem) := by grind
    have hlt : (q128 % 32) * S + rem < 32 * S := by
      have : q128 % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  -- Helper: (X + K_shift*S) ≡ (q128*S + rem) mod 128*S  ==>  X % (128*S) = ((q128 + 128 - K_shift%128) % 128)*S + rem
  have hsub_rem : ∀ X C : Nat, (X + C * S) % (128 * S) = (r * r) % (128 * S) →
      X % (128 * S) = ((q128 + 128 - C % 128) % 128) * S + rem := by
    intro X C hXC
    have hlt : ((q128 + 128 - C % 128) % 128) * S + rem < 128 * S := by
      have : (q128 + 128 - C % 128) % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : (X + C * S) % (128 * S) =
        (((q128 + 128 - C % 128) % 128) * S + rem + C * S) % (128 * S) := by
      rw [hXC, hP_r2]
      have hre : ((q128 + 128 - C % 128) % 128) * S + rem + C * S =
          (((q128 + 128 - C % 128) % 128) + C) * S + rem := by grind
      rw [hre]
      have hC_lt : C % 128 < 128 := Nat.mod_lt C (by decide)
      have hc128 : (((q128 + 128 - C % 128) % 128) + C) % 128 = q128 := by omega
      have hd := Nat.div_add_mod (((q128 + 128 - C % 128) % 128) + C) 128
      rw [hc128] at hd
      have hsp : (((q128 + 128 - C % 128) % 128) + C) * S + rem =
          (128 * S) * ((((q128 + 128 - C % 128) % 128) + C) / 128) + (q128 * S + rem) := by
        calc (((q128 + 128 - C % 128) % 128) + C) * S + rem
            = (128 * ((((q128 + 128 - C % 128) % 128) + C) / 128) + q128) * S + rem := by rw [hd]
          _ = (128 * S) * ((((q128 + 128 - C % 128) % 128) + C) / 128) + (q128 * S + rem) := by grind
      rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
        have : q128 + 1 ≤ 128 := hq128_lt
        have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega)]
    have hres := hcancel128 _ _ (C * S) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  -- Helper: (X + r*r) ≡ C*S mod 128*S ==> X % (128*S) = ((C%128 + 127 - q128) % 128)*S + (S - rem)
  have hneg_rem : ∀ X C : Nat, (X + r * r) % (128 * S) = (C * S) % (128 * S) →
      X % (128 * S) = ((C % 128 + 127 - q128) % 128) * S + (S - rem) := by
    intro X C hXC
    have hlt : ((C % 128 + 127 - q128) % 128) * S + (S - rem) < 128 * S := by
      have : (C % 128 + 127 - q128) % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : (X + r * r) % (128 * S) =
        (((C % 128 + 127 - q128) % 128) * S + (S - rem) + r * r) % (128 * S) := by
      rw [hXC]
      conv => rhs; rw [Nat.add_mod, hP_r2, Nat.mod_eq_of_lt hlt]
      have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
      have hre : ((C % 128 + 127 - q128) % 128) * S + (S - rem) + (q128 * S + rem) =
          (((C % 128 + 127 - q128) % 128) + q128 + 1) * S := by
        calc ((C % 128 + 127 - q128) % 128) * S + (S - rem) + (q128 * S + rem)
            = ((C % 128 + 127 - q128) % 128) * S + q128 * S + ((S - rem) + rem) := by omega
          _ = ((C % 128 + 127 - q128) % 128) * S + q128 * S + S := by rw [hsr]
          _ = (((C % 128 + 127 - q128) % 128) + q128 + 1) * S := by grind
      rw [hre, hdiv_mod128, hdiv_mod128]
      have hC_lt : C % 128 < 128 := Nat.mod_lt C (by decide)
      have hc128 : (((C % 128 + 127 - q128) % 128) + q128 + 1) % 128 = C % 128 := by omega
      rw [hc128]
    have hres := hcancel128 _ _ (r * r) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  -- 1) (L - r)^2 mod 128*S: (L - r)^2 + 16*r*S = L^2 + r^2!
  have hP_Lmr2 : ((L - r) * (L - r)) % (128 * S) = ((q128 + 128 - (16 * r16) % 128) % 128) * S + rem := by
    have hadd : (L - r) * (L - r) + (16 * r) * S = L * L + r * r := by
      have hL1 : L = (L - r) + r := (Nat.sub_add_cancel hr_le_L).symm
      have hLL : L * L = (L - r) * (L - r) + 2 * (L - r) * r + r * r := by
        calc L * L = ((L - r) + r) * ((L - r) + r) := by rw [← hL1]
          _ = (L - r) * (L - r) + 2 * (L - r) * r + r * r := by grind
      have h16 : (16 * r) * S = 2 * (L - r) * r + 2 * (r * r) := by
        calc (16 * r) * S = 2 * L * r := by rw [hL_eq]; grind
          _ = 2 * ((L - r) + r) * r := by rw [← hL1]
          _ = 2 * (L - r) * r + 2 * (r * r) := by grind
      omega
    have h1 := hsub_rem ((L - r) * (L - r)) (16 * r) (by
      rw [hadd]; rcases hL2_dvd with ⟨t, ht⟩; rw [ht, Nat.mul_add_mod])
    have hr_mod : (16 * r) % 128 = (16 * r16) % 128 := by
      have hd := Nat.div_add_mod r 16
      have : 16 * r = 128 * (2 * (r / 16)) + 16 * r16 := by
        calc 16 * r = 16 * (16 * (r / 16) + r16) := by rw [hd]
          _ = 128 * (2 * (r / 16)) + 16 * r16 := by grind
      rw [this, Nat.mul_add_mod]
    rw [hr_mod] at h1; exact h1
  -- 2) r * (L - r) mod 128*S: r*(L-r) + r*r = 8*r*S!
  have hP_rLmr : (r * (L - r)) % (128 * S) = (((8 * r16) % 128 + 127 - q128) % 128) * S + (S - rem) := by
    have hadd : r * (L - r) + r * r = (8 * r) * S := by
      calc r * (L - r) + r * r = r * ((L - r) + r) := by rw [← Nat.mul_add]
        _ = r * L := by rw [Nat.sub_add_cancel hr_le_L]
        _ = (8 * r) * S := by rw [hL_eq]; grind
    have h1 := hneg_rem (r * (L - r)) (8 * r) (by rw [hadd])
    have hr_mod : (8 * r) % 128 = (8 * r16) % 128 := by
      have hd := Nat.div_add_mod r 16
      have : 8 * r = 128 * (r / 16) + 8 * r16 := by
        calc 8 * r = 8 * (16 * (r / 16) + r16) := by rw [hd]
          _ = 128 * (r / 16) + 8 * r16 := by grind
      rw [this, Nat.mul_add_mod]
    rw [hr_mod] at h1; exact h1
  -- 3) (M - r)^2 mod 128*S: (M - r)^2 + 8*r*S = M^2 + r^2!
  have hP_Mr2 : ((M - r) * (M - r)) % (128 * S) = ((q128 + 128 - (8 * r16) % 128) % 128) * S + rem := by
    have hadd : (M - r) * (M - r) + (8 * r) * S = M * M + r * r := by
      have hM1 : M = (M - r) + r := (Nat.sub_add_cancel hr_le_M).symm
      have hMM : M * M = (M - r) * (M - r) + 2 * (M - r) * r + r * r := by
        calc M * M = ((M - r) + r) * ((M - r) + r) := by rw [← hM1]
          _ = (M - r) * (M - r) + 2 * (M - r) * r + r * r := by grind
      have h8 : (8 * r) * S = 2 * (M - r) * r + 2 * (r * r) := by
        calc (8 * r) * S = 2 * M * r := by rw [hM_eq]; grind
          _ = 2 * ((M - r) + r) * r := by rw [← hM1]
          _ = 2 * (M - r) * r + 2 * (r * r) := by grind
      omega
    have h1 := hsub_rem ((M - r) * (M - r)) (8 * r) (by
      rw [hadd]; rcases hM2_dvd with ⟨t, ht⟩; rw [ht, Nat.mul_add_mod])
    have hr_mod : (8 * r) % 128 = (8 * r16) % 128 := by
      have hd := Nat.div_add_mod r 16
      have : 8 * r = 128 * (r / 16) + 8 * r16 := by
        calc 8 * r = 8 * (16 * (r / 16) + r16) := by rw [hd]
          _ = 128 * (r / 16) + 8 * r16 := by grind
      rw [this, Nat.mul_add_mod]
    rw [hr_mod] at h1; exact h1
  -- 4) (M + r)^2 mod 128*S: (M + r)^2 = M^2 + 8*r*S + r^2!
  have hP_Mpr2 : ((M + r) * (M + r)) % (128 * S) = ((q128 + 8 * r16) % 128) * S + rem := by
    have hadd : (M + r) * (M + r) = M * M + (8 * r) * S + r * r := by
      calc (M + r) * (M + r) = M * M + 2 * M * r + r * r := by grind
        _ = M * M + (8 * r) * S + r * r := by rw [hM_eq]; grind
    have hhd := Nat.div_add_mod r 16
    have h8r : (8 * r) * S = (128 * S) * (r / 16) + (8 * r16) * S := by
      calc (8 * r) * S = (8 * (16 * (r / 16) + r16)) * S := by rw [hhd]
        _ = (128 * S) * (r / 16) + (8 * r16) * S := by grind
    rw [hadd]; rcases hM2_dvd with ⟨t, ht⟩
    rw [ht, Nat.add_assoc, Nat.mul_add_mod, h8r, Nat.add_assoc, Nat.mul_add_mod]
    have h8lt : (8 * r16) * S < 128 * S := Nat.mul_lt_mul_of_pos_right (by omega) hSpos
    rw [Nat.add_mod, hP_r2, Nat.mod_eq_of_lt h8lt]
    have hre : (8 * r16) * S + (q128 * S + rem) = (q128 + 8 * r16) * S + rem := by grind
    rw [hre]
    have hd := Nat.div_add_mod (q128 + 8 * r16) 128
    have hsp : (q128 + 8 * r16) * S + rem =
        (128 * S) * ((q128 + 8 * r16) / 128) + (((q128 + 8 * r16) % 128) * S + rem) := by
      calc (q128 + 8 * r16) * S + rem = (128 * ((q128 + 8 * r16) / 128) + (q128 + 8 * r16) % 128) * S + rem := by rw [hd]
        _ = (128 * S) * ((q128 + 8 * r16) / 128) + (((q128 + 8 * r16) % 128) * S + rem) := by grind
    have hlt : ((q128 + 8 * r16) % 128) * S + rem < 128 * S := by
      have : (q128 + 8 * r16) % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  -- 5) (M - r) * (M + r) mod 128*S: (M - r)*(M + r) + r*r = M*M!
  have hP_Mprd : ((M - r) * (M + r)) % (128 * S) = ((127 - q128) % 128) * S + (S - rem) := by
    have hadd : (M - r) * (M + r) + r * r = M * M := by
      have hM1 : M = (M - r) + r := (Nat.sub_add_cancel hr_le_M).symm
      calc (M - r) * (M + r) + r * r
          = (M - r) * ((M - r) + r + r) + r * r := by rw [← hM1]
        _ = ((M - r) + r) * ((M - r) + r) := by grind
        _ = M * M := by rw [← hM1]
    have h1 := hneg_rem ((M - r) * (M + r)) 0 (by
      rw [hadd]; rcases hM2_dvd with ⟨t, ht⟩; rw [ht, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_mod])
    simp only [Nat.zero_mod, Nat.zero_add] at h1
    exact h1
  -- 6) r * (M - r) mod 32*S: r*(M-r) + r*r = 4*r*S!
  have hP_rMmr : (r * (M - r)) % (32 * S) = (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (S - rem) := by
    have hadd : r * (M - r) + r * r = (4 * r) * S := by
      calc r * (M - r) + r * r = r * ((M - r) + r) := by rw [← Nat.mul_add]
        _ = r * M := by rw [Nat.sub_add_cancel hr_le_M]
        _ = (4 * r) * S := by rw [hM_eq]; grind
    have hr_mod : (4 * r) % 32 = (4 * r16) % 32 := by
      have hd := Nat.div_add_mod r 16
      have : 4 * r = 32 * (2 * (r / 16)) + 4 * r16 := by
        calc 4 * r = 4 * (16 * (r / 16) + r16) := by rw [hd]
          _ = 32 * (2 * (r / 16)) + 4 * r16 := by grind
      rw [this, Nat.mul_add_mod]
    have hlt : (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (S - rem) < 32 * S := by
      have : ((4 * r16) % 32 + 31 - q128 % 32) % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    have hmod : (r * (M - r) + r * r) % (32 * S) =
        ((((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (S - rem) + r * r) % (32 * S) := by
      rw [hadd]
      conv => rhs; rw [Nat.add_mod, hP_r2_32, Nat.mod_eq_of_lt hlt]
      have hsr : (S - rem) + rem = S := Nat.sub_add_cancel (Nat.le_of_lt hrem_lt)
      have hre : (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (S - rem) + ((q128 % 32) * S + rem) =
          ((((4 * r16) % 32 + 31 - q128 % 32) % 32) + q128 % 32 + 1) * S := by
        calc (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (S - rem) + ((q128 % 32) * S + rem)
            = (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (q128 % 32) * S + ((S - rem) + rem) := by omega
          _ = (((4 * r16) % 32 + 31 - q128 % 32) % 32) * S + (q128 % 32) * S + S := by rw [hsr]
          _ = ((((4 * r16) % 32 + 31 - q128 % 32) % 32) + q128 % 32 + 1) * S := by grind
      rw [hre, hdiv_mod32, hdiv_mod32, hr_mod]
      have hq32_lt : q128 % 32 < 32 := Nat.mod_lt _ (by decide)
      have hc32 : ((((4 * r16) % 32 + 31 - q128 % 32) % 32) + q128 % 32 + 1) % 32 = (4 * r16) % 32 := by omega
      rw [hc32]
    have hres := hcancel32 _ _ (r * r) hmod
    rw [Nat.mod_eq_of_lt hlt] at hres; exact hres
  -- Also (M - r)^2 mod 32*S for bk3 in D_k (k - 1) r!
  have hP_Mr2_32 : ((M - r) * (M - r)) % (32 * S) = (((q128 + 128 - (8 * r16) % 128) % 128) % 32) * S + rem := by
    have h32_dvd : 128 * S = (32 * S) * 4 := by grind
    have h1 : ((M - r) * (M - r)) % (32 * S) = (((M - r) * (M - r)) % (128 * S)) % (32 * S) := by
      rw [h32_dvd, Nat.mod_mul_right_mod]
    rw [h1, hP_Mr2]
    let Q := (q128 + 128 - (8 * r16) % 128) % 128
    have hd := Nat.div_add_mod Q 32
    have h2 : Q * S + rem = (32 * S) * (Q / 32) + ((Q % 32) * S + rem) := by
      calc Q * S + rem = (32 * (Q / 32) + Q % 32) * S + rem := by rw [hd]
        _ = (32 * S) * (Q / 32) + ((Q % 32) * S + rem) := by grind
    have hlt : (Q % 32) * S + rem < 32 * S := by
      have : Q % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  -- Bit extraction helpers!
  have hbk2_ex : ∀ X P r' : Nat, r' < S → X % (128 * S) = P * S + r' →
      bk2Shift k X = (((P + 16) % 128) / 32) % 2 := by
    intro X P r' hr' hX
    unfold bk2Shift
    rw [← bit_mod_two_pow (p := k) (by omega), h2k, h2km3, Nat.add_mod, hX,
        Nat.mod_eq_of_lt (by omega : 16 * S < 128 * S)]
    have hre : P * S + r' + 16 * S = (P + 16) * S + r' := by grind
    rw [hre]
    have hd := Nat.div_add_mod (P + 16) 128
    have hsp : (P + 16) * S + r' = (128 * S) * ((P + 16) / 128) + ((P + 16) % 128) * S + r' := by
      calc (P + 16) * S + r' = (128 * ((P + 16) / 128) + (P + 16) % 128) * S + r' := by rw [hd]
        _ = (128 * S) * ((P + 16) / 128) + ((P + 16) % 128) * S + r' := by grind
    have hlt : ((P + 16) % 128) * S + r' < 128 * S := by
      have : (P + 16) % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hsp, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, bit_add_shift (s := k - 7) (by omega) hr']
    have : k - 2 - (k - 7) = 5 := by omega
    rw [this, bit_eq_div_mod]
  have hbk1_ex : ∀ X P r' : Nat, r' < S → X % (128 * S) = P * S + r' →
      bit (k - 1) X = (P / 64) % 2 := by
    intro X P r' hr' hX
    rw [← bit_mod_two_pow (p := k) (by omega), h2k, hX, bit_add_shift (s := k - 7) (by omega) hr']
    have : k - 1 - (k - 7) = 6 := by omega
    rw [this, bit_eq_div_mod]
  have hbk2raw_ex : ∀ X P r' : Nat, r' < S → X % (128 * S) = P * S + r' →
      bit (k - 2) X = (P / 32) % 2 := by
    intro X P r' hr' hX
    rw [← bit_mod_two_pow (p := k) (by omega), h2k, hX, bit_add_shift (s := k - 7) (by omega) hr']
    have : k - 2 - (k - 7) = 5 := by omega
    rw [this, bit_eq_div_mod]
  have hbk3_ex : ∀ X P r' : Nat, r' < S → X % (32 * S) = P * S + r' →
      bk2Shift (k - 1) X = (((P + 8) % 32) / 16) % 2 := by
    intro X P r' hr' hX
    unfold bk2Shift
    have hk1 : k - 1 - 2 = k - 3 := by omega
    have hk2 : k - 1 - 3 = k - 4 := by omega
    rw [hk1, hk2, ← bit_mod_two_pow (p := k - 2) (by omega), h2km2, h2km4, Nat.add_mod, hX,
        Nat.mod_eq_of_lt (by omega : 8 * S < 32 * S)]
    have hre : P * S + r' + 8 * S = (P + 8) * S + r' := by grind
    rw [hre]
    have hd := Nat.div_add_mod (P + 8) 32
    have hsp : (P + 8) * S + r' = (32 * S) * ((P + 8) / 32) + ((P + 8) % 32) * S + r' := by
      calc (P + 8) * S + r' = (32 * ((P + 8) / 32) + (P + 8) % 32) * S + r' := by rw [hd]
        _ = (32 * S) * ((P + 8) / 32) + ((P + 8) % 32) * S + r' := by grind
    have hlt : ((P + 8) % 32) * S + r' < 32 * S := by
      have : (P + 8) % 32 + 1 ≤ 32 := Nat.mod_lt _ (by decide)
      have hm := Nat.mul_le_mul_right S this; rw [Nat.add_mul, Nat.one_mul] at hm; omega
    rw [hsp, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, bit_add_shift (s := k - 7) (by omega) hr']
    have : k - 3 - (k - 7) = 4 := by omega
    rw [this, bit_eq_div_mod]
  have hf_anti_ex : f_m (k - 3) r (M - r) =
      ((((4 * r16) % 32 + 31 - q128 % 32) % 32 / 16) % 2 +
       (((4 * r16) % 32 + 31 - q128 % 32) % 32 / 8) % 2) % 2 := by
    unfold f_m; dsimp only
    have h8M : 8 ∣ M := by rcases h2_dvd_S with ⟨Sh, hSh⟩; refine ⟨Sh, ?_⟩; rw [hM_eq, hSh]; grind
    have hpar : ((M - r) / 2) % 2 = 1 - (r / 2) % 2 := by
      rcases h8M with ⟨t, ht⟩
      have hrl : r ≤ 8 * t := by rw [← ht]; exact hr_le_M
      rw [ht]; clear ht hM_eq hL_eq h2k h2km2 h2km3 h2km4 hM2_dvd hL2_dvd hrr hP_r2 hP_r2_32 hsub_rem hneg_rem hP_Lmr2 hP_rLmr hP_Mr2 hP_Mpr2 hP_Mprd hP_rMmr hP_Mr2_32 hbk2_ex hbk1_ex hbk2raw_ex hbk3_ex
      omega
    have hmul0 : (r / 2) % 2 * (((M - r) / 2) % 2) = 0 := by
      rw [hpar]
      rcases Nat.mod_two_eq_zero_or_one (r / 2) with h | h <;> simp [h]
    have hadd1 : ((r / 2) % 2 + ((M - r) / 2) % 2) % 2 = 1 := by
      rw [hpar]
      rcases Nat.mod_two_eq_zero_or_one (r / 2) with h | h <;> simp [h]
    have hb1 : bit (k - 3) (r * (M - r)) = (((4 * r16) % 32 + 31 - q128 % 32) % 32 / 16) % 2 := by
      rw [← bit_mod_two_pow (p := k - 2) (by omega), h2km2, hP_rMmr, bit_add_shift (s := k - 7) (by omega) hSrem_lt]
      have : k - 3 - (k - 7) = 4 := by omega
      rw [this, bit_eq_div_mod]
    have hb2 : bit (k - 3 - 1) (r * (M - r)) = (((4 * r16) % 32 + 31 - q128 % 32) % 32 / 8) % 2 := by
      rw [← bit_mod_two_pow (p := k - 2) (by omega), h2km2, hP_rMmr, bit_add_shift (s := k - 7) (by omega) hSrem_lt]
      have : k - 3 - 1 - (k - 7) = 3 := by omega
      rw [this, bit_eq_div_mod]
    rw [hmul0, hadd1, hb1, hb2, Nat.zero_add, Nat.one_mul]
  -- Unfold D_k on all 3 occurrences and apply diag_induction_kernel!
  unfold D_k; dsimp only
  have hk_m14 : k - 1 - 4 = k - 5 := by omega
  have hk_m11 : k - 1 - 1 = k - 2 := by omega
  rw [hk_m14, hk_m11]
  change ((bk2Shift k (r * r) + bk2Shift k ((L - r) * (L - r)) + 2 * bk2Shift k (r * (L - r)) +
           2 * bit (k - 1) (r * r) + 2 * bit (k - 1) ((L - r) * (L - r))) % 4 +
          (bk2Shift k ((M - r) * (M - r)) + bk2Shift k ((L - (M - r)) * (L - (M - r))) +
           2 * bk2Shift k ((M - r) * (L - (M - r))) +
           2 * bit (k - 1) ((M - r) * (M - r)) + 2 * bit (k - 1) ((L - (M - r)) * (L - (M - r)))) % 4) % 4 =
         ((bk2Shift (k - 1) (r * r) + bk2Shift (k - 1) ((M - r) * (M - r)) +
           2 * bk2Shift (k - 1) (r * (M - r)) +
           2 * bit (k - 2) (r * r) + 2 * bit (k - 2) ((M - r) * (M - r))) % 4 +
          2 * f_m (k - 3) r (M - r) + 2) % 4
  rw [hL_sub_Mr]
  rw [hbk2_ex _ _ _ hrem_lt hP_r2,
      hbk2_ex _ _ _ hrem_lt hP_Lmr2,
      hbk2_ex _ _ _ hSrem_lt hP_rLmr,
      hbk1_ex _ _ _ hrem_lt hP_r2,
      hbk1_ex _ _ _ hrem_lt hP_Lmr2,
      hbk2_ex _ _ _ hrem_lt hP_Mr2,
      hbk2_ex _ _ _ hrem_lt hP_Mpr2,
      hbk2_ex _ _ _ hSrem_lt hP_Mprd,
      hbk1_ex _ _ _ hrem_lt hP_Mr2,
      hbk1_ex _ _ _ hrem_lt hP_Mpr2,
      hbk3_ex _ _ _ hrem_lt hP_r2_32,
      hbk3_ex _ _ _ hrem_lt hP_Mr2_32,
      hbk3_ex _ _ _ hSrem_lt hP_rMmr,
      hbk2raw_ex _ _ _ hrem_lt hP_r2,
      hbk2raw_ex _ _ _ hrem_lt hP_Mr2,
      hf_anti_ex]
  have hker := diag_induction_kernel ((r / 2) % 8) q128 (Nat.mod_lt _ (by decide)) hq128_lt
  simp only at hker
  rw [← hr16_eq] at hker
  exact hker

/-- Universal diagonal sum recursion: `diag4_r2 k % 4 = (diag4_r2 (k - 1) + 2 * anti (k - 3)) % 4` (`ALL k ≥ 10`)! -/
theorem diag4_r2_step (k : Nat) (hk : k ≥ 10) :
    diag4_r2 k % 4 = (diag4_r2 (k - 1) + 2 * anti (k - 3)) % 4 := by
  unfold diag4_r2 anti
  let h := 2 ^ (k - 7)
  have hpow : 2 ^ (k - 6) = 2 * h := by
    have : k - 6 = (k - 7) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hk1 : k - 1 - 6 = k - 7 := by omega
  have hk2 : k - 3 - 4 = k - 7 := by omega
  have hk3 : k - 3 - 2 = k - 5 := by omega
  rw [hpow, hk1, hk2, hk3, sumNat_pair_ends h]
  have hpt : ∀ i, i < h →
      (D_k k (2 * i + 1) + D_k k (2 * (2 * h - 1 - i) + 1)) % 4 =
      (D_k (k - 1) (2 * i + 1) + 2 * f_m (k - 3) (2 * i + 1) (2 ^ (k - 5) - (2 * i + 1)) + 2) % 4 := by
    intro i hi
    have hM_sub : 2 * (2 * h - 1 - i) + 1 = 2 ^ (k - 5) - (2 * i + 1) := by
      have : 2 ^ (k - 5) = 4 * h := by
        show 2 ^ (k - 5) = 4 * 2 ^ (k - 7)
        have : k - 5 = (k - 7) + 2 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      omega
    have hr_lt : 2 * i + 1 < 2 ^ (k - 6) := by omega
    rw [hM_sub]
    exact D_k_pair_step k (2 * i + 1) hk (by omega) hr_lt
  rw [sumNat_mod, sumNat_congr hpt, ← sumNat_mod]
  have hsplit : sumNat h (fun i => D_k (k - 1) (2 * i + 1) +
        2 * f_m (k - 3) (2 * i + 1) (2 ^ (k - 5) - (2 * i + 1)) + 2) =
      sumNat h (fun i => D_k (k - 1) (2 * i + 1)) +
      2 * sumNat h (fun i => f_m (k - 3) (2 * i + 1) (2 ^ (k - 5) - (2 * i + 1))) +
      2 * h := by
    rw [sumNat_add, sumNat_add, sumNat_mul_left, sumNat_const, Nat.mul_comm h 2]
  rw [hsplit]
  have h4_dvd : 4 ∣ 2 * h := by
    refine ⟨2 ^ (k - 8), ?_⟩
    have : k - 7 = (k - 8) + 1 := by omega
    show 2 * 2 ^ (k - 7) = 4 * 2 ^ (k - 8)
    rw [this, Nat.pow_succ]; grind
  rcases h4_dvd with ⟨t, ht⟩
  rw [ht]
  dsimp only [h]
  omega

/-- Universal `Phi` invariance step: `Phi k % 4 = Phi (k - 1) % 4` for ALL `k ≥ 10`!
    The two `2 * anti (k - 3)` strips from `2 * S_up` and `diag4_r2` cancel identically mod 4! -/
theorem Phi_step (k : Nat) (hk : k ≥ 10) : Phi k % 4 = Phi (k - 1) % 4 := by
  rw [Phi_decomp k (by omega), Phi_decomp (k - 1) (by omega)]
  have hS := S_up_step (k - 3) (by omega)
  have hD := diag4_r2_step k hk
  have hk_eq : k - 3 - 1 = k - 1 - 3 := by omega
  rw [hk_eq] at hS
  have h2S : (2 * S_up (k - 3)) % 4 = (2 * S_up (k - 1 - 3) + 2 * anti (k - 3)) % 4 := by omega
  rw [Nat.add_mod, h2S, hD]
  omega

theorem Phi_7_mod4 : Phi 7 % 4 = 1 := rfl
theorem Phi_8_mod4 : Phi 8 % 4 = 1 := rfl
theorem Phi_9_mod4 : Phi 9 % 4 = 1 := rfl

/-- **MAIN THEOREM (UNIVERSAL SELF-SIMILAR BINARY FOLDING `Phi(k) ≡ 1 (mod 4)`)**:
    For EVERY `k ≥ 7` (out to infinity!), `Phi k % 4 = 1`!
    Zero `sorry`, zero `native_decide`, zero Mathlib dependencies! -/
theorem Phi_mod4_eq_one (k : Nat) (hk : k ≥ 7) : Phi k % 4 = 1 := by
  by_cases h7 : k = 7
  · subst h7; exact Phi_7_mod4
  · by_cases h8 : k = 8
    · subst h8; exact Phi_8_mod4
    · exact le_ind (P := fun n => Phi n % 4 = 1) (k := 9) Phi_9_mod4 (fun m hm ih => by
        have hstep := Phi_step (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        rw [hstep, ih]) k (by omega)

end MultiplicationMagic
