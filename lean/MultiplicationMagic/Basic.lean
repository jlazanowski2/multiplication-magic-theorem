/-
  MultiplicationMagic/Basic.lean
  Zero-dependency core definitions & elementary bit/modular lemmas for the
  Universal Binary-Multiplication 2-Renyi Quantum-Magic Law:
      2^{M_2(M_k)} = 2^{8k - 33} / D_k   (D_k odd),   for all k >= 6, b >= k.
-/

namespace MultiplicationMagic

/-- Extract bit `k` (0 or 1) of a natural number `n`. -/
@[inline] def bit (k n : Nat) : Nat := (n / 2 ^ k) % 2

/-- Output bit `k` of the product of odd integers `(2*u + 1)` and `(2*v + 1)`. -/
@[inline] def multBit (k u v : Nat) : Nat := bit k ((2 * u + 1) * (2 * v + 1))

/-- Sign `(-1)^b` in `Int` for `b : Nat` (depends only on `b % 2`). -/
@[inline] def signBit (b : Nat) : Int := if b % 2 = 0 then 1 else -1

/-- Binary inner product mod 2 of `a, b : Nat` over `r` bits. -/
def dot2 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | r + 1, a, b => (dot2 r (a / 2) (b / 2) + (a % 2) * (b % 2)) % 2

/-- Character `(-1)^{<a, b>}` on `r`-bit naturals. -/
@[inline] def chi (r a b : Nat) : Int := signBit (dot2 r a b)

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumInt m f + f m

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumNat m f + f m

/-- Exact Walsh-Hadamard Transform of `f : Nat → Int` on `{0, ..., 2^r - 1}`. -/
def wht (r : Nat) (f : Nat → Int) (b : Nat) : Int :=
  sumInt (2 ^ r) (fun x => f x * chi r b x)

-- ============================================================================
-- Elementary `sumInt` & `sumNat` algebraic lemmas
-- ============================================================================

theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl

theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt_succ, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt_succ, ih, Int.add_mul]

theorem sumInt_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumInt n (fun i => sumInt m (fun j => f i j)) =
    sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumInt_zero]
    symm
    have h := sumInt_const m 0
    simpa using h
  | succ k ih =>
    simp only [sumInt_succ, ih]
    rw [← sumInt_add]

theorem sumInt_split_add (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumInt]
  | succ m ih =>
    rw [Nat.add_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_double (n : Nat) (f : Nat → Int) :
    sumInt (2 * n) f = sumInt n (fun i => f i + f (n + i)) := by
  have h2 : 2 * n = n + n := by omega
  rw [h2, sumInt_split_add, sumInt_add]

theorem sumInt_even_odd (n : Nat) (f : Nat → Int) :
    sumInt (2 * n) f = sumInt n (fun i => f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, sumInt_succ, sumInt_succ, ih, sumInt_succ]
    omega

theorem sumInt_single (n k : Nat) (hk : k < n) (v : Int) :
    sumInt n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumInt_succ]
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumInt k (fun i => if i = k then v else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0)]
        · simpa using sumInt_const k 0
        · intro i hi; simp [Nat.ne_of_lt hi]
      simp [h0]
    · have hlt : k < m := by omega
      rw [ih hlt]
      simp [Ne.symm hkm]

theorem sumInt_dvd {n : Nat} {d : Int} {f : Nat → Int}
    (h : ∀ i, i < n → d ∣ f i) : d ∣ sumInt n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    simp only [sumInt_succ]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

-- ============================================================================
-- Elementary `sumNat` lemmas
-- ============================================================================

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih]
    rw [Nat.succ_mul]

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mod (n m : Nat) (f : Nat → Nat) :
    sumNat n f % m = sumNat n (fun i => f i % m) % m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [Nat.add_mod, ih, Nat.mod_add_mod]

theorem sumNat_split_add (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [Nat.add_succ, sumNat, sumNat, ih]
    omega

theorem sumNat_rev (n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f (n - 1 - i)) = sumNat n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [sumNat]
    have h0 : m + 1 - 1 - m = 0 := by omega
    rw [h0]
    have hshift : sumNat m (fun i => f (m + 1 - 1 - i)) = sumNat m (fun i => f ((m - 1 - i) + 1)) := by
      apply sumNat_congr
      intro i hi
      congr 1; omega
    rw [hshift, ih (fun j => f (j + 1))]
    clear ih hshift h0
    induction m with
    | zero => simp [sumNat]
    | succ k ih2 =>
      simp only [sumNat] at ih2 ⊢
      omega

theorem sumNat_pair_ends (n : Nat) (f : Nat → Nat) :
    sumNat (2 * n) f = sumNat n (fun i => f i + f (2 * n - 1 - i)) := by
  have h2 : 2 * n = n + n := by omega
  rw [h2, sumNat_split_add, sumNat_add]
  congr 1
  rw [← sumNat_rev n (fun i => f (n + i))]
  apply sumNat_congr
  intro i hi
  congr 1; omega

-- ============================================================================
-- Elementary `bit` / `signBit` / `dot2` / `chi` properties
-- ============================================================================

theorem bit_eq_div_mod (k n : Nat) : bit k n = (n / 2 ^ k) % 2 := rfl

theorem signBit_add (a b : Nat) : signBit (a + b) = signBit a * signBit b := by
  simp only [signBit]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb]

theorem signBit_mod2 (a : Nat) : signBit (a % 2) = signBit a := by
  simp [signBit]

theorem signBit_sq (a : Nat) : signBit a * signBit a = 1 := by
  simp only [signBit]
  split <;> decide

theorem dot2_comm (r a b : Nat) : dot2 r a b = dot2 r b a := by
  induction r generalizing a b with
  | zero => rfl
  | succ m ih =>
    simp only [dot2, ih (a / 2) (b / 2), Nat.mul_comm (a % 2) (b % 2)]

theorem dot2_zero_left (r b : Nat) : dot2 r 0 b = 0 := by
  induction r generalizing b with
  | zero => rfl
  | succ m ih => simp [dot2, ih]

theorem dot2_zero_right (r a : Nat) : dot2 r a 0 = 0 := by
  rw [dot2_comm, dot2_zero_left]

theorem dot2_xor_right (r a x y : Nat) :
    dot2 r a (x ^^^ y) = (dot2 r a x + dot2 r a y) % 2 := by
  induction r generalizing a x y with
  | zero => rfl
  | succ m ih =>
    simp only [dot2]
    have hdiv2 : ∀ n i, (n / 2).testBit i = n.testBit (i + 1) := by
      intro n i
      have h1 : n / 2 = n / 2 ^ 1 := by simp
      rw [h1, Nat.testBit_div_two_pow, Nat.add_comm]
    have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [hdiv2, Nat.testBit_xor, Nat.testBit_xor, hdiv2, hdiv2]
    have hmod : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
      have h0 := Nat.testBit_xor x y 0
      simp only [Nat.testBit_zero] at h0
      have hl : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hy : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      rcases hl with hl | hl <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all
    rw [hdiv, hmod, ih (a / 2) (x / 2) (y / 2)]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    have hx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    have hy : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    rcases ha with ha | ha <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [ha, hx, hy] <;> omega

theorem chi_comm (r a b : Nat) : chi r a b = chi r b a := by
  simp only [chi, dot2_comm]

theorem chi_zero_left (r b : Nat) : chi r 0 b = 1 := by
  simp [chi, dot2_zero_left, signBit]

theorem chi_zero_right (r a : Nat) : chi r a 0 = 1 := by
  simp [chi, dot2_zero_right, signBit]

theorem chi_xor_right (r a x y : Nat) :
    chi r a (x ^^^ y) = chi r a x * chi r a y := by
  simp only [chi, dot2_xor_right, signBit_mod2, signBit_add]

theorem chi_sq (r a b : Nat) : chi r a b * chi r a b = 1 :=
  signBit_sq _

/-- Orthogonality of Walsh characters on `{0, ..., 2^r - 1}`:
    `∑_{b < 2^r} chi r b y = if y = 0 then 2^r else 0` for all `y < 2^r`. -/
theorem sumInt_chi_orthog (r y : Nat) (hy : y < 2 ^ r) :
    sumInt (2 ^ r) (fun b => chi r b y) = if y = 0 then (2 ^ r : Int) else 0 := by
  induction r generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    simp [sumInt, chi, dot2, signBit]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumInt_even_odd]
    have hsplit : ∀ i, chi (m + 1) (2 * i) y + chi (m + 1) (2 * i + 1) y =
        chi m i (y / 2) * (1 + signBit (y % 2)) := by
      intro i
      simp only [chi, dot2]
      have h1 : (2 * i) / 2 = i := by omega
      have h2 : (2 * i) % 2 = 0 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      have h4 : (2 * i + 1) % 2 = 1 := by omega
      rw [h1, h2, h3, h4]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, signBit_mod2, signBit_add]
      have hsb : signBit (dot2 m i (y / 2)) * 1 = signBit (dot2 m i (y / 2)) := Int.mul_one _
      rw [Int.mul_add, hsb]
    rw [sumInt_congr (fun i _ => hsplit i), sumInt_mul_right]
    have hydiv : y / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hy; omega
    rw [ih (y / 2) hydiv]
    by_cases hym : y % 2 = 0
    · have hsb : 1 + signBit (y % 2) = 2 := by simp [signBit, hym]
      rw [hsb]
      by_cases hyd : y / 2 = 0
      · have hy0 : y = 0 := by omega
        simp [hy0, Int.pow_succ]
      · have hyne : y ≠ 0 := by omega
        simp [hyne, hyd]
    · have hym1 : y % 2 = 1 := by omega
      have hsb : 1 + signBit (y % 2) = 0 := by simp [signBit, hym1]
      have hyne : y ≠ 0 := by omega
      simp [hsb, hyne]

/-- Fast kernel-reducible universal Boolean checker on `{0, ..., n - 1}` (pure kernel `rfl`, ZERO `native_decide`!). -/
def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => p m && allRange m p

theorem allRange_sound {n : Nat} {p : Nat → Bool} (h : allRange n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [allRange, Bool.and_eq_true] at h
    by_cases him : i = m
    · subst him; exact h.1
    · exact ih h.2 i (by omega)

/-- Cancellation of an additive constant modulo any positive `M : Nat`. -/
theorem mod_add_cancel {A B C M : Nat} (hM : 0 < M) (hAB : (A + C) % M = (B + C) % M) :
    A % M = B % M := by
  have h1 : A % M < M := Nat.mod_lt A hM
  have h2 : B % M < M := Nat.mod_lt B hM
  have hC : C % M < M := Nat.mod_lt C hM
  have h3 : (A % M + C % M) % M = (B % M + C % M) % M := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact hAB
  have hred : ∀ x, x < 2 * M → x % M = if x < M then x else x - M := by
    intro x hx
    by_cases hlt : x < M
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : M ≤ x := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  rw [hred (A % M + C % M) (by omega), hred (B % M + C % M) (by omega)] at h3
  split at h3 <;> split at h3 <;> omega

/-- Induction from a lower bound `k : Nat` upward (`k ≤ n`). -/
theorem le_ind {P : Nat → Prop} {k : Nat} (h0 : P k)
    (hs : ∀ m, k ≤ m → P m → P (m + 1)) : ∀ n, k ≤ n → P n := by
  intro n
  induction n with
  | zero =>
    intro h
    have hk0 : k = 0 := by omega
    subst hk0; exact h0
  | succ m ih =>
    intro h
    by_cases hkm : k ≤ m
    · exact hs m hkm (ih hkm)
    · have heq : m + 1 = k := by omega
      rw [heq]; exact h0

end MultiplicationMagic
