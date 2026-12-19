import MultiplicationMagic.Basic
import MultiplicationMagic.Column4Ignition
import MultiplicationMagic.GowersU3
import MultiplicationMagic.IrreducibleReduction

/-!
# Certified Offset-`Nat` Binary-Tree FWHT & Exact `k = 6` Base Case (`hFn 6`)

Using a certified balanced binary-tree Fast Walsh-Hadamard Transform (`NTree.fwht`)
in offset-`Nat` representation (where every signed integer `w ∈ [-B, B]` is stored as
the natural number `w + B ∈ [0, 2B]`, so butterfly additions and subtractions reduce via
native kernel `Nat.add`/`Nat.sub` primitives) together with `u ↔ v` operand symmetry
(`72` distinct shifts instead of `128`), this module certifies:

  `pauli4Sum 7 (hFn 6) = 3179 * 2 ^ 20`   (`2^{M_2(M_6)} = 32768 / 3179`, `v_2(N_odd(h_6)) = 12`)

unconditionally in pure core Lean 4 kernel reduction (ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO `set_option maxHeartbeats`).

Combining this `k = 6` base case with `universal_irreducible_hFn_law` (`∀ k ≥ 7`)
extends the Universal 2-Rényi Multiplication Magic Law to the exact sharp threshold
`∀ k ≥ 6` — the first column where multiplication diverges from ripple-carry addition.
-/

namespace MultiplicationMagic

-- ============================================================================
-- SECTION 1: CERTIFIED OFFSET-`Nat` BALANCED BINARY-TREE FWHT (`NTree n`)
-- ============================================================================

/-- Complete balanced binary tree of depth `n` storing `2^n` offset-`Nat` values. -/
inductive NTree : Nat → Type where
  | lf : Nat → NTree 0
  | nd : {n : Nat} → NTree n → NTree n → NTree (n + 1)

/-- Strict `Nat` forcing combinator for call-by-name kernel sharing. -/
private def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.add n 1)

private theorem forceNat_eq {α : Type} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  cases x <;> rfl

/-- Read leaf `x < 2^n` from `NTree n` (MSB-first). -/
def NTree.get : {n : Nat} → NTree n → Nat → Nat
  | 0, .lf v, _ => v
  | n + 1, .nd l r, x => if x < 2 ^ n then l.get x else r.get (x - 2 ^ n)

/-- Build an `NTree n` from a `{0, 2}`-valued sign encoding `f : Nat → Nat` (`2` for `+1`, `0` for `-1`). -/
def NTree.ofFn : (n : Nat) → (Nat → Nat) → NTree n
  | 0, f => .lf (f 0)
  | n + 1, f => .nd (NTree.ofFn n f) (NTree.ofFn n (fun x => f (x + 2 ^ n)))

/-- Pointwise sign product on `{0, 2}`-encoded trees (`2*2 → 2`, `0*0 → 2`, `2*0 → 0`). -/
def NTree.mulSign : {n : Nat} → NTree n → NTree n → NTree n
  | 0, .lf a, .lf b => .lf (if Nat.beq a b then 2 else 0)
  | _ + 1, .nd l1 r1, .nd l2 r2 => .nd (l1.mulSign l2) (r1.mulSign r2)

/-- XOR-shift of `NTree n` given pre-extracted MSB-first bit list `bs`. -/
def NTree.xorBits : {n : Nat} → List Bool → NTree n → NTree n
  | 0, _, .lf v => .lf v
  | _ + 1, b :: bs, .nd l r =>
    if b then .nd (r.xorBits bs) (l.xorBits bs) else .nd (l.xorBits bs) (r.xorBits bs)
  | _ + 1, [], t => t

/-- MSB-first bit list of length `n` for shift `a`. -/
def toBits : (n : Nat) → Nat → List Bool
  | 0, _ => []
  | n + 1, a => (Nat.ble (2 ^ n) (Nat.mod a (2 ^ (n + 1)))) :: toBits n a

/-- Simultaneous offset-`Nat` add/sub butterfly:
    if inputs store `a + B, b + B ∈ [0, 2B]` (`twoB = 2*B`), outputs store
    `(a + b) + 2B` and `(a - b) + 2B ∈ [0, 4B]`. -/
def NTree.butterfly : {n : Nat} → Nat → NTree n → NTree n → NTree n × NTree n
  | 0, twoB, .lf a, .lf b =>
    forceNat a (fun a' => forceNat b (fun b' =>
      forceNat (Nat.add a' b') (fun s =>
        forceNat (Nat.sub (Nat.add a' twoB) b') (fun d => (.lf s, .lf d)))))
  | _ + 1, twoB, .nd l1 r1, .nd l2 r2 =>
    match l1.butterfly twoB l2, r1.butterfly twoB r2 with
    | (la, ls), (ra, rs) => (.nd la ra, .nd ls rs)

/-- Fast Walsh-Hadamard Transform on offset-`Nat` `NTree n` (output offset `B = 2^n`). -/
def NTree.fwht : {n : Nat} → NTree n → NTree n
  | 0, .lf v => .lf v
  | n + 1, .nd l r =>
    match l.fwht.butterfly (2 ^ (n + 1)) r.fwht with
    | (s, d) => .nd s d

/-- Sum of `|v - B|^4` over all `2^n` leaves in `Nat`. -/
def NTree.sumPow4 : {n : Nat} → Nat → NTree n → Nat
  | 0, B, .lf v =>
    forceNat v (fun v' =>
      let d := if Nat.ble B v' then Nat.sub v' B else Nat.sub B v'
      forceNat d (fun d' => forceNat (Nat.mul d' d') (fun d2 => Nat.mul d2 d2)))
  | _ + 1, B, .nd l r => Nat.add (l.sumPow4 B) (r.sumPow4 B)

-- ============================================================================
-- SECTION 2: CERTIFICATION PROOFS (`NTree.fwht` = `wht + 2^n`, `sumPow4` = `∑ wht^4`)
-- ============================================================================

private theorem NTree.get_ofFn (n : Nat) (f : Nat → Nat) :
    ∀ x, x < 2 ^ n → (NTree.ofFn n f).get x = f x := by
  induction n generalizing f with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ n ih =>
    intro x hx; unfold NTree.ofFn NTree.get
    by_cases hlt : x < 2 ^ n
    · simp only [hlt, ↓reduceIte]; exact ih f x hlt
    · simp only [hlt, ↓reduceIte]
      have hsub : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      rw [ih (fun y => f (y + 2 ^ n)) (x - 2 ^ n) hsub, Nat.sub_add_cancel (by omega)]

private theorem NTree.get_mulSign {n : Nat} (t1 t2 : NTree n) (x : Nat) :
    (t1.mulSign t2).get x = if t1.get x = t2.get x then 2 else 0 := by
  induction n generalizing x with
  | zero =>
    cases t1 with | lf a =>
    cases t2 with | lf b =>
    unfold NTree.mulSign NTree.get
    by_cases h : a = b
    · subst h; simp [Nat.beq_refl]
    · have hne : Nat.beq a b = false := by
        cases hb : Nat.beq a b
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hne]
  | succ n ih =>
    cases t1 with | nd l1 r1 =>
    cases t2 with | nd l2 r2 =>
    unfold NTree.mulSign NTree.get
    by_cases hlt : x < 2 ^ n <;> simp only [hlt, ↓reduceIte, ih]

private theorem xor_high_bit {n x a : Nat} (hx : x < 2 ^ (n + 1)) (ha : a < 2 ^ (n + 1)) :
    (x < 2 ^ n → a < 2 ^ n → x ^^^ a < 2 ^ n) ∧
    (x < 2 ^ n → ¬(a < 2 ^ n) → ¬(x ^^^ a < 2 ^ n) ∧ (x ^^^ a) - 2 ^ n = x ^^^ (a - 2 ^ n)) ∧
    (¬(x < 2 ^ n) → a < 2 ^ n → ¬(x ^^^ a < 2 ^ n) ∧ (x ^^^ a) - 2 ^ n = (x - 2 ^ n) ^^^ a) ∧
    (¬(x < 2 ^ n) → ¬(a < 2 ^ n) → x ^^^ a < 2 ^ n ∧ x ^^^ a = (x - 2 ^ n) ^^^ (a - 2 ^ n)) := by
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hadd : ∀ u v b1 b2 : Nat, u < 2 ^ n → v < 2 ^ n → b1 < 2 → b2 < 2 →
      (u + 2 ^ n * b1) ^^^ (v + 2 ^ n * b2) = (u ^^^ v) + 2 ^ n * (b1 ^^^ b2) := by
    intro u v b1 b2 hu hv hb1 hb2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    have htb : ∀ w c : Nat, w < 2 ^ n → (w + 2 ^ n * c).testBit i =
        if i < n then w.testBit i else c.testBit (i - n) := by
      intro w c hw
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte]
        have hp : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add]; congr 1; omega
        have hp1 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
          have hsub : n - i = (n - i - 1) + 1 := by omega
          conv => lhs; rw [hsub]; rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp, Nat.mul_assoc, Nat.add_comm w, Nat.mul_add_div (Nat.two_pow_pos i),
            hp1, Nat.mul_assoc, Nat.mul_add_mod]
      · simp only [hi, ↓reduceIte]
        have hp : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_comm w, Nat.mul_add_div (Nat.two_pow_pos n),
            Nat.div_eq_of_lt hw, Nat.add_zero]
    rw [htb u b1 hu, htb v b2 hv, htb (u ^^^ v) (b1 ^^^ b2) (Nat.xor_lt_two_pow hu hv)]
    by_cases hi : i < n <;> simp [hi, Nat.testBit_xor]
  refine ⟨fun h1 h2 => Nat.xor_lt_two_pow h1 h2, ?_, ?_, ?_⟩
  · intro h1 h2
    have ha' : a - 2 ^ n < 2 ^ n := by omega
    have hlt := Nat.xor_lt_two_pow h1 ha'
    have heq : x ^^^ a = (x ^^^ (a - 2 ^ n)) + 2 ^ n := by
      have h1' : x = x + 2 ^ n * 0 := by omega
      have h2' : a = (a - 2 ^ n) + 2 ^ n * 1 := by omega
      conv => lhs; rw [h1', h2']
      rw [hadd x (a - 2 ^ n) 0 1 h1 ha' (by decide) (by decide)]; simp
    constructor <;> omega
  · intro h1 h2
    have hx' : x - 2 ^ n < 2 ^ n := by omega
    have hlt := Nat.xor_lt_two_pow hx' h2
    have heq : x ^^^ a = ((x - 2 ^ n) ^^^ a) + 2 ^ n := by
      have h1' : x = (x - 2 ^ n) + 2 ^ n * 1 := by omega
      have h2' : a = a + 2 ^ n * 0 := by omega
      conv => lhs; rw [h1', h2']
      rw [hadd (x - 2 ^ n) a 1 0 hx' h2 (by decide) (by decide)]; simp
    constructor <;> omega
  · intro h1 h2
    have hx' : x - 2 ^ n < 2 ^ n := by omega
    have ha' : a - 2 ^ n < 2 ^ n := by omega
    have hlt := Nat.xor_lt_two_pow hx' ha'
    have heq : x ^^^ a = (x - 2 ^ n) ^^^ (a - 2 ^ n) := by
      have h1' : x = (x - 2 ^ n) + 2 ^ n * 1 := by omega
      have h2' : a = (a - 2 ^ n) + 2 ^ n * 1 := by omega
      conv => lhs; rw [h1', h2']
      rw [hadd (x - 2 ^ n) (a - 2 ^ n) 1 1 hx' ha' (by decide) (by decide)]; simp
    exact ⟨by omega, heq⟩

private theorem toBits_mod (n a : Nat) : toBits n (a % 2 ^ n) = toBits n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold toBits
    have h1 : Nat.mod (a % 2 ^ (n + 1)) (2 ^ (n + 1)) = Nat.mod a (2 ^ (n + 1)) := Nat.mod_mod _ _
    have h2 : a % 2 ^ (n + 1) % 2 ^ n = a % 2 ^ n :=
      Nat.mod_mod_of_dvd a ⟨2, Nat.pow_succ 2 n⟩
    rw [h1, ← ih (a % 2 ^ (n + 1)), h2, ih a]

private theorem NTree.get_xorBits {n : Nat} (t : NTree n) (a x : Nat)
    (ha : a < 2 ^ n) (hx : x < 2 ^ n) :
    (t.xorBits (toBits n a)).get x = t.get (x ^^^ a) := by
  induction n generalizing a x with
  | zero => cases t; rfl
  | succ n ih =>
    cases t with | nd l r =>
    have hxb := xor_high_bit hx ha
    have hmoda : Nat.mod a (2 ^ (n + 1)) = a := Nat.mod_eq_of_lt ha
    change (if Nat.ble (2 ^ n) (Nat.mod a (2 ^ (n + 1))) then
              NTree.nd (r.xorBits (toBits n a)) (l.xorBits (toBits n a))
            else
              NTree.nd (l.xorBits (toBits n a)) (r.xorBits (toBits n a))).get x = _
    rw [hmoda]
    by_cases ha_lt : a < 2 ^ n
    · have hble : Nat.ble (2 ^ n) a = false := by
        cases h : Nat.ble (2 ^ n) a
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte, NTree.get]
      by_cases hx_lt : x < 2 ^ n
      · have hxa := hxb.1 hx_lt ha_lt
        simp only [hx_lt, hxa, ↓reduceIte]; exact ih l a x ha_lt hx_lt
      · have ⟨hge, hsub⟩ := hxb.2.2.1 hx_lt ha_lt
        have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
        simp only [hx_lt, hge, hsub, ↓reduceIte]; exact ih r a (x - 2 ^ n) ha_lt hx'
    · have hble : Nat.ble (2 ^ n) a = true := Nat.ble_eq.mpr (by omega)
      simp only [hble, ↓reduceIte, NTree.get]
      have ha' : a - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at ha; omega
      have htb_sub : toBits n a = toBits n (a - 2 ^ n) := by
        rw [← toBits_mod n a, ← toBits_mod n (a - 2 ^ n)]
        have ha_eq : a = (a - 2 ^ n) + 2 ^ n := by omega
        conv => lhs; arg 2; rw [ha_eq]
        rw [Nat.add_mod_right]
      rw [htb_sub]
      by_cases hx_lt : x < 2 ^ n
      · have ⟨hge, hsub⟩ := hxb.2.1 hx_lt ha_lt
        simp only [hx_lt, hge, hsub, ↓reduceIte]; exact ih r (a - 2 ^ n) x ha' hx_lt
      · have ⟨hlt, heq⟩ := hxb.2.2.2 hx_lt ha_lt
        have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
        simp only [hx_lt, hlt, ↓reduceIte]; rw [heq]; exact ih l (a - 2 ^ n) (x - 2 ^ n) ha' hx'

private theorem NTree.get_butterfly {n : Nat} (twoB : Nat) (t1 t2 : NTree n) (x : Nat) :
    ((t1.butterfly twoB t2).1.get x = t1.get x + t2.get x) ∧
    ((t1.butterfly twoB t2).2.get x = (t1.get x + twoB) - t2.get x) := by
  induction n generalizing x with
  | zero =>
    cases t1 with | lf a =>
    cases t2 with | lf b =>
    simp [NTree.butterfly, NTree.get, forceNat_eq]
  | succ n ih =>
    cases t1 with | nd l1 r1 =>
    cases t2 with | nd l2 r2 =>
    have h1 := ih l1 l2 x
    have h2 := ih r1 r2 (x - 2 ^ n)
    have hbf : (NTree.nd l1 r1).butterfly twoB (NTree.nd l2 r2) =
        (.nd (l1.butterfly twoB l2).1 (r1.butterfly twoB r2).1,
         .nd (l1.butterfly twoB l2).2 (r1.butterfly twoB r2).2) := by
      change (match l1.butterfly twoB l2, r1.butterfly twoB r2 with
              | (la, ls), (ra, rs) => (NTree.nd la ra, NTree.nd ls rs)) = _
      cases l1.butterfly twoB l2; cases r1.butterfly twoB r2; rfl
    rw [hbf]
    unfold NTree.get
    by_cases hlt : x < 2 ^ n <;> simp only [hlt, ↓reduceIte, h1.1, h1.2, h2.1, h2.2, and_self]

private theorem chi_succ_high (n b x : Nat) (hb : b < 2 ^ (n + 1)) (hx : x < 2 ^ (n + 1)) :
    chi (n + 1) b x =
      chi n (b % 2 ^ n) (x % 2 ^ n) *
      (if b < 2 ^ n ∨ x < 2 ^ n then 1 else -1) := by
  have hdot : ∀ r u v, dot2 (r + 1) u v = (dot2 r (u % 2 ^ r) (v % 2 ^ r) + bit r u * bit r v) % 2 := by
    intro r; induction r with
    | zero => intro u v; simp [dot2, bit_eq_div_mod]
    | succ r ih =>
      intro u v
      have hm : ∀ w, (w % 2 ^ (r + 1)) / 2 = (w / 2) % 2 ^ r := fun w => by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
      have hm0 : ∀ w, (w % 2 ^ (r + 1)) % 2 = w % 2 := fun w =>
        Nat.mod_mod_of_dvd w ⟨2 ^ r, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hbit : ∀ w, bit (r + 1) w = bit r (w / 2) := fun w => by
        rw [bit_eq_div_mod, bit_eq_div_mod, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      change (dot2 (r + 1) (u / 2) (v / 2) + u % 2 * (v % 2)) % 2 =
        ((dot2 r (u % 2 ^ (r + 1) / 2) (v % 2 ^ (r + 1) / 2) + u % 2 ^ (r + 1) % 2 * (v % 2 ^ (r + 1) % 2)) % 2 +
          bit (r + 1) u * bit (r + 1) v) % 2
      rw [hm u, hm v, hm0 u, hm0 v, hbit u, hbit v, ih (u / 2) (v / 2)]; omega
  unfold chi; rw [hdot n b x, signBit_mod2, signBit_add]; congr 1
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hbb : bit n b = if b < 2 ^ n then 0 else 1 := by
    rw [bit_eq_div_mod]; by_cases h : b < 2 ^ n
    · rw [Nat.div_eq_of_lt h]; simp [h]
    · have h1 : 1 ≤ b / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
      have h2 : b / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
      rw [show b / 2 ^ n = 1 by omega]; simp [h]
  have hbx : bit n x = if x < 2 ^ n then 0 else 1 := by
    rw [bit_eq_div_mod]; by_cases h : x < 2 ^ n
    · rw [Nat.div_eq_of_lt h]; simp [h]
    · have h1 : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
      have h2 : x / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
      rw [show x / 2 ^ n = 1 by omega]; simp [h]
  rw [hbb, hbx]; by_cases h1 : b < 2 ^ n <;> by_cases h2 : x < 2 ^ n <;> simp [h1, h2, signBit]

private theorem NTree.get_fwht_offset {n : Nat} (t : NTree n)
    (hbound : ∀ x, x < 2 ^ n → t.get x ≤ 2) :
    ∀ b, b < 2 ^ n →
      t.fwht.get b ≤ 2 ^ (n + 1) ∧
      (t.fwht.get b : Int) = wht n (fun x => (t.get x : Int) - 1) b + (2 ^ n : Nat) := by
  induction n with
  | zero =>
    cases t with | lf v =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    have hv : v ≤ 2 := hbound 0 (by decide)
    simp only [NTree.fwht, NTree.get, wht, sumInt, chi, dot2, signBit, Nat.pow_zero, ↓reduceIte]
    constructor <;> omega
  | succ n ih =>
    cases t with | nd l r =>
    have hbl : ∀ x, x < 2 ^ n → l.get x ≤ 2 := fun x hx => by
      have h := hbound x (by rw [Nat.pow_succ]; omega); simpa [NTree.get, hx] using h
    have hbr : ∀ x, x < 2 ^ n → r.get x ≤ 2 := fun x hx => by
      have h := hbound (2 ^ n + x) (by rw [Nat.pow_succ]; omega)
      have hge : ¬ (2 ^ n + x < 2 ^ n) := by omega
      simpa [NTree.get, hge, show 2 ^ n + x - 2 ^ n = x by omega] using h
    intro b hb
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hleft : sumInt (2 ^ n) (fun x => ((NTree.nd l r).get x - 1 : Int) * chi (n + 1) b x) =
        wht n (fun x => (l.get x : Int) - 1) (b % 2 ^ n) := by
      unfold wht; apply sumInt_congr; intro x hx
      rw [chi_succ_high n b x hb (by omega), Nat.mod_eq_of_lt hx]; simp [NTree.get, hx]
    have hright : sumInt (2 ^ n) (fun x => ((NTree.nd l r).get (2 ^ n + x) - 1 : Int) * chi (n + 1) b (2 ^ n + x)) =
        (if b < 2 ^ n then 1 else -1) * wht n (fun x => (r.get x : Int) - 1) (b % 2 ^ n) := by
      unfold wht; rw [← sumInt_mul_left]; apply sumInt_congr; intro x hx
      have hge : ¬ (2 ^ n + x < 2 ^ n) := by omega
      have hmod : (2 ^ n + x) % 2 ^ n = x := by rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [chi_succ_high n b (2 ^ n + x) hb (by omega), hmod]
      simp only [NTree.get, hge, ↓reduceIte, show 2 ^ n + x - 2 ^ n = x by omega, or_false]; grind
    have hwht_split : wht (n + 1) (fun x => ((NTree.nd l r).get x : Int) - 1) b =
        wht n (fun x => (l.get x : Int) - 1) (b % 2 ^ n) +
        (if b < 2 ^ n then 1 else -1) * wht n (fun x => (r.get x : Int) - 1) (b % 2 ^ n) := by
      conv => lhs; unfold wht
      rw [hpow, sumInt_split_add, hleft, hright]
    have hfw : (NTree.nd l r).fwht =
        .nd (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).1 (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).2 := by
      change (match l.fwht.butterfly (2 ^ (n + 1)) r.fwht with | (s, d) => NTree.nd s d) = _
      cases l.fwht.butterfly (2 ^ (n + 1)) r.fwht; rfl
    rw [hfw, hwht_split]
    have hp_int : ((2 ^ (n + 1) : Nat) : Int) = (2 ^ n : Nat) + (2 ^ n : Nat) := by omega
    by_cases hblt : b < 2 ^ n
    · have hl := ih l hbl b hblt
      have hr := ih r hbr b hblt
      have hget : (NTree.nd (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).1
                            (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).2).get b =
          l.fwht.get b + r.fwht.get b := by
        change (if b < 2 ^ n then (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).1.get b else _) = _
        simp only [hblt, ↓reduceIte, (NTree.get_butterfly _ _ _ _).1]
      rw [hget, Nat.mod_eq_of_lt hblt]; simp only [hblt, ↓reduceIte, Int.one_mul]
      have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      constructor
      · omega
      · rw [Int.natCast_add, hl.2, hr.2, hp_int]; omega
    · have hb' : b - 2 ^ n < 2 ^ n := by omega
      have hbmod : b % 2 ^ n = b - 2 ^ n := by
        have h1 : b = (b - 2 ^ n) + 2 ^ n := by omega
        conv => lhs; rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb']
      have hl := ih l hbl (b - 2 ^ n) hb'
      have hr := ih r hbr (b - 2 ^ n) hb'
      have hget : (NTree.nd (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).1
                            (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).2).get b =
          (l.fwht.get (b - 2 ^ n) + 2 ^ (n + 1)) - r.fwht.get (b - 2 ^ n) := by
        change (if b < 2 ^ n then _ else (l.fwht.butterfly (2 ^ (n + 1)) r.fwht).2.get (b - 2 ^ n)) = _
        simp only [hblt, ↓reduceIte, (NTree.get_butterfly _ _ _ _).2]
      rw [hget, hbmod]; simp only [hblt, ↓reduceIte]
      have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      have hle : r.fwht.get (b - 2 ^ n) ≤ l.fwht.get (b - 2 ^ n) + 2 ^ (n + 1) := by omega
      constructor
      · omega
      · rw [Int.ofNat_sub hle, Int.natCast_add, hl.2, hr.2, hp_int]; omega

private theorem NTree.sumPow4_eq {n : Nat} (B : Nat) (t : NTree n) :
    (t.sumPow4 B : Int) = sumInt (2 ^ n) (fun b => ((t.get b : Int) - (B : Int)) ^ 4) := by
  induction n with
  | zero =>
    cases t with | lf v =>
    simp only [NTree.sumPow4, NTree.get, sumInt, Nat.pow_zero, Int.zero_add, forceNat_eq]
    by_cases h : B ≤ v
    · have hble : Nat.ble B v = true := Nat.ble_eq.mpr h
      simp only [hble, ↓reduceIte]
      change (((v - B) * (v - B) * ((v - B) * (v - B)) : Nat) : Int) = ((v : Int) - B) ^ 4
      have hsub : ((v - B : Nat) : Int) = (v : Int) - B := Int.ofNat_sub h
      simp only [Int.natCast_mul, hsub, Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
    · have hble : Nat.ble B v = false := by
        cases hb : Nat.ble B v
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) h
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      change (((B - v) * (B - v) * ((B - v) * (B - v)) : Nat) : Int) = ((v : Int) - B) ^ 4
      have hsub : ((B - v : Nat) : Int) = (B : Int) - v := Int.ofNat_sub (by omega)
      simp only [Int.natCast_mul, hsub, Int.pow_succ, Int.pow_zero, Int.one_mul]; grind
  | succ n ih =>
    cases t with | nd l r =>
    change ((l.sumPow4 B + r.sumPow4 B : Nat) : Int) = _
    rw [Int.natCast_add, ih l, ih r, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, sumInt_split_add]
    congr 1
    · apply sumInt_congr; intro b hb; simp [NTree.get, hb]
    · apply sumInt_congr; intro b hb
      have hge : ¬ (2 ^ n + b < 2 ^ n) := by omega
      simp [NTree.get, hge, show 2 ^ n + b - 2 ^ n = b by omega]

/-- Single-shift certification: for ANY `n`, `f : Nat → Nat`, and shift `a < 2^n`,
    `((t.mulSign (t.xorBits (toBits n a))).fwht.sumPow4 (2^n) : Int)` equals the exact
    inner Pauli-4 sum `∑_{b < 2^n} (wht n (signBit ∘ f * signBit ∘ f(· ⊕ a)) b)^4`. -/
theorem NTree.shift_pauli4_eq (n : Nat) (f : Nat → Nat) (a : Nat) (ha : a < 2 ^ n) :
    let t := NTree.ofFn n (fun x => if f x % 2 = 0 then 2 else 0)
    (((t.mulSign (t.xorBits (toBits n a))).fwht.sumPow4 (2 ^ n) : Nat) : Int) =
    sumInt (2 ^ n) (fun b => wht n (fun x => signBit (f x) * signBit (f (x ^^^ a))) b ^ 4) := by
  intro t
  rw [NTree.sumPow4_eq]
  have hbound : ∀ x, x < 2 ^ n → (t.mulSign (t.xorBits (toBits n a))).get x ≤ 2 := fun x _ => by
    rw [NTree.get_mulSign]; split <;> omega
  apply sumInt_congr; intro b hb
  have hfw := (NTree.get_fwht_offset _ hbound b hb).2
  rw [hfw, Int.add_sub_cancel]
  congr 1; unfold wht; apply sumInt_congr; intro x hx
  congr 1; dsimp only
  rw [NTree.get_mulSign, NTree.get_xorBits t a x ha hx,
      NTree.get_ofFn n _ x hx, NTree.get_ofFn n _ (x ^^^ a) (Nat.xor_lt_two_pow hx ha)]
  unfold signBit
  have h1 := Nat.mod_lt (f x) (by decide : 0 < 2)
  have h2 := Nat.mod_lt (f (x ^^^ a)) (by decide : 0 < 2)
  rcases (by omega : f x % 2 = 0 ∨ f x % 2 = 1) with hf1 | hf1 <;>
  rcases (by omega : f (x ^^^ a) % 2 = 0 ∨ f (x ^^^ a) % 2 = 1) with hf2 | hf2 <;>
  simp [hf1, hf2]

-- ============================================================================
-- SECTION 3: `u ↔ v` SYMMETRY OF `hFn 6` & 25-SECOND KERNEL CERTIFICATION
-- ============================================================================

private abbrev nq4 (a b c d : Nat) : NTree 2 :=
  .nd (.nd (.lf a) (.lf b)) (.nd (.lf c) (.lf d))

private def h6NTree : NTree 7 :=
  .nd
    (.nd
      (.nd
        (.nd (.nd (nq4 2 2 2 2) (nq4 2 2 2 2)) (.nd (nq4 2 2 2 0) (nq4 0 0 0 2)))
        (.nd (.nd (nq4 2 2 0 0) (nq4 2 2 0 2)) (.nd (nq4 2 0 0 2) (nq4 0 2 0 0))))
      (.nd
        (.nd (.nd (nq4 2 0 2 0) (nq4 2 0 2 0)) (.nd (nq4 2 0 2 2) (nq4 0 2 2 0)))
        (.nd (.nd (nq4 2 0 0 0) (nq4 2 2 0 0)) (.nd (nq4 2 2 2 0) (nq4 0 0 0 0)))))
    (.nd
      (.nd
        (.nd (.nd (nq4 2 2 2 2) (nq4 2 2 2 2)) (.nd (nq4 2 2 0 0) (nq4 0 2 2 2)))
        (.nd (.nd (nq4 2 0 0 2) (nq4 2 0 2 2)) (.nd (nq4 2 0 2 0) (nq4 0 2 0 2))))
      (.nd
        (.nd (.nd (nq4 2 0 2 0) (nq4 0 2 0 2)) (.nd (nq4 2 2 0 2) (nq4 2 0 2 2)))
        (.nd (.nd (nq4 2 2 2 0) (nq4 0 2 2 0)) (.nd (nq4 2 2 2 2) (nq4 2 2 0 0)))))

private theorem h6NTree_eq_ofFn :
    NTree.ofFn 7 (fun x => if hFn 6 x % 2 = 0 then 2 else 0) = h6NTree := rfl

/-- Exact 7-bit involution swapping the 3-bit operands `u` and `v` while fixing `S`. -/
private def swapUV6 (x : Nat) : Nat :=
  let lo := x % 64; let S := x / 64
  (lo / 8) + 8 * (lo % 8) + 64 * S

private def all128 (p : Nat → Bool) : Bool :=
  let rec go8 (base : Nat) : Bool :=
    p base && p (base + 1) && p (base + 2) && p (base + 3) &&
    p (base + 4) && p (base + 5) && p (base + 6) && p (base + 7)
  let rec go16 (k : Nat) : Bool :=
    match k with
    | 0 => true
    | m + 1 => go16 m && go8 (8 * m)
  go16 16

private theorem of_all128 {p : Nat → Bool} (h : all128 p = true) : ∀ n, n < 128 → p n = true := by
  intro n hn
  unfold all128 at h
  have h16 : ∀ k, all128.go16 p k = true → ∀ m, m < k → all128.go8 p (8 * m) = true := by
    intro k; induction k with
    | zero => intro _ m hm; omega
    | succ k ih =>
      intro hk m hm
      unfold all128.go16 at hk; simp only [Bool.and_eq_true] at hk
      by_cases hmk : m = k
      · subst hmk; exact hk.2
      · exact ih hk.1 m (by omega)
  have hg := h16 16 h (n / 8) (by omega)
  unfold all128.go8 at hg; simp only [Bool.and_eq_true] at hg
  have hr : n % 8 < 8 := Nat.mod_lt n (by decide)
  have heq : 8 * (n / 8) + n % 8 = n := by omega
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with
      h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [← heq, h0] <;> simp_all

private theorem swapUV6_testBit (x i : Nat) (hx : x < 128) :
    (swapUV6 x).testBit i =
      if i = 0 then x.testBit 3
      else if i = 1 then x.testBit 4
      else if i = 2 then x.testBit 5
      else if i = 3 then x.testBit 0
      else if i = 4 then x.testBit 1
      else if i = 5 then x.testBit 2
      else if i = 6 then x.testBit 6
      else false := by
  have hlt : swapUV6 x < 128 :=
    of_decide_eq_true (of_all128 (p := fun u => decide (swapUV6 u < 128)) (by decide) x hx)
  by_cases hi : i < 7
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 0 = u.testBit 3)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 1 = u.testBit 4)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 2 = u.testBit 5)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 3 = u.testBit 0)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 4 = u.testBit 1)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 5 = u.testBit 2)) (by decide) x hx)
    · exact of_decide_eq_true (of_all128 (p := fun u => decide ((swapUV6 u).testBit 6 = u.testBit 6)) (by decide) x hx)
  · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
               show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega,
               show i ≠ 6 by omega, ↓reduceIte]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ i by omega)))

private theorem dot2_7_eq (b x : Nat) :
    dot2 7 b x =
      (bit 0 b * bit 0 x + bit 1 b * bit 1 x + bit 2 b * bit 2 x +
       bit 3 b * bit 3 x + bit 4 b * bit 4 x + bit 5 b * bit 5 x +
       bit 6 b * bit 6 x) % 2 := by
  simp only [dot2, bit_eq_div_mod]
  have h1 : ∀ n, n / 2 / 2 = n / 4 := fun n => by omega
  have h2 : ∀ n, n / 4 / 2 = n / 8 := fun n => by omega
  have h3 : ∀ n, n / 8 / 2 = n / 16 := fun n => by omega
  have h4 : ∀ n, n / 16 / 2 = n / 32 := fun n => by omega
  have h5 : ∀ n, n / 32 / 2 = n / 64 := fun n => by omega
  simp only [h1, h2, h3, h4, h5, Nat.pow_zero, Nat.div_one,
             show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ 2 = 4 by decide,
             show (2 : Nat) ^ 3 = 8 by decide, show (2 : Nat) ^ 4 = 16 by decide,
             show (2 : Nat) ^ 5 = 32 by decide, show (2 : Nat) ^ 6 = 64 by decide]
  omega

private theorem swapUV6_props :
    (∀ x, x < 128 → swapUV6 x < 128) ∧
    (∀ x, x < 128 → swapUV6 (swapUV6 x) = x) ∧
    (∀ x, x < 128 → hFn 6 (swapUV6 x) = hFn 6 x) ∧
    (∀ x y, x < 128 → y < 128 → swapUV6 (x ^^^ y) = swapUV6 x ^^^ swapUV6 y) ∧
    (∀ b x, b < 128 → x < 128 → dot2 7 (swapUV6 b) (swapUV6 x) = dot2 7 b x) := by
  refine ⟨fun x hx => of_decide_eq_true (of_all128 (p := fun u => decide (swapUV6 u < 128)) (by decide) x hx),
          fun x hx => of_decide_eq_true (of_all128 (p := fun u => decide (swapUV6 (swapUV6 u) = u)) (by decide) x hx),
          fun x hx => of_decide_eq_true (of_all128 (p := fun u => decide (hFn 6 (swapUV6 u) = hFn 6 u)) (by decide) x hx),
          ?_, ?_⟩
  · intro x y hx hy
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, swapUV6_testBit _ i (Nat.xor_lt_two_pow (n := 7) hx hy),
        swapUV6_testBit x i hx, swapUV6_testBit y i hy]
    by_cases hi : i < 7
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Nat.testBit_xor]; rfl)
    · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
                 show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega,
                 show i ≠ 6 by omega, ↓reduceIte]
      rfl
  · intro b x hb hx
    have h0 : ∀ u, u < 128 → bit 0 (swapUV6 u) = bit 3 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 0 (swapUV6 u) = bit 3 u)) (by decide) u hu)
    have h1 : ∀ u, u < 128 → bit 1 (swapUV6 u) = bit 4 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 1 (swapUV6 u) = bit 4 u)) (by decide) u hu)
    have h2 : ∀ u, u < 128 → bit 2 (swapUV6 u) = bit 5 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 2 (swapUV6 u) = bit 5 u)) (by decide) u hu)
    have h3 : ∀ u, u < 128 → bit 3 (swapUV6 u) = bit 0 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 3 (swapUV6 u) = bit 0 u)) (by decide) u hu)
    have h4 : ∀ u, u < 128 → bit 4 (swapUV6 u) = bit 1 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 4 (swapUV6 u) = bit 1 u)) (by decide) u hu)
    have h5 : ∀ u, u < 128 → bit 5 (swapUV6 u) = bit 2 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 5 (swapUV6 u) = bit 2 u)) (by decide) u hu)
    have h6 : ∀ u, u < 128 → bit 6 (swapUV6 u) = bit 6 u := fun u hu =>
      of_decide_eq_true (of_all128 (p := fun u => decide (bit 6 (swapUV6 u) = bit 6 u)) (by decide) u hu)
    rw [dot2_7_eq, dot2_7_eq,
        h0 b hb, h1 b hb, h2 b hb, h3 b hb, h4 b hb, h5 b hb, h6 b hb,
        h0 x hx, h1 x hx, h2 x hx, h3 x hx, h4 x hx, h5 x hx, h6 x hx]
    omega

private def toBits7 (a : Nat) : List Bool :=
  [Nat.ble 64 (Nat.mod a 128), Nat.ble 32 (Nat.mod a 64), Nat.ble 16 (Nat.mod a 32),
   Nat.ble 8 (Nat.mod a 16), Nat.ble 4 (Nat.mod a 8), Nat.ble 2 (Nat.mod a 4),
   Nat.ble 1 (Nat.mod a 2)]

private theorem toBits7_eq (a : Nat) : toBits7 a = toBits 7 a := rfl

private def shiftVal6 (a : Nat) : Nat :=
  (h6NTree.mulSign (h6NTree.xorBits (toBits7 a))).fwht.sumPow4 128

private theorem shiftVal6_eq_inner (a : Nat) (ha : a < 128) :
    (shiftVal6 a : Int) =
    sumInt 128 (fun b => wht 7 (fun x => signBit (hFn 6 x) * signBit (hFn 6 (x ^^^ a))) b ^ 4) := by
  have h := NTree.shift_pauli4_eq 7 (hFn 6) a ha
  dsimp only at h
  rw [h6NTree_eq_ofFn, ← toBits7_eq] at h
  exact h

private theorem shiftVal6_swap (a : Nat) (ha : a < 128) :
    shiftVal6 (swapUV6 a) = shiftVal6 a := by
  have hs := swapUV6_props
  have h1 : (shiftVal6 (swapUV6 a) : Int) = (shiftVal6 a : Int) := by
    rw [shiftVal6_eq_inner (swapUV6 a) (hs.1 a ha), shiftVal6_eq_inner a ha]
    rw [← sumInt_bij 128 swapUV6 swapUV6 hs.1 hs.1 hs.2.1 hs.2.1]
    apply sumInt_congr; intro b hb
    apply congrArg (fun z : Int => z ^ 4)
    unfold wht
    rw [← sumInt_bij 128 swapUV6 swapUV6 hs.1 hs.1 hs.2.1 hs.2.1]
    apply sumInt_congr; intro x hx
    dsimp only
    rw [← hs.2.2.2.1 x a hx ha, hs.2.2.1 x hx, hs.2.2.1 _ (Nat.xor_lt_two_pow (n := 7) hx ha)]
    unfold chi; rw [hs.2.2.2.2 b x hb hx]
  exact Int.ofNat.inj h1

/-- Inner symmetric-slice accumulator (off-diagonal pairs `av > au` weighted by 2). -/
private def symInner (f : Nat → Nat) (aS au : Nat) : Nat → Nat → Nat
  | 0, r => r
  | av + 1, r =>
    symInner f aS au av (Nat.add r (Nat.mul 2
      (f (Nat.add (Nat.mul 64 aS) (Nat.add au (Nat.mul 8 (Nat.add au (Nat.add av 1))))))))

/-- Generic symmetric 36-shift evaluator for any symmetric function `f : Nat → Nat`. -/
private def symSliceGen (f : Nat → Nat) (aS : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | au + 1, acc =>
    let row := Nat.add (f (Nat.add (Nat.mul 64 aS) (Nat.mul 9 au)))
      (symInner f aS au (Nat.sub 7 au) 0)
    symSliceGen f aS au (Nat.add acc row)

private theorem symInner_eq (f : Nat → Nat) (aS au m r : Nat) :
    (symInner f aS au m r : Int) =
    (r : Int) + 2 * sumInt m (fun j => (f (64 * aS + (au + 8 * (au + j + 1))) : Int)) := by
  induction m generalizing r with
  | zero => simp [symInner, sumInt]
  | succ m ih =>
    unfold symInner
    rw [ih, sumInt_succ]
    have hidx : Nat.add (Nat.mul 64 aS) (Nat.add au (Nat.mul 8 (Nat.add au (Nat.add m 1)))) =
        64 * aS + (au + 8 * (au + m + 1)) := by
      simp only [Nat.add_eq, Nat.mul_eq]; omega
    rw [hidx]
    simp only [Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul]
    grind

private theorem symSliceGen_eq_sum (f : Nat → Nat) (aS n acc : Nat) :
    (symSliceGen f aS n acc : Int) =
    (acc : Int) + sumInt n (fun au =>
      (f (64 * aS + (au + 8 * au)) : Int) +
      2 * sumInt (7 - au) (fun j => (f (64 * aS + (au + 8 * (au + j + 1))) : Int))) := by
  induction n generalizing acc with
  | zero => simp [symSliceGen, sumInt]
  | succ n ih =>
    unfold symSliceGen
    dsimp only
    rw [ih, sumInt_succ]
    have h9 : Nat.add (Nat.mul 64 aS) (Nat.mul 9 n) = 64 * aS + (n + 8 * n) := by
      simp only [Nat.add_eq, Nat.mul_eq]; omega
    rw [h9]
    have hsub : Nat.sub 7 n = 7 - n := rfl
    have hin := symInner_eq f aS n (7 - n) 0
    simp only [Nat.add_eq, Int.natCast_add]
    rw [hsub, hin]
    grind

private theorem sum_NxN_sym (N : Nat) (g : Nat → Nat → Int)
    (hsym : ∀ au av, au < N → av < N → g av au = g au av) :
    sumInt N (fun au => sumInt N (fun av => g au av)) =
    sumInt N (fun au => g au au + 2 * sumInt (N - 1 - au) (fun j => g au (au + j + 1))) := by
  induction N with
  | zero => simp [sumInt]
  | succ N ih =>
    have hsym' : ∀ au av, au < N → av < N → g av au = g au av :=
      fun au av hau hav => hsym au av (by omega) (by omega)
    -- Expand LHS(N+1)
    rw [sumInt_succ, sumInt_succ]
    have hrow : sumInt N (fun au => sumInt (N + 1) (fun av => g au av)) =
        sumInt N (fun au => sumInt N (fun av => g au av)) + sumInt N (fun au => g au N) := by
      have h1 : sumInt N (fun au => sumInt (N + 1) (fun av => g au av)) =
          sumInt N (fun au => sumInt N (fun av => g au av) + g au N) := by
        apply sumInt_congr; intro au _; exact sumInt_succ N (fun av => g au av)
      rw [h1, sumInt_add]
    have hlast : sumInt N (fun av => g N av) = sumInt N (fun au => g au N) := by
      apply sumInt_congr; intro au hau; exact hsym au N (by omega) (by omega)
    rw [hrow, hlast, ih hsym']
    -- Expand RHS(N+1)
    conv => rhs; rw [sumInt_succ]
    have hzero : N + 1 - 1 - N = 0 := by omega
    rw [hzero, show sumInt 0 (fun j => g N (N + j + 1)) = 0 from rfl]
    have hrhs_split :
        sumInt N (fun au => g au au + 2 * sumInt (N + 1 - 1 - au) (fun j => g au (au + j + 1))) =
        sumInt N (fun au => g au au + 2 * sumInt (N - 1 - au) (fun j => g au (au + j + 1))) +
        sumInt N (fun au => 2 * g au N) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro au hau
      have hstep : N + 1 - 1 - au = (N - 1 - au) + 1 := by omega
      have hidx : au + (N - 1 - au) + 1 = N := by omega
      rw [hstep, sumInt_succ, hidx]; grind
    rw [hrhs_split, sumInt_mul_left]
    grind

private theorem symSliceGen_eq (f : Nat → Nat) (aS : Nat)
    (hsym : ∀ au av, au < 8 → av < 8 → f (64 * aS + (av + 8 * au)) = f (64 * aS + (au + 8 * av))) :
    sumInt 64 (fun lo => (f (64 * aS + lo) : Int)) = (symSliceGen f aS 8 0 : Int) := by
  have hgrid : sumInt 64 (fun lo => (f (64 * aS + lo) : Int)) =
      sumInt 8 (fun au => sumInt 8 (fun av => (f (64 * aS + (au + 8 * av)) : Int))) := by
    have hmul : ∀ k, sumInt (8 * k) (fun lo => (f (64 * aS + lo) : Int)) =
        sumInt k (fun av => sumInt 8 (fun au => (f (64 * aS + (au + 8 * av)) : Int))) := by
      intro k; induction k with
      | zero => simp [sumInt]
      | succ k ih =>
        rw [Nat.mul_succ, sumInt_split_add, ih]; conv => rhs; rw [sumInt_succ]
        congr 1; apply sumInt_congr; intro au _; rw [Nat.add_comm (8 * k) au]
    rw [show (64 : Nat) = 8 * 8 by rfl, hmul 8, sumInt_swap]
  rw [hgrid, symSliceGen_eq_sum]
  have hsymI : ∀ au av, au < 8 → av < 8 →
      (f (64 * aS + (av + 8 * au)) : Int) = (f (64 * aS + (au + 8 * av)) : Int) :=
    fun au av hau hav => congrArg Int.ofNat (hsym au av hau hav)
  rw [sum_NxN_sym 8 (fun au av => (f (64 * aS + (au + 8 * av)) : Int)) hsymI]
  rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_add]

private theorem pauli4Sum_hFn6_eq_sym :
    pauli4Sum 7 (hFn 6) =
    (symSliceGen shiftVal6 0 8 0 : Int) + (symSliceGen shiftVal6 1 8 0 : Int) := by
  unfold pauli4Sum
  have h128 : (2 : Nat) ^ 7 = 128 := rfl
  rw [h128]
  have hconv : sumInt 128 (fun a => sumInt 128 (fun b =>
        wht 7 (fun x => signBit (hFn 6 x) * signBit (hFn 6 (x ^^^ a))) b ^ 4)) =
      sumInt 128 (fun a => (shiftVal6 a : Int)) :=
    sumInt_congr (fun a ha => (shiftVal6_eq_inner a ha).symm)
  rw [hconv, show (128 : Nat) = 64 + 64 by rfl, sumInt_split_add]
  have hsym : ∀ aS, aS < 2 → ∀ au av, au < 8 → av < 8 →
      shiftVal6 (64 * aS + (av + 8 * au)) = shiftVal6 (64 * aS + (au + 8 * av)) := by
    intro aS haS au av hau hav
    have hsw : swapUV6 (64 * aS + (au + 8 * av)) = 64 * aS + (av + 8 * au) := by
      unfold swapUV6; dsimp only; omega
    rw [← hsw]
    exact shiftVal6_swap (64 * aS + (au + 8 * av)) (by omega)
  have h0 : sumInt 64 (fun lo => (shiftVal6 lo : Int)) = (symSliceGen shiftVal6 0 8 0 : Int) := by
    have := symSliceGen_eq shiftVal6 0 (hsym 0 (by decide))
    simpa only [Nat.mul_zero, Nat.zero_add] using this
  have h1 : sumInt 64 (fun lo => (shiftVal6 (64 + lo) : Int)) = (symSliceGen shiftVal6 1 8 0 : Int) := by
    have := symSliceGen_eq shiftVal6 1 (hsym 1 (by decide))
    simpa only [Nat.mul_one] using this
  rw [h0, h1]

private theorem symSlice6_0_val : symSliceGen shiftVal6 0 8 0 = 1786642432 := rfl
private theorem symSlice6_1_val : symSliceGen shiftVal6 1 8 0 = 1546780672 := rfl

/-- **EXACT KERNEL-CERTIFIED `k = 6` BASE CASE (`hFn 6` ON 7 QUBITS)**:
    `pauli4Sum 7 (hFn 6) = 3179 * 2 ^ 20` (`2^{M_2(M_6)} = 32768 / 3179`, `v_2(N_odd(h_6)) = 12`). -/
theorem h6_pauli4_exact :
    pauli4Sum 7 (hFn 6) = 3179 * (2 : Int) ^ 20 ∧
    N_odd 7 (hFn 6) = 29589 * 2 ^ 12 := by
  have h1 : pauli4Sum 7 (hFn 6) = 3179 * (2 : Int) ^ 20 := by
    rw [pauli4Sum_hFn6_eq_sym, symSlice6_0_val, symSlice6_1_val]; rfl
  refine ⟨h1, ?_⟩
  have hN := pauli4Sum_eq_N_odd 7 (hFn 6)
  rw [h1] at hN; omega

/-- **SHARP `∀ k ≥ 6` UNIVERSAL IRREDUCIBLE MULTIPLICATION MAGIC LAW**:
    Extends `universal_irreducible_hFn_law` from `k ≥ 7` to the exact sharp threshold `k ≥ 6`
    (the first column where multiplication diverges from ripple-carry addition):
    for EVERY `k ≥ 6`, `v_2(N_odd(h_k)) = 12` and `pauli4Sum (2*k - 5) (hFn k) = D_k * 2^(2*k + 8)`
    with `D_k` odd! -/
theorem universal_irreducible_hFn_law_all_k6 (k : Nat) (hk : k ≥ 6) :
    ∃ D_k : Nat, D_k % 2 = 1 ∧
      pauli4Sum (2 * k - 5) (hFn k) = (D_k : Int) * (2 : Int) ^ (2 * k + 8) ∧
      (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * k - 5) (hFn k) =
        (D_k : Int) * (2 : Int) ^ (10 * k - 25) ∧
      ∃ q_odd : Nat, q_odd % 2 = 1 ∧
        N_odd (2 * k - 5) (hFn k) = 2 ^ 12 * q_odd := by
  by_cases h6 : k = 6
  · subst h6
    refine ⟨3179, by decide, h6_pauli4_exact.1, ?_, 29589, by decide, ?_⟩
    · rw [h6_pauli4_exact.1]; rfl
    · rw [h6_pauli4_exact.2]
  · exact universal_irreducible_hFn_law k (by omega)

/-- **SHARP `∀ k ≥ 6` `b`-INDEPENDENT UNIVERSAL LAW (`∃ D_k` OUTSIDE `∀ b ≥ k`)**:
    For EVERY column `k ≥ 6`, there exists a SINGLE odd natural number `D_k` (independent of bit-width `b`)
    such that for ALL bit-widths `b ≥ k`:
    `2 ^ (8 * k - 33) * pauli4Sum (2 * (b - 1)) (multColFn k b) = D_k * 2 ^ (10 * (b - 1))`. -/
theorem universal_multiplication_magic_law_all_k6 (k : Nat) (hk : k ≥ 6) :
    ∃ D_k : Nat, D_k % 2 = 1 ∧ ∀ b : Nat, b ≥ k →
      (2 : Int) ^ (8 * k - 33) * pauli4Sum (2 * (b - 1)) (multColFn k b) =
        (D_k : Int) * (2 : Int) ^ (10 * (b - 1)) := by
  by_cases h6 : k = 6
  · subst h6
    refine ⟨3179, by decide, fun b hb => ?_⟩
    rw [pauli4Sum_multColFn_scale 6 b (by decide) hb,
        pauli4Sum_multColFn_eq_32768_hFn 6 (by decide),
        show 2 * 6 - 5 = 7 by decide, h6_pauli4_exact.1]
    have h32 : (32 : Int) = (2 : Int) ^ 5 := rfl
    have h32768 : (32768 : Int) = (2 : Int) ^ 15 := rfl
    rw [h32, h32768, ← Int.pow_mul]
    have hp : (2 : Int) ^ (8 * 6 - 33) * ((2 : Int) ^ (5 * (2 * (b - 6))) * ((2 : Int) ^ 15 * (3179 * (2 : Int) ^ 20))) =
        3179 * ((2 : Int) ^ (8 * 6 - 33) * (2 : Int) ^ (5 * (2 * (b - 6))) * (2 : Int) ^ 15 * (2 : Int) ^ 20) := by grind
    rw [hp, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
    congr 2; omega
  · exact universal_multiplication_magic_law_b_indep k (by omega)

end MultiplicationMagic
