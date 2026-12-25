import Y64.Scheme
import Y64.Reflection

/-! # Connection to the two coordinate shortenings

The scheme and separation arguments are independent of this module.
Here we verify the literal masks against a second definition of the
words. All arithmetic below is on explicit binary polynomial encodings.
No field-theoretic properties of this implementation are needed. -/
namespace Y64.Origin

inductive Mark where
  | high -- coordinate 32
  | low  -- coordinate 1
  deriving DecidableEq

def Mark.index : Mark → ℕ
  | .high => 32
  | .low => 1

def Mark.code : Mark → ℕ
  | .high => Data.marked32
  | .low => Data.marked1

/-- Multiplication by X, reducing the coefficient of X^5 using X^5 + X² + 1. -/
def twice (a : ℕ) : ℕ := Nat.xor (Nat.shiftLeft a 1) (if a.testBit 4 then 37 else 0)

def piece (a b i : ℕ) : ℕ := if b.testBit i then a else 0

/-- Shift and add in the five-bit polynomial representation. -/
def mul (a b : ℕ) : ℕ :=
  let a1 := twice a
  let a2 := twice a1
  let a3 := twice a2
  let a4 := twice a3
  Nat.xor (Nat.xor (Nat.xor (Nat.xor (piece a b 0) (piece a1 b 1))
    (piece a2 b 2)) (piece a3 b 3)) (piece a4 b 4)

set_option maxHeartbeats 4000000 in
theorem mul_bound : ∀ a b : W, mul a.val b.val < 32 := by decide +kernel

def sq (z : ℕ) := mul z z

/-- Sum of the five Frobenius conjugates. -/
def trace (z : ℕ) :=
  let b := sq z
  let c := sq b
  let d := sq c
  z ^^^ b ^^^ c ^^^ d ^^^ sq d

/-- Second elementary symmetric function of the same five conjugates. -/
def e2 (z : ℕ) :=
  let b := sq z
  let c := sq b
  let d := sq c
  let e := sq d
  mul z b ^^^ mul z c ^^^ mul z d ^^^ mul z e ^^^
  mul b c ^^^ mul b d ^^^ mul b e ^^^ mul c d ^^^ mul c e ^^^ mul d e

def trBit (z : ℕ) := Nat.testBit 0x55aa55aa z
def eBit (z : ℕ) := Nat.testBit 0xf3fccfc0 z

set_option maxHeartbeats 4000000 in
theorem conjugates :
    ∀ z : W, trace z.val = (trBit z.val).toNat ∧ e2 z.val = (eBit z.val).toNat := by
  decide +kernel

/-- Original quadratic representative at position v in 0,...,63. -/
def Q (t : W) (v : ℕ) : Bool :=
  let z := mul t.val (v % 32)
  (e2 z == 1) ^^ (v.testBit 5 && (trace z == 1))

private def fastQ (t : W) (v : ℕ) : Bool :=
  let z := mul t.val (v % 32)
  eBit z ^^ (v.testBit 5 && trBit z)

private theorem fastQ_eq (t : W) (v : ℕ) : fastQ t v = Q t v := by
  let b : W := ⟨v % 32, Nat.mod_lt _ (by decide)⟩
  let z : W := ⟨mul t.val b.val, mul_bound t b⟩
  have ht : trace (mul t.val (v % 32)) = (trBit (mul t.val (v % 32))).toNat :=
    (conjugates z).1
  have he : e2 (mul t.val (v % 32)) = (eBit (mul t.val (v % 32))).toNat :=
    (conjugates z).2
  have rule (u : Bool) : (u.toNat == 1) = u := by cases u <;> decide
  simp only [Q, fastQ, ht, he, rule]

/-- Coordinates are (c,x) in the direct sum of the marked line and its complement. -/
def pos (m : Mark) (c : Bool) (x : W) : ℕ :=
  (match m with | .high => x.val | .low => 2 * x.val) ^^^ (if c then m.index else 0)

def inversePos (m : Mark) (v : ℕ) : Bool × W :=
  match m with
  | .high => (v.testBit 5, ⟨v % 32, Nat.mod_lt _ (by decide)⟩)
  | .low => (v.testBit 0, ⟨(v / 2) % 32, Nat.mod_lt _ (by decide)⟩)

theorem coordinates (m : Mark) :
    (∀ (c : Bool) (x : W), pos m c x < 64 ∧ inversePos m (pos m c x) = (c,x)) ∧
    (∀ v : Fin 64, pos m (inversePos m v).1 (inversePos m v).2 = v.val) ∧
    pos m false 0 = 0 ∧ pos m true 0 = m.index := by
  cases m <;> decide +kernel

private def lookup (n : ℕ) (t : W) : W :=
  ⟨(n >>> (5*t.val)) % 32, Nat.mod_lt _ (by decide)⟩

/-- The index t of a fibre is the polar form evaluated along the mark.
param returns the corresponding field parameter. -/
def param : Mark → W → W
  | .high => lookup 0xd34749915d66ea22cb8b8991fc3c363c3c9766e0
  | .low => lookup 0xf15519a0fc1e2ec75741818546efe9cbd7d24ac0

def fibreOf : Mark → W → W
  | .high => lookup 0x61711b7c4b0a2bcdc9e650fd78648d3ba7aed120
  | .low => lookup 0x4fc98544f6a864cd8b8f34d742f51acbbc3bb600

theorem permutes (m : Mark) :
    ∀ t : W, param m (fibreOf m t) = t ∧ fibreOf m (param m t) = t := by
  cases m <;> decide +kernel

def binaryDot (u x : W) : Bool :=
  let z := u.val &&& x.val
  z.testBit 0 ^^ z.testBit 1 ^^ z.testBit 2 ^^ z.testBit 3 ^^ z.testBit 4

set_option maxHeartbeats 2000000 in
theorem dot_exact : ∀ u x : W, dot u x = binaryDot u x := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem base (m : Mark) : ∀ (t : W) (c : Bool) (x : W),
    ((slice m.code t).testBit x.val ^^ (c && dot t x)) =
    (fastQ (param m t) (pos m c x) ^^ (c && fastQ (param m t) m.index)) := by
  cases m <;> decide +kernel

/-- The 1,024 words are exactly the two-coordinate construction in
the stated coordinate order. The affine correction fixes the marked bit. -/
theorem word_formula (m : Mark) (t u : W) (c : Bool) (x : W) :
    word m.code (t,u) c x =
      ((Q (param m t) (pos m c x) ^^ (c && Q (param m t) m.index)) ^^ binaryDot u x) := by
  have h := base m t c x
  simp only [fastQ_eq] at h
  rw [← h, ← dot_exact]
  simp only [word, Bool.xor_assoc]
  rw [Bool.xor_comm (dot u x)]

theorem fixed_zero (m : Mark) (p : Point) (c : Bool) : word m.code p c 0 = false := by
  have hg : Valid m.code := by
    cases m
    · exact Certificate.validA
    · exact Certificate.validB
  simp [word, hg.origin]

theorem polar_index (m : Mark) (r x : W) :
    dot (fibreOf m r) x =
    (Q r (pos m false x) ^^ Q r (pos m true x) ^^ Q r m.index) := by
  have h₀ := base m (fibreOf m r) false x
  have h₁ := base m (fibreOf m r) true x
  simp only [fastQ_eq, (permutes m r).1, Bool.false_and, Bool.true_and,
    Bool.xor_false] at h₀ h₁
  rw [h₀] at h₁
  have cancel : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → b = (a ^^ c ^^ d) := by
    decide +kernel
  exact cancel _ _ _ _ h₁

/-- Deleting the two common zero coordinates preserves every distance. -/
def shortened (m : Mark) (p q : Point) : ℕ :=
  (Finset.univ.filter fun z : Bool × W =>
    z.2 ≠ 0 ∧ word m.code p z.1 z.2 ≠ word m.code q z.1 z.2).card

theorem shortened_eq (m : Mark) (p q : Point) :
    shortened m p q = hamming m.code p q := by
  unfold shortened hamming
  congr 1
  apply Finset.filter_congr
  intro z _
  by_cases h : z.2 = 0
  · simp [h, fixed_zero]
  · simp [h]

/-- On the 62 retained coordinates, labels and distances determine each other. -/
theorem distance_rule (m : Mark) (p q : Point) (i : Label) :
    color m.code p q = i ↔ shortened m p q = row4 0 36 28 32 i := by
  have hg : Valid m.code := by
    cases m
    · exact Certificate.validA
    · exact Certificate.validB
  have inj : ∀ i j : Label, row4 0 36 28 32 i = row4 0 36 28 32 j ↔ i = j := by
    decide +kernel
  rw [shortened_eq, hamming_color m.code hg, inj]

end Y64.Origin
