import Y64.Data

/-! # Finite coordinates, words and colorings

Each point is a pair (t,u) of binary 5-vectors. The two 32-bit halves of its
word have masks G(t) xor L(u) and G(t) xor L(u xor t). A mask is read low
bit first. The bit-count optimization is proved correct in Signs. -/
namespace Y64

abbrev W := Fin 32
abbrev Point := W × W
abbrev Label := Fin 4
abbrev Coloring := Point → Point → Label

/-- Binary vector addition. No modular arithmetic on the decoded integer. -/
def add (x y : W) : W :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 5) x.isLt y.isLt⟩

infixl:65 " ⊞ " => Y64.add

theorem add_comm (x y : W) : x ⊞ y = y ⊞ x :=
  Fin.ext (Nat.xor_comm x.val y.val)

theorem add_assoc (x y z : W) : x ⊞ y ⊞ z = x ⊞ (y ⊞ z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

@[simp] theorem add_self (x : W) : x ⊞ x = 0 := Fin.ext (Nat.xor_self x.val)
@[simp] theorem add_zero (x : W) : x ⊞ 0 = x := Fin.ext (Nat.xor_zero x.val)
@[simp] theorem zero_add (x : W) : 0 ⊞ x = x := (add_comm ..).trans (add_zero _)
@[simp] theorem add_cancel (x y : W) : x ⊞ (x ⊞ y) = y := by
  rw [← add_assoc, add_self, zero_add]

@[simp] theorem add_cancel' (x y : W) : x ⊞ y ⊞ y = x := by
  rw [add_assoc, add_self, add_zero]

theorem add_eq_zero {x y : W} : x ⊞ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => x ⊞ z) h
    simpa using this.symm
  · rintro rfl
    exact add_self x

/-- 32 consecutive truth tables, each of 32 bits. -/
def slice (g : Nat) (t : W) : Nat := (g >>> (32 * t.val)) % 4294967296

def lin (u : W) : Nat := slice Data.characters u

/-- Number of set bits in the low byte, by table lookup. -/
def pop8 (n : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 (Nat.mul 4 (Nat.mod n 256))) 16

def weight (n : Nat) : Nat :=
  pop8 n + pop8 (n >>> 8) + pop8 (n >>> 16) + pop8 (n >>> 24)

/-- First half of the XOR of the two words, w = u ⊞ v. -/
def diff (g : Nat) (t s w : W) : Nat :=
  slice g t ^^^ slice g s ^^^ lin w

def dist (g : Nat) (t s w : W) : Nat :=
  let r := diff g t s w
  weight r + weight (r ^^^ lin (t ⊞ s))

/-- Label 0 is the diagonal, 3 is the remainder of each fibre, and
1 and 2 distinguish the two possible distances between fibres. -/
def color (g : Nat) (p q : Point) : Label :=
  if p.1 = q.1 then (if p.2 = q.2 then 0 else 3)
  else if dist g p.1 q.1 (p.2 ⊞ q.2) = 36 then 1 else 2

def first : Coloring := color Data.marked32
def second : Coloring := color Data.marked1

/-- The only numerical hypothesis on the two tables used by the
association scheme argument. -/
structure Valid (g : Nat) : Prop where
  origin : ∀ t : W, (slice g t).testBit 0 = false
  cross : ∀ t s w : W, t ≠ s → dist g t s w = 28 ∨ dist g t s w = 36

namespace Certificate

def row (d : W) (i : Nat) : W :=
  ⟨(Data.rows >>> (20 * d.val + 5 * i)) % 32, Nat.mod_lt _ (by decide)⟩

def quadratic (d : W) : Nat :=
  (lin 1 &&& lin (row d 0)) ^^^ (lin 2 &&& lin (row d 1)) ^^^
  (lin 4 &&& lin (row d 2)) ^^^ (lin 8 &&& lin (row d 3))

def coeff (t s : W) : Nat := Data.affine >>> (6 * (32 * t.val + s.val))
def slope (t s : W) : W := ⟨coeff t s % 32, Nat.mod_lt _ (by decide)⟩

def predicted (t s : W) : Nat :=
  quadratic (t ⊞ s) ^^^ lin (slope t s) ^^^
    (if (coeff t s).testBit 5 then 4294967295 else 0)

def neg (t s w : W) : Bool := (predicted t s).testBit w.val

end Certificate
end Y64
