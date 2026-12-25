import Y64.Matching
import Y64.Reflection

/-! # A four-edge parity obstruction

In the first coloring the parity on a rectangle depends only on the
difference of the fibre indices and on the two steps. There are two
parallel rectangles in the second coloring with opposite parities. -/
namespace Y64

/-- Parity of edges of label 1 on two rows and two columns. -/
def rectangle (c : Coloring) (t s u v a b : W) : Bool :=
  (decide (c (t,u) (s,v) = 1) ^^ decide (c (t,u ⊞ a) (s,v) = 1)) ^^
  (decide (c (t,u) (s,v ⊞ b) = 1) ^^ decide (c (t,u ⊞ a) (s,v ⊞ b) = 1))

namespace Certificate

def delta (f : W → Bool) (w a b : W) : Bool :=
  (f w ^^ f (w ⊞ a)) ^^ (f (w ⊞ b) ^^ f (w ⊞ a ⊞ b))

def plus (f g : W → Bool) (x : W) : Bool := f x ^^ g x
def mono (u v x : W) : Bool := dot u x && dot v x

local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩

theorem delta_plus (f g : W → Bool) (w a b : W) :
    delta (plus f g) w a b = (delta f w a b ^^ delta g w a b) := by
  unfold delta plus
  ac_rfl

theorem delta_const (c : Bool) (w a b : W) :
    delta (fun _ => c) w a b = false := by simp [delta]

theorem delta_dot (u w a b : W) : delta (dot u) w a b = false := by
  have law : ∀ x y z : Bool,
      ((x ^^ (x ^^ y)) ^^ ((x ^^ z) ^^ ((x ^^ y) ^^ z))) = false := by decide +kernel
  simp only [delta, dot_add_right]
  exact law _ _ _

private theorem product_rule : ∀ x y xa ya xb yb : Bool,
    (((x && y) ^^ ((x ^^ xa) && (y ^^ ya))) ^^
    (((x ^^ xb) && (y ^^ yb)) ^^ (((x ^^ xa) ^^ xb) && ((y ^^ ya) ^^ yb)))) =
    ((xa && yb) ^^ (xb && ya)) := by decide +kernel

theorem delta_mono (u v w a b : W) :
    delta (mono u v) w a b = ((dot u a && dot v b) ^^ (dot u b && dot v a)) := by
  simp only [delta, mono, dot_add_right]
  exact product_rule _ _ _ _ _ _

def quadFn (d : W) : W → Bool :=
  plus (plus (plus (mono 1 (row d 0)) (mono 2 (row d 1)))
    (mono 4 (row d 2))) (mono 8 (row d 3))

theorem neg_formula (t s : W) :
    neg t s = plus (plus (quadFn (t ⊞ s)) (dot (slope t s)))
      (fun _ => (coeff t s).testBit 5) := by
  funext w
  have ones : Nat.testBit 4294967295 w.val = true := by
    change Nat.testBit (2^32 - 1) w.val = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true w.isLt
  simp only [neg, predicted, quadratic, Nat.testBit_xor, Nat.testBit_and, plus, quadFn, mono, dot]
  split <;> simp_all

/-- Translation and the affine part disappear under the second difference. -/
theorem delta_neg (t s w a b : W) :
    delta (neg t s) w a b = delta (quadFn (t ⊞ s)) 0 a b := by
  rw [neg_formula]
  simp only [quadFn, delta_plus, delta_dot, delta_const, delta_mono, Bool.xor_false]

theorem first_bit {t s : W} (h : t ≠ s) (u v : W) :
    decide (first (t,u) (s,v) = 1) = neg t s (u ⊞ v) := by
  simp only [first, color, if_neg h, predicted_distance t s _ h]
  cases neg t s (u ⊞ v) <;> decide

theorem first_rectangle {t s : W} (h : t ≠ s) (u v a b : W) :
    rectangle first t s u v a b = delta (quadFn (t ⊞ s)) 0 a b := by
  rw [← delta_neg t s (u ⊞ v) a b]
  simp only [rectangle, first_bit h, delta]
  have sw : u ⊞ a ⊞ v = u ⊞ v ⊞ a := by
    rw [add_assoc, add_comm a v, ← add_assoc]
  rw [sw, ← add_assoc u v b, ← add_assoc (u ⊞ a) v b, sw]

end Certificate

open Transport Certificate

theorem rectangle_transport {g g' : ℕ} {e : Point ≃ Point}
    (iso : ∀ p q, color g' (e p) (e q) = color g p q)
    (hg : Valid g) (hg' : Valid g') (t s u v a b : W) :
    rectangle (color g) t s u v a b =
    rectangle (color g') (sigma e t) (sigma e s) (psi e t u) (psi e s v)
      (linearPart e a) (linearPart e b) := by
  unfold rectangle
  conv =>
    lhs
    simp only [← iso, image iso, common_shift iso hg hg']

theorem witness :
    rectangle second 0 1 0 0 2 16 = false ∧ rectangle second 2 3 0 0 2 16 = true := by
  decide +kernel

theorem no_reverse : ¬ Isomorphic second first := by
  rintro ⟨e, iso⟩
  change ∀ p q, color Data.marked32 (e p) (e q) = color Data.marked1 p q at iso
  have parallel (t s : W) (h : t ≠ s) :
      rectangle second t s 0 0 2 16 =
      delta (quadFn (linearPart e (t ⊞ s))) 0 (linearPart e 2) (linearPart e 16) := by
    have hs : sigma e t ≠ sigma e s :=
      fun he => h ((fibre_iff iso (t,0) (s,0)).mp he)
    have hm := rectangle_transport iso validB validA t s 0 0 2 16
    change rectangle second t s 0 0 2 16 =
      rectangle first (sigma e t) (sigma e s) _ _ _ _ at hm
    rw [hm, first_rectangle hs, directions iso validB validA]
  have ha := parallel 0 1 (by decide)
  have hb := parallel 2 3 (by decide)
  rw [witness.1] at ha
  rw [witness.2, show (2 : W) ⊞ 3 = 0 ⊞ 1 by decide] at hb
  exact Bool.false_ne_true (ha.trans hb.symm)

theorem nonisomorphic : ¬ Isomorphic first second := by
  rintro ⟨e, iso⟩
  apply no_reverse
  refine ⟨e.symm, ?_⟩
  intro p q
  simpa using (iso (e.symm p) (e.symm q)).symm

end Y64
