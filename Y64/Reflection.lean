import Y64.Core

/-! # Kernel reduction of the small certificates

The checker traverses just (t,s,w), where w = u ⊞ v. The arithmetic below
uses primitive Nat operations directly for reduction speed. Its connection
with the displayed definitions is by definitional equality, checked by Lean.
No compiler evaluation is used for a proof. -/
namespace Y64.Certificate

private def scan (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && scan p n

private theorem scan_elim {p : Nat → Bool} {n : Nat} (h : scan p n = true)
    (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

private theorem advance {p : Nat → Bool} {n : Nat}
    (h : scan p n = true) (k : p n = true) : scan p (n+1) = true := by
  simp only [scan, h, k, Bool.and_self]

namespace Raw

def sl (g t : Nat) := Nat.mod (Nat.shiftRight g (Nat.mul 32 t)) 4294967296
def li (t : Nat) := sl Data.characters t
def wt (x : Nat) :=
  Nat.add (Nat.add (Nat.add (pop8 x) (pop8 (Nat.shiftRight x 8)))
    (pop8 (Nat.shiftRight x 16))) (pop8 (Nat.shiftRight x 24))
def dz (g t s w : Nat) :=
  let m := Nat.xor (Nat.xor (sl g t) (sl g s)) (li w)
  Nat.add (wt m) (wt (Nat.xor m (li (Nat.xor t s))))

def r (d i : Nat) :=
  Nat.mod (Nat.shiftRight Data.rows (Nat.add (Nat.mul 20 d) (Nat.mul 5 i))) 32
def quad (d : Nat) :=
  Nat.xor (Nat.xor (Nat.xor
    (Nat.land (li 1) (li (r d 0))) (Nat.land (li 2) (li (r d 1))))
    (Nat.land (li 4) (li (r d 2)))) (Nat.land (li 8) (li (r d 3)))
def pred (t s : Nat) :=
  let c := Nat.shiftRight Data.affine (Nat.mul 6 (Nat.add (Nat.mul 32 t) s))
  Nat.xor (Nat.xor (quad (Nat.xor t s)) (li (Nat.mod c 32)))
    (if c.testBit 5 then 4294967295 else 0)

def a (t s w : Nat) :=
  Nat.beq t s || Nat.beq (dz Data.marked32 t s w)
    (if (pred t s).testBit w then 36 else 28)
def b (t s w : Nat) :=
  let z := dz Data.marked1 t s w
  Nat.beq t s || Nat.beq z 28 || Nat.beq z 36

theorem dz_eq (g : Nat) (t s w : W) : dz g t.val s.val w.val = dist g t s w := rfl
theorem pred_eq (t s : W) : pred t.val s.val = predicted t s := rfl

end Raw

private def test (f : Nat → Nat → Nat → Bool) (t : Nat) : Bool :=
  scan (fun s => scan (f t s) 32) 32

private theorem test_elim {p : Nat → Nat → Nat → Bool}
    (h : scan (test p) 32 = true) (t s w : W) :
    p t.val s.val w.val = true := by
  have ht := scan_elim h t.val t.isLt
  unfold test at ht
  exact scan_elim (scan_elim ht s.val s.isLt) w.val w.isLt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem allA : scan (test Raw.a) 32 = true := by
  iterate 32 apply advance
  all_goals as_aux_lemma => decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem allB : scan (test Raw.b) 32 = true := by
  iterate 32 apply advance
  all_goals as_aux_lemma => decide +kernel

theorem predicted_distance (t s w : W) (h : t ≠ s) :
    dist Data.marked32 t s w = if neg t s w then 36 else 28 := by
  have he : t.val ≠ s.val := fun he => h (Fin.ext he)
  have hp := test_elim allA t s w
  unfold Raw.a at hp
  simp only [Bool.or_eq_true, Nat.beq_eq, he, false_or, Raw.dz_eq, Raw.pred_eq] at hp
  exact hp

theorem validA : Valid Data.marked32 where
  origin := by decide +kernel
  cross := by
    intro t s w h
    rw [predicted_distance t s w h]
    split <;> simp

theorem validB : Valid Data.marked1 where
  origin := by decide +kernel
  cross := by
    intro t s w h
    have he : t.val ≠ s.val := fun he => h (Fin.ext he)
    have hp := test_elim allB t s w
    unfold Raw.b at hp
    simp only [Bool.or_eq_true, Nat.beq_eq, he, false_or, Raw.dz_eq] at hp
    exact hp

end Y64.Certificate
