import Y64.Core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # From bits to signs

Relate the byte lookup to actual cardinalities. Prove the arithmetic
and orthogonality of the characters directly on the 32-element space.
The table of characters is not assumed to have any of these properties. -/
namespace Y64

open Finset

theorem size : Fintype.card Point = 1024 := by
  rw [Fintype.card_prod, Fintype.card_fin]

private def bits (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => bits n k + if n.testBit k then 1 else 0

private theorem bits_sum (n k : ℕ) :
    bits n k = ∑ i ∈ range k, if n.testBit i then 1 else 0 := by
  induction k with
  | zero => simp [bits]
  | succ k ih => rw [bits, sum_range_succ, ih]

set_option maxHeartbeats 1000000 in
private theorem byte_certificate :
    ∀ n : Fin 256, pop8 n.val = bits n.val 8 := by decide +kernel

private theorem pop8_sum (n : ℕ) :
    pop8 n = ∑ i ∈ range 8, if n.testBit i then 1 else 0 := by
  have h := byte_certificate ⟨n % 2^8, Nat.mod_lt _ (by decide)⟩
  change pop8 (n % 256) = bits (n % 2^8) 8 at h
  have hp : pop8 (n % 256) = pop8 n := by
    unfold pop8
    rw [show Nat.mod (n % 256) 256 = Nat.mod n 256 from Nat.mod_mod _ _]
  rw [hp, bits_sum] at h
  rw [h]
  apply sum_congr rfl
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [mem_range.mp hi]

private theorem byte_shift (n k : ℕ) :
    pop8 (n >>> k) = ∑ i ∈ range 8, if n.testBit (k + i) then 1 else 0 := by
  rw [pop8_sum]
  simp only [Nat.testBit_shiftRight]

theorem weight_sum (n : ℕ) :
    weight n = ∑ x : W, if n.testBit x.val then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if n.testBit i then (1:ℕ) else 0) 32]
  rw [show 32 = 24 + 8 by rfl, sum_range_add,
      show 24 = 16 + 8 by rfl, sum_range_add,
      show 16 = 8 + 8 by rfl, sum_range_add]
  rw [weight, pop8_sum, byte_shift, byte_shift, byte_shift]

/- Character table linearity in the row index. -/
set_option maxHeartbeats 2000000 in
theorem lin_add : ∀ a b : W, lin (a ⊞ b) = lin a ^^^ lin b := by decide +kernel

def dot (t x : W) : Bool := (lin t).testBit x.val

set_option maxHeartbeats 2000000 in
theorem dot_comm : ∀ t x : W, dot t x = dot x t := by decide +kernel

theorem dot_add (t u x : W) : dot (t ⊞ u) x = (dot t x ^^ dot u x) := by
  rw [dot, lin_add, Nat.testBit_xor]
  rfl

theorem dot_add_right (t u x : W) : dot t (u ⊞ x) = (dot t u ^^ dot t x) := by
  rw [dot_comm, dot_add, dot_comm u, dot_comm x]

@[simp] theorem dot_zero (t : W) : dot t 0 = false := by
  rw [dot_comm, dot, show lin 0 = 0 by decide]
  simp

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

@[simp] theorem sign_sq (a : Bool) : sign a * sign a = 1 := by cases a <;> decide

def chi (t x : W) : ℤ := sign (dot t x)

theorem chi_comm (t x : W) : chi t x = chi x t := by rw [chi, dot_comm]; rfl

theorem chi_add (t u x : W) : chi (t ⊞ u) x = chi t x * chi u x := by
  rw [chi, dot_add, sign_xor]
  rfl

@[simp] theorem chi_zero (t : W) : chi t 0 = 1 := by simp [chi, sign]

@[simp] theorem zero_chi (t : W) : chi 0 t = 1 := by rw [chi_comm, chi_zero]

@[simp] theorem chi_sq (t x : W) : chi t x * chi t x = 1 := sign_sq _

theorem sign_sum (n : ℕ) :
    (∑ x : W, sign (n.testBit x.val)) = 32 - 2 * (weight n : ℤ) := by
  rw [weight_sum, Nat.cast_sum]
  calc
    _ = ∑ x : W, ((1:ℤ) - 2 * ↑(if n.testBit x.val then (1:ℕ) else 0)) := by
      apply sum_congr rfl
      intro x _
      cases h : n.testBit x.val <;> simp [sign]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp [W]

theorem lin_weight : ∀ t : W, weight (lin t) = if t = 0 then 0 else 16 := by
  decide +kernel

theorem chi_sum (t : W) : (∑ x : W, chi t x) = if t = 0 then 32 else 0 := by
  unfold chi dot
  rw [sign_sum, lin_weight]
  split <;> decide

theorem orthogonal (a b : W) :
    (∑ x : W, chi a x * chi b x) = if a = b then 32 else 0 := by
  simp_rw [← chi_add]
  simp only [chi_sum, add_eq_zero]

/-- The 64 positions are the two halves of length 32. -/
def word (g : ℕ) (p : Point) (c : Bool) (x : W) : Bool :=
  ((slice g p.1).testBit x.val ^^ dot p.2 x) ^^ (c && dot p.1 x)

def hamming (g : ℕ) (p q : Point) : ℕ :=
  (univ.filter fun z : Bool × W => word g p z.1 z.2 ≠ word g q z.1 z.2).card

local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩

theorem word_diff (g : ℕ) (p q : Point) (c : Bool) (x : W) :
    (word g p c x ^^ word g q c x) =
      (if c then diff g p.1 q.1 (p.2 ⊞ q.2) ^^^ lin (p.1 ⊞ q.1)
       else diff g p.1 q.1 (p.2 ⊞ q.2)).testBit x.val := by
  cases c <;> simp only [word, diff, lin_add, Nat.testBit_xor, dot,
    Bool.false_and, Bool.true_and, Bool.xor_false, if_true, Bool.false_eq_true, if_false] <;>
    ac_rfl

theorem hamming_eq (g : ℕ) (p q : Point) :
    hamming g p q = dist g p.1 q.1 (p.2 ⊞ q.2) := by
  have ne (a b : Bool) : a ≠ b ↔ (a ^^ b) = true := by cases a <;> cases b <;> decide
  simp only [hamming, dist]
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_bool, weight_sum, weight_sum]
  simp only [ne, word_diff, if_true, Bool.false_eq_true, if_false, Nat.add_comm]

end Y64
