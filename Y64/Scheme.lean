import Y64.Harmonic

/-! # The problem and its fixed intersection table

A numerical coloring gives an ordered partition. We spell out the
partition property as well. The intermediate points are counted by the
cardinality of a filtered finite set, with both endpoints allowed. -/
namespace Y64

open Finset

def count {V : Type} [Fintype V] {d : ℕ}
    (c : V → V → Fin (d+1)) (i j : Fin (d+1)) (x y : V) : ℕ :=
  (univ.filter fun z => c x z = i ∧ c z y = j).card

structure SymmetricScheme {V : Type} [Fintype V] {d : ℕ}
    (c : V → V → Fin (d+1)) (P : Fin (d+1) → Fin (d+1) → Fin (d+1) → ℕ) : Prop where
  partition : ∀ x y, ∃! i, c x y = i
  nonempty : ∀ i, ∃ x y, c x y = i
  diagonal : ∀ x y, c x y = 0 ↔ x = y
  symmetric : ∀ x y, c x y = c y x
  intersection : ∀ i j h x y, c x y = h → count c i j x y = P i j h

def Isomorphic {V V' : Type} {d : ℕ}
    (c : V → V → Fin (d+1)) (c' : V' → V' → Fin (d+1)) : Prop :=
  ∃ e : V ≃ V', ∀ x y, c' (e x) (e y) = c x y

def row4 (a b c d : ℕ) (h : Label) : ℕ :=
  match h.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Abdukhalikov, Bannai and Suda, arXiv:0802.1425, p. 10, N = 64.
For fixed i, row j and column h of Bᵢ give table i j h. -/
def table (i j h : Label) : ℕ :=
  match i.val, j.val with
  | 0, _ => if j = h then 1 else 0
  | _, 0 => if i = h then 1 else 0
  | 1, 1 => row4 372 100 156 132 h
  | 1, 2 | 2, 1 => row4 0 260 204 240 h
  | 1, 3 | 3, 1 => row4 0 11 12 0 h
  | 2, 2 => row4 620 340 396 380 h
  | 2, 3 | 3, 2 => row4 0 20 19 0 h
  | _, _ => row4 31 0 0 30 h

/-- The three values other than the diagonal encode Hamming distances
36, 28 and 32, respectively, by K = 64 - 2 d. -/
def kval (h : Label) : ℤ :=
  match h.val with
  | 0 => 64
  | 1 => -8
  | 2 => 8
  | _ => 0

def ival (h : Label) : ℤ := if h = 0 then 1 else 0
def dval (h : Label) : ℤ := if h = 0 ∨ h = 3 then 1 else 0

def E (p q : Point) : ℤ := if p = q then 1 else 0
def D (p q : Point) : ℤ := if p.1 = q.1 then 1 else 0

theorem diagonal (g : ℕ) (p q : Point) : color g p q = 0 ↔ p = q := by
  simp only [color, Prod.ext_iff]
  split_ifs <;> simp_all

theorem symmetric (g : ℕ) (p q : Point) : color g p q = color g q p := by
  unfold color
  rw [dist_symm g p.1 q.1, add_comm p.2 q.2]
  simp only [eq_comm (a := p.1) (b := q.1), eq_comm (a := p.2) (b := q.2)]

theorem same_fibre (g : ℕ) (p q : Point) :
    color g p q = 0 ∨ color g p q = 3 ↔ p.1 = q.1 := by
  unfold color
  split_ifs <;> simp_all

theorem E_entry (g : ℕ) (p q : Point) : E p q = ival (color g p q) := by
  simp only [E, ival, diagonal]

theorem D_entry (g : ℕ) (p q : Point) : D p q = dval (color g p q) := by
  simp only [D, dval, same_fibre]

theorem K_entry (g : ℕ) (hg : Valid g) (p q : Point) :
    K g p q = kval (color g p q) := by
  obtain ⟨t,u⟩ := p
  obtain ⟨s,v⟩ := q
  by_cases h : t = s
  · subst s
    rw [K_same]
    simp only [color, if_true]
    split <;> rfl
  · simp only [color, if_neg h, K]
    rcases hg.cross t s (u ⊞ v) h with e | e <;> rw [e] <;> decide

theorem hamming_color (g : ℕ) (hg : Valid g) (p q : Point) :
    hamming g p q = row4 0 36 28 32 (color g p q) := by
  have hk := K_entry g hg p q
  rw [hamming_eq]
  unfold K at hk
  generalize color g p q = h at *
  fin_cases h <;> norm_num [kval, row4] at * <;> omega

theorem word_injective (g : ℕ) (hg : Valid g) : Function.Injective (word g) := by
  intro p q h
  have he : hamming g p q = 0 := by simp [hamming, h]
  rw [hamming_color g hg] at he
  rw [← diagonal g]
  generalize color g p q = i at *
  fin_cases i <;> norm_num [row4] at *

end Y64
