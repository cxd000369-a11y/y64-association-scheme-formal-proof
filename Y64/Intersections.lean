import Y64.Scheme

/-! # Multiplication of the four adjacency matrices

Work over the integers, with each adjacency matrix scaled by 16.
The basis is E (identity), D (same fibre), J (all ones) and K.
The value at (p,q) of the product is calculated by taking a row sum
twice. The final certificate has only 4³ entries. -/
namespace Y64

open Finset

structure Form where
  e : ℤ
  d : ℤ
  j : ℤ
  k : ℤ

def Form.eval (a : Form) (e d j k : ℤ) : ℤ := a.e * e + a.d * d + a.j * j + a.k * k

def Form.entry (a : Form) (g : ℕ) (p q : Point) : ℤ := a.eval (E p q) (D p q) 1 (K g p q)

def adj (i : Label) : Form :=
  match i.val with
  | 0 => ⟨16,0,0,0⟩
  | 1 => ⟨64,-8,8,-1⟩
  | 2 => ⟨-64,-8,8,1⟩
  | _ => ⟨-16,16,0,0⟩

/-- Value of (a b) on a pair colored h. -/
def productEntry (a b : Form) (h : Label) : ℤ :=
  a.eval
    (b.eval (ival h) (dval h) 1 (kval h))
    (b.eval (dval h) (32 * dval h) 32 64)
    (b.eval 1 32 1024 2048)
    (b.eval (kval h) 64 2048 (1024 * kval h + 2048))

theorem adj_values : ∀ i h : Label,
    (adj i).eval (ival h) (dval h) 1 (kval h) = if h = i then 16 else 0 := by
  decide +kernel

theorem product_values : ∀ i j h : Label,
    productEntry (adj i) (adj j) h = 256 * (table i j h : ℤ) := by
  decide +kernel

variable (g : ℕ) (hg : Valid g)

theorem Form.symm (a : Form) (p q : Point) :
    a.entry g p q = a.entry g q p := by
  rw [Form.entry, Form.entry, K_symm g p q]
  simp only [E, D, eq_comm (a := p) (b := q), eq_comm (a := p.1) (b := q.1)]

private theorem E_action (p : Point) (f : Point → ℤ) :
    ∑ z : Point, E p z * f z = f p := by
  simp [E, ite_mul]

private theorem D_action (p : Point) (f : Point → ℤ) :
    ∑ z : Point, D p z * f z = ∑ w : W, f (p.1,w) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp [D, ite_mul]

theorem Form.action (a : Form) (p : Point) (f : Point → ℤ) :
    (∑ z : Point, a.entry g p z * f z) =
    a.eval (f p) (∑ w : W, f (p.1,w)) (∑ z : Point, f z) (∑ z : Point, K g p z * f z) := by
  simp only [Form.entry, Form.eval, add_mul, mul_assoc, one_mul, sum_add_distrib,
    ← mul_sum, E_action, D_action]

include hg

theorem K_row (p : Point) : ∑ z : Point, K g p z = 2048 := by
  rw [Fintype.sum_prod_type]
  simp_rw [K_block g hg]
  norm_num [W]

theorem Form.block (b : Form) (p q : Point) :
    (∑ w : W, b.entry g (p.1,w) q) = b.eval (D p q) (32 * D p q) 32 64 := by
  have he : (∑ w : W, E q (p.1,w)) = D p q := by
    by_cases h : p.1 = q.1
    · simp [E, D, Prod.ext_iff, h]
    · simp [E, D, Prod.ext_iff, h, Ne.symm h]
  have hd : (∑ w : W, D q (p.1,w)) = 32 * D p q := by
    simp [W, D, eq_comm (a := q.1) (b := p.1)]
  simp_rw [Form.symm g b _ q]
  simp only [Form.entry, Form.eval, sum_add_distrib, ← mul_sum,
    he, hd, K_block g hg]
  simp [W]

theorem Form.total (b : Form) (q : Point) :
    (∑ z : Point, b.entry g z q) = b.eval 1 32 1024 2048 := by
  have h := Form.action g b q (fun _ => 1)
  simp only [mul_one, K_row g hg, sum_const, card_univ, size, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  simp_rw [Form.symm g b _ q]
  exact h

theorem Form.signed (b : Form) (p q : Point) :
    (∑ z : Point, K g p z * b.entry g z q) =
    b.eval (K g p q) 64 2048 (1024 * K g p q + 2048) := by
  have h := Form.action g b q (K g p)
  rw [K_block g hg, K_row g hg] at h
  have hp : (∑ z : Point, K g q z * K g p z) = 1024 * K g p q + 2048 := by
    conv => lhs; arg 2; ext z; rw [mul_comm, K_symm g q z]
    exact K_square g hg p q
  rw [hp] at h
  conv => lhs; arg 2; ext z; rw [mul_comm, Form.symm g b z q]
  exact h

theorem Form.product (a b : Form) (p q : Point) :
    (∑ z : Point, a.entry g p z * b.entry g z q) =
    productEntry a b (color g p q) := by
  rw [Form.action g a p (fun z => b.entry g z q), Form.block g hg, Form.total g hg,
      Form.signed g hg]
  simp only [productEntry, Form.entry, E_entry g, D_entry g, K_entry g hg]

theorem adj_entry (i : Label) (p q : Point) :
    (adj i).entry g p q = if color g p q = i then 16 else 0 := by
  simp only [Form.entry, E_entry g, D_entry g, K_entry g hg, adj_values]

theorem intersections (i j : Label) (p q : Point) :
    count (color g) i j p q = table i j (color g p q) := by
  have card : (∑ z : Point, (adj i).entry g p z * (adj j).entry g z q) =
      256 * (count (color g) i j p q : ℤ) := by
    unfold count
    rw [← sum_boole, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [adj_entry g hg, adj_entry g hg]
    split_ifs <;> simp_all
  rw [Form.product g hg, product_values] at card
  omega

theorem scheme : SymmetricScheme (color g) table where
  partition := by
    intro x y
    exact ⟨color g x y, rfl, fun _ h => h.symm⟩
  nonempty := by
    intro i
    let o : Point := (0,0)
    have h : 0 < count (color g) i i o o := by
      rw [intersections g hg, (diagonal g o o).mpr rfl]
      have valencies : ∀ a : Label, 0 < table a a 0 := by decide +kernel
      exact valencies i
    obtain ⟨z, hz⟩ := card_pos.mp h
    exact ⟨o, z, (mem_filter.mp hz).2.1⟩
  diagonal := diagonal g
  symmetric := symmetric g
  intersection := by
    intro i j h x y e
    rw [intersections g hg, e]

end Y64
