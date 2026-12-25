import Y64.Signs

/-! # Two integral identities for the signed distance matrix

Write K(p,q) = 64 - 2 d(p,q). Each 32-column block of a row of K is a
Walsh transform. The two identities are a row sum of 64 on each fibre
and K² = 1024 K + 2048 J. Both are proved before using the distance test. -/
namespace Y64

open Finset

def K (g : ℕ) (p q : Point) : ℤ := 64 - 2 * (dist g p.1 q.1 (p.2 ⊞ q.2) : ℤ)

theorem dist_symm (g : ℕ) (t s w : W) : dist g t s w = dist g s t w := by
  simp only [dist, diff, Nat.xor_comm (slice g t) (slice g s), add_comm t s]

theorem K_symm (g : ℕ) (p q : Point) : K g p q = K g q p := by
  rw [K, K, dist_symm g p.1 q.1, add_comm p.2 q.2]

def walsh (f : W → ℤ) (u : W) : ℤ := ∑ x : W, f x * chi u x

theorem recover (f : W → ℤ) (x : W) :
    ∑ u : W, walsh f u * chi u x = 32 * f x := by
  simp only [walsh, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, chi_comm _ x]
  have hh (y : W) : (∑ u : W, chi u y * chi x u) = if y = x then 32 else 0 := by
    simp_rw [chi_comm _ y]
    exact orthogonal y x
  simp_rw [hh]
  simp [mul_ite, mul_comm]

theorem parseval (f h : W → ℤ) :
    ∑ u : W, walsh f u * walsh h u = 32 * ∑ x : W, f x * h x := by
  calc
    _ = ∑ u : W, ∑ x : W, (walsh f u * chi u x) * h x := by
      apply sum_congr rfl
      intro u _
      conv => lhs; rhs; unfold walsh
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, recover, mul_assoc]
      rw [mul_sum]

/-- Fourier coefficient of the row p on the target fibre k. -/
def amp (g : ℕ) (p : Point) (k x : W) : ℤ :=
  (1 + chi p.1 x * chi k x) *
    (sign ((slice g p.1).testBit x.val) * sign ((slice g k).testBit x.val)) *
    chi p.2 x

theorem K_transform (g : ℕ) (p : Point) (k w : W) :
    K g p (k,w) = walsh (amp g p k) w := by
  let r := diff g p.1 k (p.2 ⊞ w)
  calc
    _ = (∑ x : W, sign (r.testBit x.val)) +
        (∑ x : W, sign ((r ^^^ lin (p.1 ⊞ k)).testBit x.val)) := by
      rw [sign_sum, sign_sum]
      simp only [K, dist, r, Nat.cast_add]
      ring
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [r, diff, amp, chi, dot, lin_add, Nat.testBit_xor, sign_xor]
      ring

theorem K_same (g : ℕ) (t u v : W) :
    K g (t,u) (t,v) = if u = v then 64 else 0 := by
  rw [K_transform]
  simp only [walsh, amp, chi_sq, sign_sq, mul_one, mul_assoc]
  rw [← mul_sum, orthogonal]
  split <;> decide

theorem K_diag (g : ℕ) (p : Point) : K g p p = 64 := by
  simp [K_same g p.1 p.2 p.2]

theorem K_block (g : ℕ) (hg : Valid g) (p : Point) (k : W) :
    ∑ w : W, K g p (k,w) = 64 := by
  simp_rw [K_transform]
  have h := recover (amp g p k) 0
  simpa [amp, hg.origin, sign] using h

private theorem chi_total (x : W) :
    (∑ k : W, chi k x) = if x = 0 then 32 else 0 := by
  simp_rw [chi_comm _ x]
  exact chi_sum x

private theorem gate_total (t s x : W) :
    (∑ k : W, (1 + chi t x * chi k x) * (1 + chi s x * chi k x)) =
    32 * (1 + chi t x * chi s x) + if x = 0 then 64 else 0 := by
  have elem (k : W) :
      (1 + chi t x * chi k x) * (1 + chi s x * chi k x) =
        (1 + chi t x * chi s x) + (chi t x + chi s x) * chi k x := by
    calc
      _ = 1 + chi t x * chi s x * (chi k x * chi k x) +
          (chi t x + chi s x) * chi k x := by ring
      _ = _ := by rw [chi_sq, mul_one]
  simp_rw [elem]
  rw [sum_add_distrib, ← mul_sum, chi_total, sum_const]
  by_cases hx : x = 0
  · subst x
    norm_num [W]
  · simp [W, hx]

private theorem coeff_total (g : ℕ) (hg : Valid g) (p q : Point) (x : W) :
    (∑ k : W, amp g p k x * amp g q k x) =
    32 * (amp g p q.1 x * chi q.2 x) + if x = 0 then 64 else 0 := by
  let c := sign ((slice g p.1).testBit x.val) * sign ((slice g q.1).testBit x.val) *
           chi p.2 x * chi q.2 x
  have factor (k : W) : amp g p k x * amp g q k x =
      ((1 + chi p.1 x * chi k x) * (1 + chi q.1 x * chi k x)) * c := by
    calc
      _ = ((1 + chi p.1 x * chi k x) * (1 + chi q.1 x * chi k x)) * c *
          (sign ((slice g k).testBit x.val) * sign ((slice g k).testBit x.val)) := by
            unfold amp c
            ring
      _ = _ := by rw [sign_sq, mul_one]
  simp_rw [factor]
  rw [← sum_mul, gate_total]
  by_cases hx : x = 0
  · subst x
    norm_num [c, amp, hg.origin, sign]
  · rw [if_neg hx]
    unfold amp c
    ring

theorem K_square (g : ℕ) (hg : Valid g) (p q : Point) :
    (∑ z : Point, K g p z * K g z q) = 1024 * K g p q + 2048 := by
  rw [Fintype.sum_prod_type]
  simp_rw [K_symm g _ q, K_transform, parseval]
  rw [← mul_sum, sum_comm]
  simp_rw [coeff_total g hg]
  rw [sum_add_distrib, ← mul_sum]
  have h : K g p q = ∑ x : W, amp g p q.1 x * chi q.2 x :=
    K_transform g p q.1 q.2
  rw [← h, K_symm g q p]
  simp
  ring

end Y64
