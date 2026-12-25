import Y64.Scheme

/-! # Matching identical rows forces a common change of coordinates

K is determined by the label. Within the rows from t to s, the row of
u has just one possible different copy, namely u ⊞ (t ⊞ s). This
recovers an addition law without assuming that an isomorphism is linear. -/
namespace Y64

open Finset

private theorem amp_prod (g : ℕ) (t s u v x : W) :
    amp g (t,u) s x * amp g (t,v) s x =
    2 * (chi (u ⊞ v) x + chi (t ⊞ s) x * chi (u ⊞ v) x) := by
  let a := sign ((slice g t).testBit x.val)
  let b := sign ((slice g s).testBit x.val)
  have aa : a * a = 1 := sign_sq _
  have bb : b * b = 1 := sign_sq _
  have hh : (1 + chi (t ⊞ s) x) * (1 + chi (t ⊞ s) x) =
      2 * (1 + chi (t ⊞ s) x) := by
    rw [add_mul, one_mul, mul_add, mul_one, chi_sq]
    ring
  calc
    _ = ((1 + chi (t ⊞ s) x) * (1 + chi (t ⊞ s) x)) *
        (a * a) * (b * b) * chi (u ⊞ v) x := by
      simp only [amp, chi_add, a, b]
      ring
    _ = _ := by rw [hh, aa, bb]; ring

theorem row_inner (g : ℕ) (t s u v : W) :
    (∑ w : W, K g (t,u) (s,w) * K g (t,v) (s,w)) =
    64 * ((if u = v then 32 else 0) + if t ⊞ s = u ⊞ v then 32 else 0) := by
  simp_rw [K_transform, parseval, amp_prod]
  rw [← mul_sum, sum_add_distrib, chi_sum, orthogonal]
  simp only [add_eq_zero]
  ring

theorem partner (g : ℕ) (t s u w : W) :
    K g (t,u) (s,w) = K g (t,u ⊞ (t ⊞ s)) (s,w) := by
  rw [K_transform, K_transform]
  congr 1
  funext x
  have gate : (1 + chi (t ⊞ s) x) * chi (t ⊞ s) x = 1 + chi (t ⊞ s) x := by
    rw [add_mul, one_mul, chi_sq, _root_.add_comm]
  simp only [amp, chi_add u (t ⊞ s), ← chi_add t s]
  conv => lhs; arg 1; arg 1; rw [← gate]
  ring

theorem partner_unique (g : ℕ) (t s u v : W) (hne : u ≠ v)
    (h : ∀ w, K g (t,u) (s,w) = K g (t,v) (s,w)) :
    v = u ⊞ (t ⊞ s) := by
  have hh := row_inner g t s u v
  simp_rw [← h] at hh
  rw [row_inner, if_pos rfl, if_neg hne] at hh
  have key : t ⊞ s = u ⊞ v := by
    by_contra hn
    rw [if_neg hn] at hh
    split at hh <;> omega
  rw [key, add_cancel]

namespace Transport

/-- Candidate fibre and within-fibre maps, defined for any vertex permutation. -/
def sigma (e : Point ≃ Point) (t : W) : W := (e (t,0)).1
def psi (e : Point ≃ Point) (t u : W) : W := (e (t,u)).2
def linearPart (e : Point ≃ Point) (d : W) : W := sigma e 0 ⊞ sigma e d

variable {g g' : ℕ} {e : Point ≃ Point}
  (iso : ∀ p q, color g' (e p) (e q) = color g p q)

include iso

theorem fibre_iff (p q : Point) : (e p).1 = (e q).1 ↔ p.1 = q.1 := by
  rw [← same_fibre g' (e p) (e q), iso, same_fibre]

theorem fibre (t u : W) : (e (t,u)).1 = sigma e t :=
  (fibre_iff iso (t,u) (t,0)).mpr rfl

theorem image (t u : W) : e (t,u) = (sigma e t, psi e t u) :=
  Prod.ext (fibre iso t u) rfl

theorem psi_inj (t : W) : Function.Injective (psi e t) := by
  intro u v h
  have eq : e (t,u) = e (t,v) := by rw [image iso, image iso t v, h]
  exact congrArg Prod.snd (e.injective eq)

variable (hg : Valid g) (hg' : Valid g')
include hg hg'

theorem preserve_K (p q : Point) : K g' (e p) (e q) = K g p q := by
  rw [K_entry g' hg', iso, K_entry g hg]

theorem move (t s u : W) :
    psi e t (u ⊞ (t ⊞ s)) = psi e t u ⊞ (sigma e t ⊞ sigma e s) := by
  by_cases he : t = s
  · subst s
    simp
  apply partner_unique g' (sigma e t) (sigma e s)
  · intro ha
    have hs := psi_inj iso t ha
    have hz := congrArg (fun x => u ⊞ x) hs
    simp only [add_self, add_cancel] at hz
    exact he (add_eq_zero.mp hz.symm)
  · intro w
    obtain ⟨⟨s',v⟩, hv⟩ := e.surjective (sigma e s,w)
    have ht : (e (s',v)).1 = (e (s,0)).1 := by rw [hv]; rfl
    have hs : s' = s := (fibre_iff iso (s',v) (s,0)).mp ht
    subst s'
    rw [← hv, ← image iso, ← image iso]
    rw [preserve_K iso hg hg', preserve_K iso hg hg', partner]

theorem origin_move (u d : W) :
    psi e 0 (u ⊞ d) = psi e 0 u ⊞ linearPart e d := by
  simpa only [zero_add, linearPart] using move iso hg hg' 0 d u

theorem linear_add (u d : W) :
    linearPart e (u ⊞ d) = linearPart e u ⊞ linearPart e d := by
  have orig (x : W) : psi e 0 x = psi e 0 0 ⊞ linearPart e x := by
    simpa only [zero_add] using origin_move iso hg hg' 0 x
  have h := origin_move iso hg hg' u d
  rw [orig (u ⊞ d), orig u, add_assoc] at h
  have h' := congrArg (fun z => psi e 0 0 ⊞ z) h
  simpa only [add_cancel] using h'

theorem directions (t s : W) :
    sigma e t ⊞ sigma e s = linearPart e (t ⊞ s) := by
  rw [linear_add iso hg hg']
  unfold linearPart
  rw [add_comm (sigma e 0) (sigma e t), add_assoc, add_cancel]

theorem common_shift (t u d : W) :
    psi e t (u ⊞ d) = psi e t u ⊞ linearPart e d := by
  have h := move iso hg hg' t (t ⊞ d) u
  rw [directions iso hg hg', add_cancel] at h
  exact h

end Transport
end Y64
