import Y64.Parameters
import Y64.Intersections
import Y64.Rectangle
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The non-uniqueness theorem

The natural point set is Fin 32 × Fin 32. We also give computable
colorings on Fin 1024 via the explicit numbering (t,u) ↦ 32t + u. -/
namespace Y64

theorem first_scheme : SymmetricScheme first table := scheme _ Certificate.validA
theorem second_scheme : SymmetricScheme second table := scheme _ Certificate.validB

theorem witnesses :
    Fintype.card Point = 1024 ∧ SymmetricScheme first table ∧
    SymmetricScheme second table ∧ ¬ Isomorphic first second :=
  ⟨size, first_scheme, second_scheme, nonisomorphic⟩

abbrev Vertex := Fin 1024

def decode : Vertex ≃ Point := (@finProdFinEquiv 32 32).symm
def numbered (c : Coloring) (x y : Vertex) : Label := c (decode x) (decode y)

theorem numbered_scheme {c : Coloring} (hc : SymmetricScheme c table) :
    SymmetricScheme (numbered c) table where
  partition x y := hc.partition _ _
  nonempty i := by
    obtain ⟨p,q,h⟩ := hc.nonempty i
    exact ⟨decode.symm p, decode.symm q, by simpa [numbered] using h⟩
  diagonal x y := by rw [numbered, hc.diagonal, decode.injective.eq_iff]
  symmetric x y := hc.symmetric _ _
  intersection i j h x y e := by
    rw [← hc.intersection i j h (decode x) (decode y) e]
    apply Finset.card_equiv decode
    intro z
    simp [numbered]

theorem numbered_nonisomorphic : ¬ Isomorphic (numbered first) (numbered second) := by
  rintro ⟨e,h⟩
  apply nonisomorphic
  refine ⟨(decode.symm.trans e).trans decode, ?_⟩
  intro p q
  simpa [numbered] using h (decode.symm p) (decode.symm q)

/-- At least two label-preserving isomorphism classes with this exact table. -/
theorem nonunique :
    ∃ c c' : Fin 1024 → Fin 1024 → Fin 4,
      SymmetricScheme c table ∧ SymmetricScheme c' table ∧ ¬ Isomorphic c c' :=
  ⟨numbered first, numbered second, numbered_scheme first_scheme,
    numbered_scheme second_scheme, numbered_nonisomorphic⟩

/-- Even an arbitrary simultaneous permutation of the four labels
cannot identify the witnesses, since all valencies are distinct. -/
theorem no_relabeling :
    ¬ ∃ (e : Point ≃ Point) (r : Label ≃ Label),
      ∀ p q, second (e p) (e q) = r (first p q) := by
  rintro ⟨e,r,h⟩
  have fixed (i : Label) : i = r i := by
    let o : Point := (0,0)
    apply distinct_valencies
    rw [← first_scheme.intersection i i 0 o o ((first_scheme.diagonal _ _).mpr rfl),
        ← second_scheme.intersection (r i) (r i) 0 (e o) (e o)
          ((second_scheme.diagonal _ _).mpr rfl)]
    apply Finset.card_equiv e
    intro z
    simp [h]
  exact nonisomorphic ⟨e, fun p q => (h p q).trans (fixed _).symm⟩

end Y64
