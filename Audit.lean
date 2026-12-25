import Y64

/- A separate consumer of the package. Run with: lake env lean Audit.lean -/
open Y64

example :
    ∃ c c' : Fin 1024 → Fin 1024 → Fin 4,
      SymmetricScheme c table ∧ SymmetricScheme c' table ∧
      ¬ ∃ e : Fin 1024 ≃ Fin 1024, ∀ x y, c' (e x) (e y) = c x y := nonunique

example : ∀ i j h : Label, ∀ p q : Point, first p q = h →
    (Finset.univ.filter fun z => first p z = i ∧ first z q = j).card = table i j h :=
  first_scheme.intersection

example : ∀ i j h : Label, ∀ p q : Point, second p q = h →
    (Finset.univ.filter fun z => second p z = i ∧ second z q = j).card = table i j h :=
  second_scheme.intersection

#print Y64.SymmetricScheme
#print Y64.count
#print Y64.Isomorphic
#print Y64.nonunique
#print axioms Y64.paper_entries
#print axioms Y64.Certificate.validA
#print axioms Y64.Certificate.validB
#print axioms Y64.Certificate.predicted_distance
#print axioms Y64.weight_sum
#print axioms Y64.hamming_eq
#print axioms Y64.hamming_color
#print axioms Y64.word_injective
#print axioms Y64.Origin.conjugates
#print axioms Y64.Origin.coordinates
#print axioms Y64.Origin.permutes
#print axioms Y64.Origin.word_formula
#print axioms Y64.Origin.fixed_zero
#print axioms Y64.Origin.polar_index
#print axioms Y64.Origin.dot_exact
#print axioms Y64.Origin.distance_rule
#print axioms Y64.K_square
#print axioms Y64.product_values
#print axioms Y64.intersections
#print axioms Y64.first_scheme
#print axioms Y64.second_scheme
#print axioms Y64.partner_unique
#print axioms Y64.Transport.common_shift
#print axioms Y64.Certificate.first_rectangle
#print axioms Y64.witness
#print axioms Y64.nonisomorphic
#print axioms Y64.witnesses
#print axioms Y64.nonunique
#print axioms Y64.no_relabeling
