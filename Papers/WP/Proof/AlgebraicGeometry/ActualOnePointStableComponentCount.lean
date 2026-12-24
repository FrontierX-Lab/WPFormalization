import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-! The normalization count for genus one with a single marked point. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The genus formula and the stable incidence counts force a single
normalized component. The two cases give its genus and the node count. -/
theorem onePointStable_normalizedComponentCount {Component : Type*} [Fintype Component]
    [Nonempty Component] (componentGenus special : Component → ℕ) (nodes : ℕ)
    (genusFormula : (∑ c, componentGenus c) + nodes = Fintype.card Component)
    (specialCount : (∑ c, special c) = 2 * nodes + 1)
    (stable : ∀ c, 3 ≤ 2 * componentGenus c + special c) :
    ∃ c, (∀ d, d = c) ∧
      ((componentGenus c = 1 ∧ nodes = 0) ∨ (componentGenus c = 0 ∧ nodes = 1)) := by
  have countBound : (∑ _c : Component, (3 : ℕ)) ≤
      ∑ c, (2 * componentGenus c + special c) :=
    Finset.sum_le_sum (fun c _ => stable c)
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at countBound
  rw [specialCount] at countBound
  have positive : 0 < Fintype.card Component := Fintype.card_pos
  have card : Fintype.card Component = 1 := by omega
  obtain ⟨c, only⟩ := Fintype.card_eq_one_iff.mp card
  let : Unique Component := ⟨⟨c⟩, only⟩
  have key : componentGenus c + nodes = 1 := by
    simpa only [Fintype.sum_subsingleton componentGenus c] using genusFormula.trans card
  exact ⟨c, only, by omega⟩

end WP.AlgebraicGeometry.MarkedCurves
