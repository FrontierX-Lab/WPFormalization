import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualPeripheralMarkingProperness
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualClosedFrickeConjugators
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCompactWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldAtlas

/-! The original fixed-length marking action has a genuine finite-isotropy
orbifold quotient at every nonnegative physical boundary vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
  (M : GeometricMarkingGroup P)

include F in
/-- The actual fixed-length geometric marking action is proper, including
the closed surface and the mixed cusp and positive boundary cases. -/
theorem actual_fixed_bordered_marking_properlyDiscontinuous (hL : ∀ i, 0 ≤ L i) :
    letI := (actualBorderedInversePrecompositionAction P L M).action
    ProperlyDiscontinuousSMul (MappingClass P M) (BorderedWP.MarkedClass P L) := by
  by_cases hn : n = 0
  · subst n
    have hZero : L = fun _ => (0 : ℝ) := by
      funext i
      exact Fin.elim0 i
    subst L
    exact actual_closed_marking_properlyDiscontinuous P F M
  · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact actual_fixed_peripheral_marking_properlyDiscontinuous_of_compact_words P L hL M i
      (exists_compact_actual_marked_fricke_lift F) actual_mixed_fricke_finite_compact_words

/-- Actual invariant marked FN measure descends to the genuine fixed-length
orbifold measure with its original stabilizer multiplicities. -/
theorem exists_actual_fixed_bordered_orbifoldMeasure (hL : ∀ i, 0 ≤ L i)
    (hPres : ∀ a : MappingClass P M,
      MeasurePreserving (move P L (actualBorderedInversePrecompositionAction P L M) a)
        (markedFNMeasure F) (markedFNMeasure F)) :
    ∃ μ : Measure (Moduli P L),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P L M) μ) :=
  exists_orbifoldMeasureCharts_of_properlyDiscontinuous
    (actualBorderedInversePrecompositionAction P L M) F
    (actual_fixed_bordered_marking_properlyDiscontinuous F M hL) hPres

end WP.V5.Local.BorderedSource
