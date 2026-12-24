import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutHigherIntersection

/-! The original geometric A/S connectivity supplies all chart covariance
paths for the canonical full geometric marking group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.V5.Local.CutTree (IsSimpleCut)
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "M" => actualGeometricMarkingGroup P

include l in
/-- The canonical full geometric marking action preserves the physical
WP measure once the actual per-reference physical FN charts are supplied. -/
theorem actual_original_reference_marked_WP_invariant {L : Fin n → ℝ}
    (F : BorderedWP.ClassicalFNCoordinates D L)
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E L) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) :=
  actual_marked_WP_invariant_of_reference_geometric_pants_paths l F M (fun E => ⟨C E⟩)
    (fun _ E _ => actual_geometric_reference_pants_paths l D E)

include l in
/-- The literal bordered original quotient for the full geometric marking
group has a finite positive WP measure and its normalized probability. -/
theorem exists_actual_connected_reference_finite_bordered_WP
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) (F : BorderedWP.ClassicalFNCoordinates D L)
    (C₀ : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E L)
    (bound : ℝ) (hUniform : ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ a : Fin (pantsDimension g n) → PSLAxis R.val, IsSimpleCut R.val a ∧
        ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ bound) :
    ∃ ν : Measure (BorderedWP.Moduli P L),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F M
        (actualBorderedInversePrecompositionAction P L M) ν) ∧
      0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) :=
  exists_actual_finite_fixed_bordered_WP l hL F M C₀ C
    (actual_geometric_reference_pants_paths l D) bound hUniform

include l in
/-- The literal cofinite original quotient for the full geometric marking
group has a finite positive WP measure and its normalized probability. -/
theorem exists_actual_connected_reference_finite_cofinite_WP
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0))
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0)) :
    ∃ μ : Measure (FN.UnmarkedClass P),
      Nonempty (WPSource.OrbifoldMeasureCharts P (cofiniteCoordinatesOfActualZeroSlice F) M
        (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
  exists_actual_finite_cofinite_WP l F M C (actual_geometric_reference_pants_paths l D)

end WP.V5.GenuineChildCut
