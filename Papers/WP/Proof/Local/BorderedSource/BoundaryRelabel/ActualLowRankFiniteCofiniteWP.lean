import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLowRankMarkedWP
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold

/-! The finite original cofinite WP quotient in rank at most one. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "m" => pantsDimension g n

include l in
/-- The original zero-slice WP quotient of rank at most one has finite,
positive mass and its normalized probability under physical FN charts. -/
theorem exists_actual_rank_at_most_one_finite_cofinite_WP
    (hRank : m ≤ 1) {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P)
    (C : ∀ E : ReferencePants R P g, MeasurablePhysicalFNCoordinates E (fun _ => 0)) :
    ∃ μ : Measure (FN.UnmarkedClass P),
      Nonempty (WPSource.OrbifoldMeasureCharts P
        (WP.V5.Local.BorderedWP.cofiniteCoordinatesOfActualZeroSlice F) M
        (WPSource.actualInversePrecompositionAction P M) (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
  exists_actual_finite_cofinite_WP l F M C (actual_rank_at_most_one_reference_pants_paths l hRank D)

end WP.V5.BoundaryRelabelProposal
