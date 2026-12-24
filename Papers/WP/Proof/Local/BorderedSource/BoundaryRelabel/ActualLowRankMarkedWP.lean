import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameSpectatorPantsPaths

/-! The original geometric paths and marked WP invariance in rank at most one. -/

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

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "m" => pantsDimension g n

/-- All original reference pants in ranks zero and one are connected
by the actual geometric moves. -/
theorem actual_rank_at_most_one_reference_pants_paths
    (hRank : m ≤ 1) (D E : ReferencePants R P g) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  by_cases h : m = 0
  · exact actual_rank_zero_reference_pants_paths l h D E
  · exact actual_rank_one_reference_pants_paths l (by omega) D E

include l

/-- The actual Fenchel--Nielsen marked WP measure is invariant for
rank-zero and rank-one original types, using their physical charts. -/
theorem actual_rank_at_most_one_marked_WP_invariant
    (hRank : m ≤ 1) {D : ReferencePants R P g} {L : Fin n → ℝ}
    (c : BorderedWP.ClassicalFNCoordinates D L) (M : GeometricMarkingGroup P)
    (hCharts : ∀ E : ReferencePants R P g, Nonempty (MeasurablePhysicalFNCoordinates E L)) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (BorderedWP.actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure c) (BorderedWP.markedFNMeasure c) :=
  actual_marked_WP_invariant_of_reference_geometric_pants_paths l c M hCharts
    (fun _ E _ => actual_rank_at_most_one_reference_pants_paths l hRank D E)

end WP.V5.BoundaryRelabelProposal
