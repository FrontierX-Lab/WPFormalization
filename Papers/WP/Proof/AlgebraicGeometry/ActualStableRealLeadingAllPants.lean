import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnRecursion

/-! Every reference pants decomposition gives the original marked measure on this fixed slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers

abbrev Source (S : Fixed) := actualWPReference S.g S.n S.hs
abbrev Decomposition (S : Fixed) := ReferencePants (Source S) S.P S.g

theorem exists_chart (D : S.Decomposition) :
    Nonempty (BorderedWP.ClassicalFNCoordinates D S.L) := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  exact exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l D R₃ P₃ D₃ S.L S.hp
    (actual_reference_mixed_slice_retains_raw_physical_twist D)
    (actual_reference_mixed_length_sections D S.hp)

theorem all_pants {D : S.Decomposition} (F : BorderedWP.ClassicalFNCoordinates D S.L) :
    S.μ = BorderedWP.markedFNMeasure F := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hh (K : S.Decomposition) : Nonempty (MeasurablePhysicalFNCoordinates K S.L) :=
    (exists_chart K).map .ofClassical
  have he := actual_reference_geometric_pants_paths_lift l hh
    (actual_geometric_reference_pants_paths l (actualWPPants S.g S.n S.hs) D)
    (.ofClassical S.F) (.ofClassical F)
  exact actual_unordered_pants_path_preserves_marked_measure l he

theorem chart_preserving {D : S.Decomposition} (F : BorderedWP.ClassicalFNCoordinates D S.L) :
    MeasurePreserving F.chart S.μ (positiveCoordinateMeasure S.g S.n) := by
  have h : MeasurePreserving F.chart.symm (positiveCoordinateMeasure S.g S.n) S.μ :=
    ⟨F.chart.symm.continuous.measurable,(all_pants F).symm⟩
  exact MeasurePreserving.symm F.chart.symm.toMeasurableEquiv h

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
