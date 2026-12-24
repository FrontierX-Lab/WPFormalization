import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualFixedFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldLocalFiniteMeasure

/-! Genuine fixed physical coordinates and uniqueness of the actual WP
orbifold measure for different reference pants systems on the same source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers

/-- Every fixed actual labelled boundary vector and reference pants
system have genuine original physical FN coordinates. -/
theorem exists_actual_reference_fixed_FN_coordinates
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P g) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.ClassicalFNCoordinates D L) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  exact exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l D R₃ P₃ D₃ L hL
    (actual_reference_mixed_slice_retains_raw_physical_twist D)
    (actual_reference_mixed_length_sections D hL)

/-- Genuine physical FN charts attached to two different references
induce the same original orbifold WP measure on their common fixed slice. -/
theorem actual_reference_fixed_WP_measure_unique
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (M : GeometricMarkingGroup P)
    {F : BorderedWP.ClassicalFNCoordinates D L} {F' : BorderedWP.ClassicalFNCoordinates E L}
    {ν ν' : Measure (BorderedWP.Moduli P L)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M
      (BorderedWP.actualBorderedInversePrecompositionAction P L M) ν)
    (O' : BorderedWP.OrbifoldMeasureCharts P F' M
      (BorderedWP.actualBorderedInversePrecompositionAction P L M) ν') : ν = ν' := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hChart (K : ReferencePants R P g) : Nonempty (MeasurablePhysicalFNCoordinates K L) :=
    (exists_actual_reference_fixed_FN_coordinates K L hL).map .ofClassical
  have hPath := actual_reference_geometric_pants_paths_lift l hChart
    (actual_geometric_reference_pants_paths l D E) (.ofClassical F) (.ofClassical F')
  exact BorderedWP.orbifoldMeasureCharts_measure_eq O O'
    (actual_unordered_pants_path_preserves_marked_measure l hPath).symm

end WP.V5.GenuineChildCut
