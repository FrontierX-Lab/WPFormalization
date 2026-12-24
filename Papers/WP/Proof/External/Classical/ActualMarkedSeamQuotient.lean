import Papers.WP.Proof.External.Classical.ActualMarkedSeamCoordinates

/-! Present the given fixed-length orbifold measure in the form required
by the strip integration theorem. There is no independent quotient map,
measure, countability or section assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedWP
open Set MeasureTheory WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.External.HyperbolicPacking WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    {F : BorderedWP.ClassicalFNCoordinates D L} {M : GeometricMarkingGroup P}
    (C : BorderedWP.InversePrecompositionAction P L M)
    {ν : Measure (Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)

local notation "K" => MappingClass P M
local notation "X" => BorderedWP.MarkedClass P L

include O in
theorem seamQuotient_of_charts :
    let _ := C.action
    ∃ _ : Countable K, ∃ A : SeamQuotient K (BorderedWP.markedFNMeasure F) ν,
      A.proj = BorderedWP.forgetMarking P L := by
  let _ := C.action
  have hc : Countable K := by
    let _ : SecondCountableTopology X := F.chart.isEmbedding.secondCountableTopology
    let J := BorderedWP.actualStabilizer P L C (O.centre 0)
    let _ : Finite J := O.stabilizer_finite 0
    exact orbitChart_group_countable C.continuous (O.domain 0) (O.domain_open 0)
      ⟨O.centre 0, O.centre_mem 0⟩ J (O.invariant 0) (O.separated 0)
  obtain ⟨s, hs, he⟩ :=
    exists_measurable_mixed_marked_section_of_charts P L C F O
  let A : SeamQuotient K (BorderedWP.markedFNMeasure F) ν := {
    proj := BorderedWP.forgetMarking P L
    sectionMap := s
    proj_meas := BorderedWP.measurable_forgetMarking P L
    section_meas := hs
    rightInv := he
    orbits := C.orbit_fibres
    invariant := O.marked_invariant
    atlas := {
      domain := O.domain
      stabilizer := fun i => BorderedWP.actualStabilizer P L C (O.centre i)
      finite := O.stabilizer_finite
      measurable_domain := fun i => (O.domain_open i).measurableSet
      measurable_image := O.image_measurable
      invariant := O.invariant
      separated := O.separated
      cover := O.cover
      measure_eq := O.measure_eq } }
  exact ⟨hc, A, rfl⟩

end WP.V5.Local.BorderedWP
