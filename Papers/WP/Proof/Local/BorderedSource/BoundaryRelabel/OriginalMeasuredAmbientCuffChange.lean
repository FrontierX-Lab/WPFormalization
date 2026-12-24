import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance

/-! The measured elementary move compares the two original ambient
physical FN charts with their common native cuff traces and orbit words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource

/-- The actual marked WP measure is the same on both physical ambient
charts once the two changed lengths are read by the same native quartet. -/
theorem original_measurable_ambient_changed_cuff_measure
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {D E : ReferencePants R P g} (i : Fin (pantsDimension g n))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (x y z : Deck R.val)
    (hxy : x*y = (D.axis i).deck ∨ x*y = (D.axis i).deck⁻¹)
    (hyz : y*z = (E.axis i).deck ∨ y*z = (E.axis i).deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D.axis i) (D.sides i).left ∧
      z ∈ componentStabilizer (D.axis i) (D.sides i).right) ∨
      (y ∈ componentStabilizer (D.axis i) (D.sides i).right ∧
        z ∈ componentStabilizer (D.axis i) (D.sides i).left))
    (hSidesB : (y ∈ componentStabilizer (E.axis i) (E.sides i).left ∧
      x ∈ componentStabilizer (E.axis i) (E.sides i).right) ∨
      (y ∈ componentStabilizer (E.axis i) (E.sides i).right ∧
        x ∈ componentStabilizer (E.axis i) (E.sides i).left))
    (hAy : ¬ Commute (D.axis i).deck y) (hAz : ¬ Commute (D.axis i).deck z)
    (hBx : ¬ Commute (E.axis i).deck x) (hBy : ¬ Commute (E.axis i).deck y) : C₀.measure = C₁.measure := by
  have hRep (p : PositiveFNDomain g n) : ∃ rho : BorderedWP.MarkedRepresentation P L,
      C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    obtain ⟨rho,h⟩ := Quot.exists_rep (C₀.chart.symm p)
    exact ⟨rho,(congrArg C₀.chart h).trans (C₀.chart.apply_symm_apply p)⟩
  refine measurable_physical_changed_cuff_preserves_marked_measure l C₀ C₁ i ?_ ?_
    x y z hxy hyz hSidesA hSidesB hAy hAz hBx hBy
  · dsimp only
    intro p j
    obtain ⟨rho,rfl⟩ := hRep p
    change (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass rho)))).val.1 j.val = _
    rw [C₀.chart.symm_apply_apply,C₁.actualLength]
    exact ((original_same_trace_measurable_chart_reads_physical_cuff l C₀ j.val j.val (hTrace j)).1 rho).symm
  · dsimp only
    intro p j t
    obtain ⟨rho,rfl⟩ := hRep p
    obtain ⟨tau,hTau⟩ := C₀.physicalTwists rho j.val t
    rw [←C₀.actualTwist rho tau j.val t hTau]
    change C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass tau))) =
      borderedFNTwistCoordinate j.val (C₁.chart (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass rho)))) t
    rw [C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply]
    exact (original_same_trace_measurable_chart_reads_physical_cuff l C₁ j.val j.val (hTrace j).symm).2 rho tau t hTau

#print axioms original_measurable_ambient_changed_cuff_measure

end WP.V5.BoundaryRelabelProposal
