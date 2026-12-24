import Papers.WP.Proof.External.Classical.ActualFullPhysicalSeamChart

/-! A common orbifold quotient with the same marking action determines
the full marked measure, including multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedWP

open Set MeasureTheory WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.External.HyperbolicPacking WP.V5.Local.WPSource
open scoped ENNReal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {M : GeometricMarkingGroup P}
    {C : BorderedWP.InversePrecompositionAction P L M}
    {F : BorderedWP.ClassicalFNCoordinates D L} {G : BorderedWP.ClassicalFNCoordinates E L}
    {ν : Measure (Moduli P L)}

theorem markedMeasure_eq_of_same_quotient
    (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)
    (U : BorderedWP.OrbifoldMeasureCharts P G M C ν) :
    BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure G := by
  let _ := C.action
  obtain ⟨hc, A, ha⟩ := seamQuotient_of_charts C O
  obtain ⟨_, B, hb⟩ := seamQuotient_of_charts C U
  have h : B.proj = A.proj := hb.trans ha.symm
  have hr : Function.RightInverse A.sectionMap B.proj := by rw [h]; exact A.rightInv
  ext s hs
  let w : BorderedWP.MarkedClass P L → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator hs
  have e := measuredOrbitCharts_lintegral_group_sum _ _ _ A.sectionMap A.proj_meas
    A.section_meas A.rightInv A.orbits A.invariant A.atlas w hw
  have e' := measuredOrbitCharts_lintegral_group_sum _ _ _ A.sectionMap B.proj_meas
    A.section_meas hr B.orbits B.invariant B.atlas w hw
  simpa only [w, lintegral_indicator hs, setLIntegral_one] using e.symm.trans e'

end WP.V5.Local.BorderedWP
