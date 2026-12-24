import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingCyclicMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredPeriodHilbertReadout

/-! The actual positive waist preserves the original full signed area
and its exact one-to-one angular period in the Hilbert representation. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- The original complete positive-waist model has an onto Hilbert
isometry to its true fixed signed measured period. -/
theorem exists_actual_positive_marked_period_hilbert (s : ℝ) (hs : 0 < s)
    [DiscreteTopology (Subgroup.zpowers (literalPinchingMarkedWord s))]
    [IsCancelSMul (Subgroup.zpowers (literalPinchingMarkedWord s)) ℍ] :
    let H := Subgroup.zpowers (literalPinchingMarkedWord s)
    let q (p : ℝ × ℝ) := OrbitSurface.projection H (literalPositivePinchingPoint s hs p.1 p.2)
    ∃ E : Lp ℂ 2 (OrbitSurface.area H) →ₗᵢ[ℂ] Lp ℂ 2 literalPinchingFullArea,
      Function.Surjective E ∧ ∀ f : Lp ℂ 2 (OrbitSurface.area H),
        E f =ᵐ[literalPinchingFullArea] f ∘ q := by
  intro H q
  let E : (ℝ × ℝ) ≃ₜ ℍ := (pinchingAreaHomeomorph s hs.ne').symm.trans
    ((physicalFermiHomeomorph s hs.ne').trans
      (Homeomorph.smul (literalPositivePinchingFermiFrame s hs)))
  have hq : Continuous q := (OrbitSurface.continuous_projection H).comp E.continuous
  have hμ : (volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell = literalPinchingFullArea := by
    unfold cyclicFullFermiCell literalPinchingFullArea
    change ((volume : Measure ℝ).prod volume).restrict _ = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  obtain ⟨hIn,hSurj,hQM⟩ := actual_literal_positive_pinching_cyclic_area s hs
  rw [← hμ]
  exact exists_measured_period_hilbert_readout volume (OrbitSurface.area H) cyclicFullFermiCell
    (MeasurableSet.univ.prod measurableSet_Ico) q hq.continuousOn hIn hSurj hQM

end WP.V5.Spectral.SchulzeExact
