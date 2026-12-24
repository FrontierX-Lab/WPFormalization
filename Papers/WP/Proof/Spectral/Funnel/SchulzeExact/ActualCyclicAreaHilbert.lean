import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicAreaData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFixedPeriodEmbedding
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredPeriodHilbertReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FixedCellKernelTransfer

/-! The same original measured period identifies the active and fixed
signed Hilbert spaces, with the prescribed zero extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel

/-- The complete model produces an onto isometry on the active cell and
an isometry to the common signed period read by exact zero extension. -/
theorem ActualCyclicAreaData.exists_actual_period_isometries
    {H : Subgroup SL(2, ℝ)} [DiscreteTopology H] [IsCancelSMul H ℍ]
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (P : ActualCyclicAreaData H p U) :
    let μ := literalPinchingFullArea
    let W := U ×ˢ (univ : Set ℝ)
    let ν := OrbitSurface.area H
    let q := OrbitSurface.projection H ∘ p
    ∃ E : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict W), Function.Surjective E ∧
      (∀ f : Lp ℂ 2 ν, E f =ᵐ[μ.restrict W] f ∘ q) ∧
      ∃ I : Lp ℂ 2 (μ.restrict W) →ₗᵢ[ℂ] Lp ℂ 2 μ,
        (∀ f : Lp ℂ 2 (μ.restrict W), I f =ᵐ[μ] W.indicator f) ∧
        let F := I.comp E
        (∀ f : Lp ℂ 2 ν, F f =ᵐ[μ] W.indicator (f ∘ q)) ∧
        ∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, x ∉ W → f x = 0) →
          F (F.toContinuousLinearMap.adjoint f) = f := by
  intro μ W ν q
  let Z := U ×ˢ Ico (0 : ℝ) 1
  have hWR : μ.restrict W = μ.restrict Z := by
    unfold μ W Z literalPinchingFullArea
    rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ico,inter_self]
  have hS : Z ⊆ W := prod_mono subset_rfl (subset_univ _)
  have hM := P.periodMeasure
  rw [show (literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))) = μ.restrict W from rfl,hWR] at hM
  have hQC : ContinuousOn q Z := (OrbitSurface.continuous_projection H).comp_continuousOn
    (P.chartContinuous.mono hS)
  obtain ⟨E,hE,hER⟩ : ∃ E : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict W),
      Function.Surjective E ∧ (∀ f : Lp ℂ 2 ν, E f =ᵐ[μ.restrict W] f ∘ q) := by
    rw [hWR]
    exact exists_measured_period_hilbert_readout μ ν Z (P.activeMeasurable.prod measurableSet_Ico)
      q hQC P.periodInjective P.periodCover hM
  have hW : MeasurableSet W := P.activeMeasurable.prod MeasurableSet.univ
  obtain ⟨I,hI⟩ := exists_fixed_cell_zero_extension μ W hW
  let F := I.comp E
  refine ⟨E,hE,hER,I,hI,?_,?_⟩
  · intro f
    have hR := (ae_restrict_iff' hW).mp (hER f)
    filter_upwards [hI (E f),hR] with x hx h
    change I (E f) x = _
    rw [hx]
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW,indicator_of_mem hxW,h hxW]
    · rw [indicator_of_notMem hxW,indicator_of_notMem hxW]
  · intro f hf
    have hEI (u : Lp ℂ 2 (μ.restrict W)) : E (E.toContinuousLinearMap.adjoint u) = u := by
      obtain ⟨v,rfl⟩ := hE u
      have h := congrArg (fun M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => M v) E.adjoint_comp_self
      exact congrArg E h
    change F (F.toContinuousLinearMap.adjoint f) = f
    have hAdj : F.toContinuousLinearMap.adjoint =
        E.toContinuousLinearMap.adjoint.comp I.toContinuousLinearMap.adjoint := by
      rw [show F.toContinuousLinearMap = I.toContinuousLinearMap.comp E.toContinuousLinearMap from rfl,
        ContinuousLinearMap.adjoint_comp]
    rw [hAdj]
    change I (E (E.toContinuousLinearMap.adjoint (I.toContinuousLinearMap.adjoint f))) = f
    rw [hEI]
    exact fixed_cell_zero_extension_adjoint_recover μ W hW I hI f hf

end WP.V5.Spectral.SchulzeExact
