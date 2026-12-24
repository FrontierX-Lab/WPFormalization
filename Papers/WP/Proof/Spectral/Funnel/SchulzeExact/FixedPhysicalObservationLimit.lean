import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactTransportedNorm
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! A jointly continuous compact physical readout converges strongly in
the fixed measured torus chart used by the actual localized resolvent. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving.ActualOperator

/-- The genuine fixed-chart observation is continuous in its Hilbert norm
as soon as its physical compact profiles are jointly continuous. -/
theorem fixed_physical_chart_readout_continuousOn {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] {B : Set P} (hB : IsCompact B)
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ) {K : Set ℂ} (hK : IsCompact K)
    (hSub : physicalHalfOpenSquare c δ ⊆ K) (F : P → ℂ → ℂ)
    (hF : ContinuousOn (Function.uncurry F) (B ×ˢ K))
    (hZero : ∀ p ∈ B, ∀ z ∈ K, z ∉ physicalHalfOpenSquare c δ → F p z = 0)
    (U : P → Lp ℂ 2 squareTorusMeasure)
    (hU : ∀ p ∈ B, U p =ᵐ[squareTorusMeasure]
      F p ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) : ContinuousOn U B := by
  intro p₀ hp₀
  let S := physicalHalfOpenSquare c δ
  let J := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let α : ℝ := (δ ^ 2)⁻¹
  let τ : ℝ≥0∞ := ENNReal.ofReal α
  let μ := volume.restrict S
  let m := squareTorusMeasure
  let G (p : P) (z : ℂ) := F p z - F p₀ z
  have hS := measurableSet_physicalHalfOpenSquare c δ hδ
  have hJ : MeasurePreserving J m (τ • μ) :=
    (measurePreserving_affinePhysicalSquare c δ hδ).comp measurePreserving_compactTorusSquareReadout
  have hF₀ : ContinuousOn (F p₀) K := hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => ⟨hp₀,h⟩)
  have hG : ContinuousOn (Function.uncurry G) (B ×ˢ K) :=
    (hF.sub (hF₀.comp continuous_snd.continuousOn (fun _ h => h.2))).congr (fun _ _ => rfl)
  have hNorm (p : P) (hp : p ∈ B) : ‖U p - U p₀‖ = Real.sqrt (∫ z in K, α * ‖G p z‖ ^ 2) := by
    let x := U p - U p₀
    have hx : x =ᵐ[m] G p ∘ J := by
      filter_upwards [Lp.coeFn_sub (U p) (U p₀),hU p hp,hU p₀ hp₀] with z hz ha hb
      rw [hz]
      exact congrArg₂ (fun a b : ℂ => a - b) ha hb
    have hxN : ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 ∂m := by
      simpa only [Lp.toLp_coeFn] using complexLp_norm_sq_eq_integral (Lp.memLp x)
    have hCont : ContinuousOn (fun z => ‖G p z‖ ^ 2) K :=
      ((hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hp,h⟩)).norm).pow 2
    have hMeas : AEStronglyMeasurable (fun z => ‖G p z‖ ^ 2) μ :=
      (hCont.mono hSub).aestronglyMeasurable hS
    have hNormSq : ‖x‖ ^ 2 = ∫ z in K, α * ‖G p z‖ ^ 2 := by
      calc
        _ = ∫ z, ‖G p (J z)‖ ^ 2 ∂m := by
          rw [hxN]
          apply integral_congr_ae
          filter_upwards [hx] with z hz
          rw [hz]
          rfl
        _ = ∫ z, ‖G p z‖ ^ 2 ∂(τ • μ) := by
          have hMap : AEStronglyMeasurable (fun z => ‖G p z‖ ^ 2) (Measure.map J m) :=
            hJ.map_eq.symm ▸ hMeas.mono_ac Measure.smul_absolutelyContinuous
          have hIntegral := integral_map (μ := m) (φ := J) (f := fun z => ‖G p z‖ ^ 2)
            hJ.measurable.aemeasurable hMap
          rw [hJ.map_eq] at hIntegral
          exact hIntegral.symm
        _ = ∫ z in S, α * ‖G p z‖ ^ 2 := by
          rw [integral_smul_measure,integral_const_mul,ENNReal.toReal_ofReal (by positivity)]
          rfl
        _ = _ := by
          rw [← integral_indicator hS,← integral_indicator hK.isClosed.measurableSet]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro z
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz,indicator_of_mem (hSub hz)]
          · rw [indicator_of_notMem hz]
            by_cases hzK : z ∈ K
            · rw [indicator_of_mem hzK]
              simp [G,hZero p hp z hzK hz,hZero p₀ hp₀ z hzK hz]
            · rw [indicator_of_notMem hzK]
    change ‖x‖ = _
    rw [← hNormSq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hCont := compact_transported_residual_norm_continuousOn hB hK G (fun _ _ => α)
    (fun p => ‖U p - U p₀‖) hG continuousOn_const hNorm
  have hT : Tendsto (fun p => ‖U p - U p₀‖) (𝓝[B] p₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hCont p₀ hp₀).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hT ε hε] with p hp
  simpa only [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hp

end WP.V5.Spectral.SchulzeExact
