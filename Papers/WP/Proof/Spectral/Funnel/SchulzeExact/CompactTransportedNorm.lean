import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Compact transport reduces the norm of a genuine shifted residual to
a continuous weighted integral over a fixed physical chart. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem compact_chart_integral_continuousOn {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] {V : Set P} (hV : IsCompact V)
    {K : Set ℂ} (hK : IsCompact K) (F : P → ℂ → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (V ×ˢ K)) :
    ContinuousOn (fun p => ∫ z in K, F p z) V := by
  obtain ⟨M,hM⟩ := (hV.prod hK).exists_bound_of_continuousOn hF
  let μ : Measure ℂ := volume.restrict K
  have hKm := hK.isClosed.measurableSet
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := (volume : Measure ℂ))⟩
  have hVert (p : P) (hp : p ∈ V) : ContinuousOn (F p) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hp,hz⟩)
  have hHoriz (z : ℂ) (hz : z ∈ K) : ContinuousOn (fun p => F p z) V :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun p hp => ⟨hp,hz⟩)
  intro p hp
  apply continuousWithinAt_of_dominated (μ := μ) (bound := fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hVert r hr).aestronglyMeasurable hKm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_restrict_mem hKm] with z hz
    exact hM (r,z) ⟨hr,hz⟩
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem hKm] with z hz
    exact hHoriz z hz p hp

/-- Pointwise joint continuity of the transported graph residual and of
the physical density gives continuity of its actual weighted norm once
the original charts identify that norm with the fixed-cell integral. -/
theorem compact_transported_residual_norm_continuousOn {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] {V : Set P} (hV : IsCompact V)
    {K : Set ℂ} (hK : IsCompact K) (r : P → ℂ → ℂ) (ρ : P → ℂ → ℝ) (N : P → ℝ)
    (hR : ContinuousOn (Function.uncurry r) (V ×ˢ K))
    (hρ : ContinuousOn (Function.uncurry ρ) (V ×ˢ K))
    (hNorm : ∀ p ∈ V, N p = Real.sqrt (∫ z in K, ρ p z * ‖r p z‖ ^ 2)) :
    ContinuousOn N V := by
  have hF : ContinuousOn (Function.uncurry (fun p z => ρ p z * ‖r p z‖ ^ 2)) (V ×ˢ K) :=
    (hρ.mul (hR.norm.pow 2)).congr (fun _ _ => rfl)
  have h := compact_chart_integral_continuousOn hV hK _ hF
  exact (Real.continuous_sqrt.comp_continuousOn h).congr hNorm

end WP.V5.Spectral.SchulzeExact
