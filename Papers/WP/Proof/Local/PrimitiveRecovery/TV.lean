import Papers.WP.Proof.Local.PrimitiveRecovery.Decoder
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.PrimitiveRecovery
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective WP.V5.Local.Factorial.TVProof

theorem primitive_law_from_full_window (ρ : Measure SurfaceGroup) (N : ℕ)
    (R : ℝ) (hRN : R≤(N : ℝ)) :
    (ρ.map (fun Γ => actualFullWindow Γ N)).map (fullPrimitiveDecoder R)=
      ρ.map (fun Γ => primitiveConfigurationExact Γ R) := by
  rw [Measure.map_map (measurable_fullPrimitiveDecoder R) (measurable_actual_full_window N)]
  congr 1
  funext Γ
  exact fullPrimitiveDecoder_recovers_actual Γ N R hRN

/-- Original primitive-window TV is genuinely controlled by the actual full
window, for EVERY real radius with R<=N, not just integer primitive windows. -/
theorem primitive_window_tv_le_full_window_tv (ρ σ : Measure SurfaceGroup)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (N : ℕ) (R : ℝ) (hRN : R≤(N : ℝ)) :
    totalVariationDistance (ρ.map (fun Γ => primitiveConfigurationExact Γ R))
        (σ.map (fun Γ => primitiveConfigurationExact Γ R)) ≤
      totalVariationDistance (ρ.map (fun Γ => actualFullWindow Γ N))
        (σ.map (fun Γ => actualFullWindow Γ N)) := by
  rw [←primitive_law_from_full_window ρ N R hRN,←primitive_law_from_full_window σ N R hRN]
  exact event_tv_map_le _ _ _ (measurable_fullPrimitiveDecoder R)

/-- The already constructed actual group law therefore has the ORIGINAL
primitive-process window limits. No independent candidate process is inserted. -/
theorem actual_primitive_windows_tv_converge (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (ht : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R))
      (η.map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_ge R
  exact squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => primitive_window_tv_le_full_window_tv (ρ k) η N R hN) (ht N)
end WP.V5.Local.PrimitiveRecovery
