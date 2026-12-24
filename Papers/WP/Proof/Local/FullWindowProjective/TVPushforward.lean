import Papers.WP.Proof.Local.FullWindowProjective.PrimitiveDecoder
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport WP.V5.Local.Factorial.TVProof
open WP.V5.Local.TupleIntegral

theorem event_tv_map_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : E → F) (hf : Measurable f) :
    totalVariationDistance (μ.map f) (ν.map f) ≤ totalVariationDistance μ ν := by
  apply totalVariationDistance_le
  intro s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hf hs]
  exact event_le_totalVariationDistance μ ν (f ⁻¹' s) (hs.preimage hf)

theorem primitive_law_full_window_pushforward (ρ : Measure SurfaceGroup) (N : ℕ) :
    (ρ.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))).map (primitiveFullDecoder N)=
      ρ.map (fun Γ => actualFullWindow Γ N) := by
  rw [Measure.map_map (measurable_primitiveFullDecoder N)
    (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N : ℝ))]
  congr 1
  funext Γ
  exact primitive_decoder_recovers_actual_window Γ N

theorem full_window_tv_le_primitive_tv (ρ σ : Measure SurfaceGroup)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (N : ℕ) :
    totalVariationDistance (ρ.map (fun Γ => actualFullWindow Γ N))
        (σ.map (fun Γ => actualFullWindow Γ N)) ≤
      totalVariationDistance (ρ.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        (σ.map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) := by
  rw [←primitive_law_full_window_pushforward ρ N,←primitive_law_full_window_pushforward σ N]
  exact event_tv_map_le _ _ _ (measurable_primitiveFullDecoder N)

/-- A Cauchy ESTIMATE remains an explicit hypothesis; this theorem transports
it through the genuine decoder without constructing or assuming a limit law. -/
theorem full_window_cauchy_of_primitive_cauchy (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (N : ℕ)
    (hρ : ∀ ε : ℝ,0<ε→∃ K : ℕ,∀ k l : ℕ,K≤k→K≤l→
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))<ε) :
    ∀ ε : ℝ,0<ε→∃ K : ℕ,∀ k l : ℕ,K≤k→K≤l→
      totalVariationDistance ((ρ k).map (fun Γ => actualFullWindow Γ N))
        ((ρ l).map (fun Γ => actualFullWindow Γ N))<ε := by
  intro ε hε
  obtain ⟨K,hK⟩:=hρ ε hε
  exact ⟨K,fun k l hk hl => (full_window_tv_le_primitive_tv (ρ k) (ρ l) N).trans_lt (hK k l hk hl)⟩

end WP.V5.Local.WindowProjective
