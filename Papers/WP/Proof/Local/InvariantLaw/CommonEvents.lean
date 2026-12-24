import Papers.WP.Proof.Local.PrimitiveRecovery.WindowMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.InvariantLaw
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective
variable {E : Type*} [MeasurableSpace E]

/-- Two independently approximating sequences with the SAME scalar event
reference become TV-close; no reference measure/process is presupposed. -/
theorem common_event_reference_implies_cross_tv_zero
    (μ ν : ℕ → Measure E) [∀ k, IsFiniteMeasure (μ k)] [∀ k, IsFiniteMeasure (ν k)]
    (L : Set E → ℝ)
    (hμ : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ S : Set E, MeasurableSet S → |(μ k S).toReal-L S|<ε)
    (hν : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ S : Set E, MeasurableSet S → |(ν k S).toReal-L S|<ε) :
    Tendsto (fun k => totalVariationDistance (μ k) (ν k)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (totalVariationDistance_nonneg (μ k) (ν k))
  · intro ε hε
    obtain ⟨Kμ,hKμ⟩ := hμ (ε/4) (by linarith)
    obtain ⟨Kν,hKν⟩ := hν (ε/4) (by linarith)
    apply eventually_atTop.mpr
    refine ⟨max Kμ Kν,fun k hk => ?_⟩
    have hb : totalVariationDistance (μ k) (ν k)≤ε/2 := by
      apply totalVariationDistance_le
      intro S hS
      have h := abs_sub_le (μ k S).toReal (L S) (ν k S).toReal
      have h₁ := hKμ k ((le_max_left _ _).trans hk) S hS
      have h₂ := hKν k ((le_max_right _ _).trans hk) S hS
      rw [abs_sub_comm (L S)] at h
      linarith
    exact hb.trans_lt (by linarith)

/-- Actual limits of cross-close finite-measure sequences agree. -/
theorem cross_tv_limits_equal (μ ν : ℕ → Measure E) (η θ : Measure E)
    [∀ k, IsFiniteMeasure (μ k)] [∀ k, IsFiniteMeasure (ν k)]
    [IsFiniteMeasure η] [IsFiniteMeasure θ]
    (hμ : Tendsto (fun k => totalVariationDistance (μ k) η) atTop (𝓝 0))
    (hν : Tendsto (fun k => totalVariationDistance (ν k) θ) atTop (𝓝 0))
    (hc : Tendsto (fun k => totalVariationDistance (μ k) (ν k)) atTop (𝓝 0)) : η=θ := by
  have ht : Tendsto (fun k => totalVariationDistance (μ k) θ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
      (fun k => event_tv_triangle (μ k) (ν k) θ) (by simpa only [zero_add] using hc.add hν)
  exact event_tv_limit_unique μ η θ hμ ht

end WP.V5.Local.InvariantLaw
