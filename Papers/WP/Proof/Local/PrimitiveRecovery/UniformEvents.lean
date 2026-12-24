import Papers.WP.Proof.Local.PrimitiveRecovery.TV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
namespace WP.V5.Local.PrimitiveRecovery
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
variable {E : Type*} [MeasurableSpace E]

/-- Elementary uniform-indicator handoff; L is a common scalar reference,
not a claimed measure or a new Source/result field. Its uniform approximation
premise remains the actual paper mean estimate to be proved. -/
theorem uniform_event_reference_implies_tv_cauchy (μ : ℕ → Measure E)
    [∀ k, IsFiniteMeasure (μ k)] (L : Set E → ℝ)
    (hL : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ S : Set E, MeasurableSet S → |(μ k S).toReal-L S|<ε) :
    ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance (μ k) (μ l)<ε := by
  intro ε hε
  obtain ⟨K,hK⟩ := hL (ε/4) (by linarith)
  refine ⟨K,fun k l hk hl => ?_⟩
  have hb : totalVariationDistance (μ k) (μ l)≤ε/2 := by
    apply totalVariationDistance_le
    intro S hS
    have h := abs_sub_le (μ k S).toReal (L S) (μ l S).toReal
    have h₁ := hK k hk S hS
    have h₂ := hK l hl S hS
    rw [abs_sub_comm (L S)] at h
    linarith
  exact hb.trans_lt (by linarith)
end WP.V5.Local.PrimitiveRecovery
