import Papers.WP.Proof.RandomGeometry.V5BrownianLikelihood

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace WP.V5.RootMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The final root-law step of v5 Appendix K. The constants may diverge as the
cutoff error tends to zero; no uniform bound in the cutoff is used. -/
theorem absolutelyContinuous_of_approx_domination
    (oldRoot newRoot : Measure Ω) [IsFiniteMeasure oldRoot]
    (hdom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : Set Ω, MeasurableSet s →
      oldRoot.real s ≤ C * newRoot.real s + ε) : oldRoot ≪ newRoot := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnew
  apply (measureReal_eq_zero_iff (μ := oldRoot)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC⟩ := hdom ε hε
  simpa only [Measure.real, hnew, ENNReal.toReal_zero, mul_zero, zero_add] using hC s hs

/-- Application to the actual exponential old-cusp-depth error. This statement
does not construct regularization or assume parabolicity of the desired old law. -/
theorem absolutelyContinuous_of_cutoff_domination
    (oldRoot newRoot : Measure Ω) [IsFiniteMeasure oldRoot]
    (errors : ℕ → ℝ) (herrors : Tendsto errors atTop (𝓝 0))
    (constants : ℕ → ℝ)
    (hdom : ∀ n s, MeasurableSet s →
      oldRoot.real s ≤ constants n * newRoot.real s + errors n) :
    oldRoot ≪ newRoot := by
  apply absolutelyContinuous_of_approx_domination
  intro ε hε
  have he : ∀ᶠ n in atTop, errors n < ε := (tendsto_order.1 herrors).2 ε hε
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨constants n, fun s hs ↦ (hdom n s hs).trans (by linarith [hn])⟩

/-- Any almost-sure conformal property of the limiting new-root law transfers
to the old-area-root law once the proved domination has been instantiated. -/
theorem ae_property_of_cutoff_domination
    (oldRoot newRoot : Measure Ω) [IsFiniteMeasure oldRoot]
    (errors : ℕ → ℝ) (herrors : Tendsto errors atTop (𝓝 0))
    (constants : ℕ → ℝ)
    (hdom : ∀ n s, MeasurableSet s →
      oldRoot.real s ≤ constants n * newRoot.real s + errors n)
    (property : Ω → Prop) (hproperty : ∀ᵐ ω ∂newRoot, property ω) :
    ∀ᵐ ω ∂oldRoot, property ω :=
  (absolutelyContinuous_of_cutoff_domination oldRoot newRoot errors herrors constants hdom).ae_le
    hproperty

end WP.V5.RootMeasure
