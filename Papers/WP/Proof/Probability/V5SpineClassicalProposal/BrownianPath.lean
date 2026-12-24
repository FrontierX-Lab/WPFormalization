import Papers.WP.Proof.Probability.V5SpineClassicalProposal.J1Carrier
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.BrownianMotion.Basic

/-! Realize the Brownian limit in the literal càdlàg path carrier. -/

noncomputable section

namespace WP.Probability.SpineClassicalProposal

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A real Brownian motion canonically gives the required scaled path on
the unit time interval, with a single null set for all time coordinates. -/
theorem exists_ae_brownianPath {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B ν) (σ : ℝ) :
    ∃ Z : Ω → Path, AEMeasurable Z ν ∧
      ∀ᵐ ω ∂ν, ∀ t : Time, (Z ω).val t = σ * B ⟨t.val, t.property.1⟩ ω := by
  classical
  let readTime (t : Time) : ℝ≥0 := ⟨t.val, t.property.1⟩
  have hReadTime : Continuous readTime := continuous_subtype_val.subtype_mk _
  let Y (ω : Ω) : C(Time, ℝ) :=
    if h : Continuous (B · ω) then
      ⟨fun t => σ * B (readTime t) ω, continuous_const.mul (h.comp hReadTime)⟩
    else 0
  have hEval : ∀ᵐ ω ∂ν, ∀ t : Time, Y ω t = σ * B (readTime t) ω := by
    filter_upwards [hB.cont] with ω hω t
    simp [Y, hω]
  have hY : NullMeasurable Y ν := by
    change @Measurable (NullMeasurableSpace Ω ν) C(Time, ℝ) _ _ Y
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have ht : AEMeasurable (fun ω => Y ω t) ν :=
      ((hB.aemeasurable (readTime t)).const_mul σ).congr (hEval.mono fun _ h => (h t).symm)
    exact ht.nullMeasurable.measurable'
  let forget (f : C(Time, ℝ)) : Path := ⟨f, f.continuous.isCadlag⟩
  have hForget : Measurable forget := by
    change @Measurable _ _ _ (MeasurableSpace.comap Path.val inferInstance) _
    exact measurable_comap_iff.mpr (measurable_pi_iff.mpr fun t =>
      ContinuousMap.measurable_eval t)
  exact ⟨forget ∘ Y, hForget.comp_aemeasurable hY.aemeasurable, hEval⟩

end WP.Probability.SpineClassicalProposal
