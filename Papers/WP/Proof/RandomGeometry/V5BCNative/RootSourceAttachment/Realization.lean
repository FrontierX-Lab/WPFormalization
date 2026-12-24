import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.Attachment
import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.Actual

/-! Genuine actual realization on the SAME complete-root/full-Source
product law. Existence is a.e.; no measurable choice of realization, new
root law, Palm identification or metric-ball conclusion is inserted. -/
noncomputable section
open scoped NNReal ENNReal
namespace WP.V5.Brownian.BC.RootSourceAttachment
open MeasureTheory ProbabilityTheory Set Common VertexRoot RootPrefixGeometry
open QInfiniteRealization GraftRealizationProposal WP.V5.Local.Representation
open WP.V5.Brownian.BC.Geometry WP.Probability.SpineClassicalProposal

lemma actual_complete_source_support_ae (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    ∀ᵐ p ∂infiniteCompleteDecorationLaw.prod S.probability,
      SeedSupport (attachSource p.1 p.2) := by
  have ha : ∀ᵐ d ∂(infiniteCompleteDecorationLaw.prod S.probability).map
      (fun p => attachSource p.1 p.2),SeedSupport d := by
    rw [actual_complete_source_attachment_law S]
    exact actual_infiniteStarLaw_ae_seedSupport S he
  exact ae_of_ae_map measurable_attachSource.aemeasurable ha

theorem actual_complete_source_realization_ae :
    ∃ σ : ℝ,0<σ ∧
      ∀ (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            ∀ᵐ p ∂infiniteCompleteDecorationLaw.prod S.probability,
              ∃ R : GraftDevelopingRealization (infiniteGraftedData (attachSource p.1 p.2)),
                ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) ∧
                area (actualGraftGroup R.atlas R.holonomy) univ=∞ ∧
                R.isometry (graftedAreaRoot (infiniteGraftedData (attachSource p.1 p.2)) R.regular.metric)=
                  projection (actualGraftGroup R.atlas R.holonomy) p.1.2.1.2.2.2.val := by
  obtain ⟨σ,hσ,hR⟩ := actual_q_infinite_realization_ae
  refine ⟨σ,hσ,?_⟩
  intro S ΩB _ νB _ B hB Z hZ hr
  have ha := hR S ΩB νB B hB Z hZ hr
  rw [←actual_complete_source_attachment_law S] at ha
  exact ae_of_ae_map measurable_attachSource.aemeasurable ha

end WP.V5.Brownian.BC.RootSourceAttachment
