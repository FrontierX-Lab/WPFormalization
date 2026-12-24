import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.LawSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ReviewedGraftGeometry.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceOriginEscape.Unbounded

/-! OWN source-to-q a.e. realization: actual root-cell/ordinary-child support
and actual fixed-start Source label escape feed the ONE reviewed deterministic
BC realization. No across-seed Borel choice or Palm/area-law is inferred. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WP.V5.Brownian.BC.QInfiniteRealization
open Common VertexRoot GraftRealizationProposal ReviewedGraftGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local.Representation
open WP.Probability.SpineClassicalProposal

theorem actual_q_infinite_realization_ae :
    ∃ σ : ℝ,0<σ ∧
      ∀ (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            ∀ᵐ d ∂infiniteStarLaw S,
              ∃ R : GraftDevelopingRealization (infiniteGraftedData d),
                ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) ∧
                area (actualGraftGroup R.atlas R.holonomy) univ=∞ ∧
                R.isometry (graftedAreaRoot (infiniteGraftedData d) R.regular.metric)=
                  projection (actualGraftGroup R.atlas R.holonomy) d.2.1.2.2.2.val := by
  obtain ⟨σ,hσ,he⟩ := SourceOriginEscape.actual_source_labels_unbounded_below
  refine ⟨σ,hσ,?_⟩
  intro S ΩB _ νB _ B hB Z hZ hr
  have hE := he halfType S ΩB νB B hB Z hZ hr
  filter_upwards [actual_infiniteStarLaw_ae_seedSupport S hE] with d hd
  exact actual_infinite_graft_realization d hd.1 hd.2.1 hd.2.2

end WP.V5.Brownian.BC.QInfiniteRealization
