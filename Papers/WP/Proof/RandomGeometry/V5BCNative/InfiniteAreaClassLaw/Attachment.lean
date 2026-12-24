import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Law
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceOriginEscape.Unbounded

/-! The original complete root decoration times the SAME full Source is
pushed into the genuine geometric class law; Source escape is discharged by
its existing OWN producer rather than hidden as a new probability field. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw
open Common VertexRoot RootPrefixGeometry QInfiniteRealization RootSourceAttachment
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.Probability.SpineClassicalProposal

def completeClassKernel (R : SupportedRealizations)
    (p : CompleteDecoration × Spine (Real.pi/2)) : Measure ProperGHP :=
  seedClassKernel R (attachSource p.1 p.2)

@[fun_prop] theorem measurable_completeClassKernel (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) : Measurable (completeClassKernel R) :=
  (measurable_seedClassKernel C R).comp measurable_attachSource

theorem actual_complete_source_class_law (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    (infiniteCompleteDecorationLaw.prod S.probability).bind (completeClassKernel R)=
      infiniteClassLaw R S := by
  rw [infiniteClassLaw_eq_bind C R S he,←actual_complete_source_attachment_law S]
  unfold Measure.bind
  erw [Measure.map_map (measurable_seedClassKernel C R) measurable_attachSource]
  rfl

theorem infiniteClassLaw_independent (C : QuotientClassicalGeometry)
    (R E : SupportedRealizations) (S : ClassicalSpineSource halfType) :
    infiniteClassLaw R S=infiniteClassLaw E S := by
  unfold infiniteClassLaw
  rw [supportedGraftClass_independent C R E]

/-- Ordinary deterministic geometry supplies normal realizations; all law
and actual-source support conclusions are OWN consequences, not fields. -/
theorem actual_infinite_class_law_exists (C : QuotientClassicalGeometry) :
    ∃ R : SupportedRealizations,∀ S : ClassicalSpineSource halfType,
      (∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) →
      IsProbabilityMeasure (infiniteClassLaw R S) ∧
      (infiniteCompleteDecorationLaw.prod S.probability).bind (completeClassKernel R)=
        infiniteClassLaw R S := by
  obtain ⟨R⟩ := supportedRealizations_nonempty
  exact ⟨R,fun S he => ⟨infiniteClassLaw_probability C R S he,
    actual_complete_source_class_law C R S he⟩⟩

/-- The actual fixed-start Source producer discharges the escape premise;
all Bool and side-tree coordinates and the original triangle point remain. -/
theorem actual_source_infinite_class_law :
    ∃ σ : ℝ,0<σ ∧ ∀ (_C : QuotientClassicalGeometry) (R : SupportedRealizations)
      (S : ClassicalSpineSource halfType)
      (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
      (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
      ∀ Z : ΩB → Path,AEMeasurable Z νB →
        (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
        IsProbabilityMeasure (infiniteClassLaw R S) ∧
        (infiniteCompleteDecorationLaw.prod S.probability).bind (completeClassKernel R)=
          infiniteClassLaw R S := by
  obtain ⟨σ,hσ,he⟩ := SourceOriginEscape.actual_source_labels_unbounded_below
  refine ⟨σ,hσ,?_⟩
  intro C R S ΩB _ νB _ B hB Z hZ hr
  have hescape := he halfType S ΩB νB B hB Z hZ hr
  exact ⟨infiniteClassLaw_probability C R S hescape,
    actual_complete_source_class_law C R S hescape⟩

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
