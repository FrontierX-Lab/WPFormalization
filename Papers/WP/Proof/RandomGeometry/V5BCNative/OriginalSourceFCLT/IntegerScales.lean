import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.Original

/-! The original h-indexed integer scaling, with its literal floor(ht)
values. Positive h is not hidden behind a changed asymptotic index. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace WP.V5.Brownian.BC.OriginalSourceFCLT
open Common SpineKernel StationaryRawAdapter
open WP.Probability WP.Probability.SpineClassicalProposal

/-- At h=0 the literal zero sum divided by sqrt(0) is the zero path;
positive h is exactly the already proved original floor-step path. -/
def sourceLabelPath (h : ℕ) (ω : Trajectory) : Path :=
  Nat.casesOn h ⟨fun _ => 0,IsCadlag.const⟩ (fun n => rawLabelPath n ω)

lemma sourceLabelPath_zero (ω : Trajectory) : (sourceLabelPath 0 ω).val=fun _ => 0 := rfl
lemma sourceLabelPath_succ (n : ℕ) (ω : Trajectory) : sourceLabelPath (n+1) ω=rawLabelPath n ω := rfl

lemma sourceLabelPath_val (h : ℕ) (ω : Trajectory) (t : Time) :
    (sourceLabelPath h ω).val t=trajectoryLabel ω ⌊(h : ℝ)*t.val⌋₊/Real.sqrt (h : ℝ) := by
  cases h with
  | zero => simp [sourceLabelPath,trajectoryLabel]
  | succ n => exact rawLabelPath_val n ω t

lemma measurable_sourceLabelPath (h : ℕ) : Measurable (sourceLabelPath h) := by
  cases h with
  | zero => exact measurable_const
  | succ n => exact measurable_rawLabelPath n

/-- Every fixed initial angle including0 and every genuine original Source,
with ONE common positive scale. This is integer h->infinity in original J1. -/
theorem actual_source_raw_fclt_integer_scale :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => S.probability) (fun h ω => sourceLabelPath h ω.val) νB Z := by
  obtain ⟨σ,hσ,hCLT⟩ := actual_source_raw_fclt_common_scale
  refine ⟨σ,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hrepr F
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sourceLabelPath_succ] using hCLT θ S ΩB νB B hB Z hZ hrepr F

end WP.V5.Brownian.BC.OriginalSourceFCLT
