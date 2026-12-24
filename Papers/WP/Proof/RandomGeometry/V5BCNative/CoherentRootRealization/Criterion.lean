import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalOpenMargin.Quotient
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.Realization

/-! Exact existing minimum criterion as a mathematical predicate, not a
Source field. It is proved inhabited at one sigma by the original OWN
minimum theorem; all subsequent geometry/error adapters use that SAME sigma. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.CoherentRootRealization
open Common RandomLengthMinimum WP.Probability.SpineClassicalProposal

def SourceMinimumBound (σ : ℝ) : Prop :=
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → Spine θ.val), Measurable X → μ.map X=S.probability →
        ∀ D : Ω → ℝ, Measurable D →
        ∀ h : ℕ → ℕ, Tendsto h atTop atTop →
        ∀ (c : ℕ → ℝ) (b : ℝ), Tendsto c atTop (𝓝 b) → 0≤b →
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          limsup (fun n : ℕ => μ {ω | ∀ k≤h n,
            -c n-2*D ω/Real.sqrt (h n : ℝ)≤
              trajectoryLabel (X ω).val k/Real.sqrt (h n : ℝ)}) atTop ≤
                ENNReal.ofReal (Real.sqrt (2/Real.pi)*(b/σ))

lemma actual_source_minimum_criterion : ∃ σ : ℝ, 0 < σ ∧ SourceMinimumBound σ :=
  actual_source_joint_finite_length_minimum_bound

lemma actual_unbounded_of_minimum (σ : ℝ) (hbound : SourceMinimumBound σ) :
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k<M := by
  intro θ S ΩB _ νB _ B hB Z hZ hr
  have hzero (M : ℝ) : S.probability {ω | ∀ k, -M≤trajectoryLabel ω.val k}=0 := by
    have hm := hbound θ S (Spine θ.val) S.probability id measurable_id
      (by simp only [Measure.map_id]) (fun _ => M/2) measurable_const id tendsto_id
      (fun _ => (0 : ℝ)) 0 tendsto_const_nhds le_rfl ΩB νB B hB Z hZ hr
    simp only [zero_div,mul_zero,ENNReal.ofReal_zero] at hm
    apply le_antisymm _ bot_le
    exact (SourceOriginEscape.actual_full_barrier_le_finite_limsup θ S M).trans hm
  have hnat (n : ℕ) : ∀ᵐ w ∂S.probability, ∃ k : ℕ, trajectoryLabel w.val k < -(n : ℝ) := by
    rw [ae_iff]
    simpa only [not_exists,not_lt] using hzero (n : ℝ)
  filter_upwards [ae_all_iff.mpr hnat] with w hw M
  obtain ⟨n,hn⟩ := exists_nat_gt (-M)
  obtain ⟨k,hk⟩ := hw n
  exact ⟨k,by linarith⟩

end WP.V5.Brownian.BC.CoherentRootRealization
