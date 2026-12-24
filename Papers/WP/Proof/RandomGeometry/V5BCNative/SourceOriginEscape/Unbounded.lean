import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceOriginEscape.Barrier

/-! Genuine OWN a.s. unbounded-below labels of the SAME original full
three-field Source, derived from the proved minimum/FCLT bounds. A Brownian
and its all-time J1 realization remain the explicit normal classical input;
no unbounded-label or geometric-existence field is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.SourceOriginEscape
open WP.Probability.SpineClassicalProposal Common RandomLengthMinimum

theorem actual_source_labels_unbounded_below :
    ∃ σ : ℝ, 0<σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k<M := by
  obtain ⟨σ,hσ,hbound⟩ := actual_source_joint_finite_length_minimum_bound
  refine ⟨σ,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hr
  have hzero (M : ℝ) : S.probability {ω | ∀ k, -M≤trajectoryLabel ω.val k}=0 := by
    have hm := hbound θ S (Spine θ.val) S.probability id measurable_id
      (by simp only [Measure.map_id]) (fun _ => M/2) measurable_const id tendsto_id
      (fun _ => (0 : ℝ)) 0 tendsto_const_nhds le_rfl ΩB νB B hB Z hZ hr
    simp only [zero_div,mul_zero,ENNReal.ofReal_zero] at hm
    apply le_antisymm _ bot_le
    exact (actual_full_barrier_le_finite_limsup θ S M).trans hm
  have hnat (n : ℕ) : ∀ᵐ w ∂S.probability, ∃ k : ℕ, trajectoryLabel w.val k < -(n : ℝ) := by
    rw [ae_iff]
    simpa only [not_exists,not_lt] using hzero (n : ℝ)
  filter_upwards [ae_all_iff.mpr hnat] with w hw M
  obtain ⟨n,hn⟩ := exists_nat_gt (-M)
  obtain ⟨k,hk⟩ := hw n
  exact ⟨k,by linarith⟩

end WP.V5.Brownian.BC.SourceOriginEscape
