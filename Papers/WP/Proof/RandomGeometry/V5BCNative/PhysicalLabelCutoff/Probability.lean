import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Length

/-! OWN physical negative-label failure bound on the EXACT retained
root/source law, with actual finite measurable decoration path length.
No independence or moment bound on the length is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open Common VertexRoot StarFactor RandomLengthMinimum WP.Probability.SpineClassicalProposal

private def noNegativeCutForLength (D : CompleteWithCemetery → ℝ) (δ α : ℝ) (n : ℕ) :
    Set RootSourcePair :=
  {p | ∀ k≤cutoffDepth δ n,
    -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*D p.1≤trajectoryLabel p.2.val k}

def noNegativeCut (δ α : ℝ) (n : ℕ) : Set RootSourcePair :=
  {p | ∀ k≤cutoffDepth δ n,
    -6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.1≤trajectoryLabel p.2.val k}

/-- Failure to find a spine edge beyond the negative threshold computed
with the actual selected decoration path length. -/
def noNegativeCutAtRouteLength (δ α : ℝ) (n : ℕ) : Set RootSourcePair :=
  noNegativeCutForLength rootDecorationRouteLength δ α n

private lemma measurableSet_noNegativeCutForLength {D : CompleteWithCemetery → ℝ}
    (hD : Measurable D) (δ α : ℝ) (n : ℕ) : MeasurableSet (noNegativeCutForLength D δ α n) := by
  unfold noNegativeCutForLength
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro k
  apply Measurable.forall
  intro _hk
  exact (measurableSet_le (measurable_const.sub (measurable_const.mul
    (hD.comp measurable_fst)))
    ((QInfiniteRealization.measurable_spineLabel k).comp measurable_snd)).mem

lemma measurableSet_noNegativeCut (δ α : ℝ) (n : ℕ) : MeasurableSet (noNegativeCut δ α n) :=
  measurableSet_noNegativeCutForLength measurable_rootCutLength δ α n

lemma measurableSet_noNegativeCutAtRouteLength (δ α : ℝ) (n : ℕ) :
    MeasurableSet (noNegativeCutAtRouteLength δ α n) :=
  measurableSet_noNegativeCutForLength measurable_rootDecorationRouteLength δ α n

/-- The minimum is inspected strictly earlier than the matched prefix.
The sqrt(2) change in its limiting constant is retained exactly as
sqrt(delta/2), not silently rounded into the published constant. -/
private theorem actual_root_source_negative_cut_bound_for_length :
    ∃ σ : ℝ,0<σ ∧ ∀ (D : CompleteWithCemetery → ℝ), Measurable D →
      ∀ (S : ClassicalSpineSource halfType)
      (δ : ℝ),0<δ → ∀ (α : ℝ),0≤α →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            limsup (fun n : ℕ => rootSourceLaw S (noNegativeCutForLength D δ α n)) atTop≤
              ENNReal.ofReal (Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ)) := by
  obtain ⟨σ,hσ,hbound⟩ := actual_source_joint_finite_length_minimum_bound
  refine ⟨σ,hσ,?_⟩
  intro D hD S δ hδ α hα ΩB _ νB _ B hB Z hZ hr
  let μ := rootSourceLaw S
  let : IsProbabilityMeasure μ := rootSourceLaw_probability S
  let c : ℕ → ℝ := fun n => 6*α*(Real.sqrt (Real.sqrt (n : ℝ))/Real.sqrt (cutoffDepth δ n : ℝ))
  have hc : Tendsto c atTop (𝓝 (6*α*(1/Real.sqrt (δ/2)))) :=
    (radius_depth_ratio δ hδ).const_mul (6*α)
  have hb : 0≤6*α*(1/Real.sqrt (δ/2)) := by positivity
  have hp := hbound halfType S RootSourcePair μ Prod.snd measurable_snd
    (rootSourceLaw_source S) (fun p => D p.1)
    (hD.comp measurable_fst) (cutoffDepth δ)
    (cutoffDepth_tendsto δ hδ) c (6*α*(1/Real.sqrt (δ/2))) hc hb
    ΩB νB B hB Z hZ hr
  have he : (fun n : ℕ => μ {p | ∀ k≤cutoffDepth δ n,
      -c n-2*D p.1/Real.sqrt (cutoffDepth δ n : ℝ)≤
        trajectoryLabel p.2.val k/Real.sqrt (cutoffDepth δ n : ℝ)}) =ᶠ[atTop]
      (fun n => μ (noNegativeCutForLength D δ α n)) := by
    filter_upwards [(cutoffDepth_tendsto δ hδ).eventually_gt_atTop 0] with n hn
    apply congrArg μ
    ext p
    have hs : 0<Real.sqrt (cutoffDepth δ n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    apply forall_congr'
    intro k
    apply forall_congr'
    intro _hk
    have heq : -c n-2*D p.1/Real.sqrt (cutoffDepth δ n : ℝ)=
        (-6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*D p.1)/
          Real.sqrt (cutoffDepth δ n : ℝ) := by dsimp only [c];ring
    rw [heq,div_le_div_iff_of_pos_right hs]
  exact (Filter.limsup_congr he) ▸ hp

theorem actual_root_source_negative_cut_bound :
    ∃ σ : ℝ,0<σ ∧ ∀ (S : ClassicalSpineSource halfType)
      (δ : ℝ),0<δ → ∀ (α : ℝ),0≤α →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            limsup (fun n : ℕ => rootSourceLaw S (noNegativeCut δ α n)) atTop≤
              ENNReal.ofReal (Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ)) := by
  obtain ⟨σ,hσ,hbound⟩ := actual_root_source_negative_cut_bound_for_length
  exact ⟨σ,hσ,hbound rootCutLength measurable_rootCutLength⟩

/-- Reflection and the pre-existing label FCLT on the same source give the
paper's bound for the failure event at the exact finite path threshold.
Only measurability of the path length is used. -/
theorem actual_root_source_negative_cut_bound_at_route_length :
    ∃ σ : ℝ,0<σ ∧ ∀ (S : ClassicalSpineSource halfType)
      (δ : ℝ),0<δ → ∀ (α : ℝ),0≤α →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            limsup (fun n : ℕ => rootSourceLaw S (noNegativeCutAtRouteLength δ α n)) atTop≤
              ENNReal.ofReal (Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ)) := by
  obtain ⟨σ,hσ,hbound⟩ := actual_root_source_negative_cut_bound_for_length
  exact ⟨σ,hσ,hbound rootDecorationRouteLength measurable_rootDecorationRouteLength⟩

end WP.V5.Brownian.BC.PhysicalLabelCutoff
