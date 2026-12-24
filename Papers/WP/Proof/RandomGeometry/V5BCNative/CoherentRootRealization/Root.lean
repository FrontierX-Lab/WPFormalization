import Papers.WP.Proof.RandomGeometry.V5BCNative.CoherentRootRealization.Criterion

/-! SAME minimum witness supplies both root-source error and actual a.e.
infinite realization. No Brownian sigma choices are silently identified. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.CoherentRootRealization
open Common VertexRoot StarFactor RandomLengthMinimum PhysicalLabelCutoff RootSourceAttachment
open RootPrefixGeometry QInfiniteRealization GraftRealizationProposal ReviewedGraftGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local.Representation
open WP.Probability.SpineClassicalProposal

lemma actual_negative_cut_of_minimum (σ : ℝ)
    (hbound : SourceMinimumBound σ) :
    ∀ (S : ClassicalSpineSource halfType)
      (δ : ℝ),0<δ → ∀ (α : ℝ),0≤α →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
            limsup (fun n : ℕ => rootSourceLaw S (noNegativeCut δ α n)) atTop≤
              ENNReal.ofReal (Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ)) := by
  intro S δ hδ α hα ΩB _ νB _ B hB Z hZ hr
  let μ := rootSourceLaw S
  let : IsProbabilityMeasure μ := rootSourceLaw_probability S
  let c : ℕ → ℝ := fun n => 6*α*(Real.sqrt (Real.sqrt (n : ℝ))/Real.sqrt (cutoffDepth δ n : ℝ))
  have hc : Tendsto c atTop (𝓝 (6*α*(1/Real.sqrt (δ/2)))) :=
    (radius_depth_ratio δ hδ).const_mul (6*α)
  have hb : 0≤6*α*(1/Real.sqrt (δ/2)) := by positivity
  have hp := hbound halfType S RootSourcePair μ Prod.snd measurable_snd
    (rootSourceLaw_source S) (fun p => rootCutLength p.1)
    (measurable_rootCutLength.comp measurable_fst) (cutoffDepth δ)
    (cutoffDepth_tendsto δ hδ) c (6*α*(1/Real.sqrt (δ/2))) hc hb
    ΩB νB B hB Z hZ hr
  have he : (fun n : ℕ => μ {p | ∀ k≤cutoffDepth δ n,
      -c n-2*rootCutLength p.1/Real.sqrt (cutoffDepth δ n : ℝ)≤
        trajectoryLabel p.2.val k/Real.sqrt (cutoffDepth δ n : ℝ)}) =ᶠ[atTop]
      (fun n => μ (noNegativeCut δ α n)) := by
    filter_upwards [(cutoffDepth_tendsto δ hδ).eventually_gt_atTop 0] with n hn
    apply congrArg μ
    ext p
    have hs : 0<Real.sqrt (cutoffDepth δ n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    apply forall_congr'
    intro k
    apply forall_congr'
    intro _hk
    have heq : -c n-2*rootCutLength p.1/Real.sqrt (cutoffDepth δ n : ℝ)=
        (-6*α*Real.sqrt (Real.sqrt (n : ℝ))-2*rootCutLength p.1)/
          Real.sqrt (cutoffDepth δ n : ℝ) := by dsimp only [c];ring
    rw [heq,div_le_div_iff_of_pos_right hs]
  exact (Filter.limsup_congr he) ▸ hp


lemma actual_root_realization_of_minimum (σ : ℝ) (hbound : SourceMinimumBound σ)
    (S : ClassicalSpineSource halfType)
    (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B νB)
    (Z : ΩB → Path) (hZ : AEMeasurable Z νB)
    (hr : ∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) :
    ∀ᵐ p ∂infiniteCompleteDecorationLaw.prod S.probability,
      ∃ R : GraftDevelopingRealization (infiniteGraftedData (attachSource p.1 p.2)),
        ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) ∧
        area (actualGraftGroup R.atlas R.holonomy) univ=∞ ∧
        R.isometry (graftedAreaRoot (infiniteGraftedData (attachSource p.1 p.2)) R.regular.metric)=
          projection (actualGraftGroup R.atlas R.holonomy) p.1.2.1.2.2.2.val := by
  have he := actual_unbounded_of_minimum σ hbound halfType S ΩB νB B hB Z hZ hr
  filter_upwards [actual_complete_source_support_ae S he] with p hp
  exact actual_infinite_graft_realization (attachSource p.1 p.2) hp.1 hp.2.1 hp.2.2


/-- This is the literal geometric realization property of an actual live
root/source sample; it is not a field or a replacement probability law. -/
def RootRealized (p : RootSourcePair) : Prop :=
  ∃ d : CompleteDecoration, p.1=Sum.inr d ∧
    ∃ R : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2)),
      ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) ∧
      area (actualGraftGroup R.atlas R.holonomy) univ=∞ ∧
      R.isometry (graftedAreaRoot (infiniteGraftedData (attachSource d p.2)) R.regular.metric)=
        projection (actualGraftGroup R.atlas R.holonomy) d.2.1.2.2.2.val

lemma actual_rootSource_realized_of_minimum (σ : ℝ) (hbound : SourceMinimumBound σ)
    (S : ClassicalSpineSource halfType)
    (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B νB)
    (Z : ΩB → Path) (hZ : AEMeasurable Z νB)
    (hr : ∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) :
    ∀ᵐ p ∂rootSourceLaw S, RootRealized p := by
  let μ := infiniteCompleteDecorationLaw.prod (S.probability : Measure (Spine (Real.pi/2)))
  let f : CompleteDecoration × Spine (Real.pi/2) → RootSourcePair :=
    fun p => (Sum.inr p.1,p.2)
  have he : μ.map f=rootSourceLaw S := by
    let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
    let : IsProbabilityMeasure (S.probability : Measure (Spine halfType.val)) := S.isProbability
    let := NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
    rw [rootSourceLaw]
    have hmap := Measure.map_prod_map infiniteCompleteDecorationLaw
      (S.probability : Measure (Spine (Real.pi/2)))
      (measurable_inr : Measurable (Sum.inr : CompleteDecoration → CompleteWithCemetery))
      (measurable_id : Measurable (id : Spine (Real.pi/2) → Spine (Real.pi/2)))
    erw [Measure.map_id] at hmap
    exact hmap.symm
  have ha : ∀ᵐ p ∂μ,RootRealized (f p) := by
    filter_upwards [actual_root_realization_of_minimum σ hbound S ΩB νB B hB Z hZ hr] with p hp
    exact ⟨p.1,rfl,hp⟩
  rw [←he]
  have hi : MeasurableEmbedding (Sum.inr : CompleteDecoration → CompleteWithCemetery) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  have hEmb : MeasurableEmbedding f := hi.prodMap .id
  erw [ae_iff] at ha ⊢
  erw [hEmb.map_apply]
  exact ha

end WP.V5.Brownian.BC.CoherentRootRealization
