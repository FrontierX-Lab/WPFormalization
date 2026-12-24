import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledLocality

/-! The raw coupled exception for N.2 is measurable and has exactly the
original supported native depth probability. It uses the native marginal of
the same raw (Q) and makes no joint filled observation a premise. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory Filter
open scoped ENNReal Topology MatrixGroups NNReal
attribute [local instance] Sum.instMeasurableSpace

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff RootSourceAttachment
open InfiniteAreaClassLaw InfiniteGraftBorel QInfiniteRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Statements WP.V5.MeasuredGeometry
open FiniteMarkedBorel

private def liveRootEmbedding :
    CompleteDecoration × Spine halfType → RootSourcePair :=
  fun p => (Sum.inr p.1,p.2)

private theorem liveRootEmbedding_measurableEmbedding :
    MeasurableEmbedding liveRootEmbedding := by
  let i : CompleteDecoration → CompleteWithCemetery := Sum.inr
  have hi : MeasurableEmbedding i :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  exact hi.prodMap .id

private def nativeDeepRootSourceEvent (R : SupportedRealizations) (τ : ℝ) : Set RootSourcePair :=
  liveRootEmbedding '' ((fun p : CompleteDecoration × Spine halfType => attachSource p.1 p.2) ⁻¹'
    ((Subtype.val : SupportedSeed → InfiniteStarSeed) '' (nativeShallowSeeds R τ)ᶜ))

/-- The literal native root-depth exclusion in the original raw coupling. -/
def nativeDeepRawEvent (R : SupportedRealizations) (τ : ℝ) : Set CodeJoined :=
  Prod.snd ⁻¹' nativeDeepRootSourceEvent R τ

private theorem nativeDeepRootSourceEvent_measurable (R : SupportedRealizations) (τ : ℝ) :
    MeasurableSet (nativeDeepRootSourceEvent R τ) := by
  have hS : MeasurableSet ((Subtype.val : SupportedSeed → InfiniteStarSeed) ''
      (nativeShallowSeeds R τ)ᶜ) :=
    (MeasurableEmbedding.subtype_coe measurableSet_seedSupport).measurableSet_image.mpr
      (measurableSet_nativeShallowSeeds R τ).compl
  exact liveRootEmbedding_measurableEmbedding.measurableSet_image.mpr
    (hS.preimage measurable_attachSource)

theorem measurableSet_nativeDeepRawEvent (R : SupportedRealizations) (τ : ℝ) :
    MeasurableSet (nativeDeepRawEvent R τ) :=
  (nativeDeepRootSourceEvent_measurable R τ).preimage measurable_snd

/-- The native old-root cutoff read directly from a supported raw sample. -/
theorem nativeDeepRawEvent_iff (R : SupportedRealizations) (τ : ℝ) (p : CodeJoined)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    p ∈ nativeDeepRawEvent R τ ↔
      (⟨attachSource d p.2.2,hs⟩ : SupportedSeed) ∉ nativeShallowSeeds R τ := by
  have hPair : p.2 = liveRootEmbedding (d,p.2.2) := Prod.ext hd rfl
  change (p.2 : RootSourcePair) ∈ nativeDeepRootSourceEvent R τ ↔ _
  conv_lhs => rw [hPair]
  change (d,p.2.2) ∈ liveRootEmbedding ⁻¹' (liveRootEmbedding '' _) ↔ _
  rw [liveRootEmbedding_measurableEmbedding.injective.preimage_image]
  change (⟨attachSource d p.2.2,hs⟩ : SupportedSeed) ∈
    (Subtype.val : SupportedSeed → InfiniteStarSeed) ⁻¹'
      ((Subtype.val : SupportedSeed → InfiniteStarSeed) '' (nativeShallowSeeds R τ)ᶜ) ↔ _
  rw [Subtype.val_injective.preimage_image]
  rfl

/-- The raw exclusion mass is the genuine original supported native
root-depth mass, independently of the finite coupling coordinate. -/
theorem nativeDeepRawEvent_measure (R : SupportedRealizations) (τ : ℝ)
    (S : ClassicalSpineSource halfType) (Q : Measure CodeJoined)
    (hQ : Q.map Prod.snd = rootSourceLaw S) :
    Q (nativeDeepRawEvent R τ) = supportedSeedLaw S (nativeShallowSeeds R τ)ᶜ := by
  let B := (Subtype.val : SupportedSeed → InfiniteStarSeed) '' (nativeShallowSeeds R τ)ᶜ
  have hB : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe measurableSet_seedSupport).measurableSet_image.mpr
      (measurableSet_nativeShallowSeeds R τ).compl
  let v : CodeJoined → RootSourcePair := Prod.snd
  have hv : Measurable v := measurable_snd
  have hMap : Q.map v = rootSourceLaw S := hQ
  change Q (v ⁻¹' nativeDeepRootSourceEvent R τ) = _
  rw [← Measure.map_apply hv (nativeDeepRootSourceEvent_measurable R τ),hMap,
    ← complete_source_live_embedding S]
  change ((infiniteCompleteDecorationLaw.prod S.probability).map liveRootEmbedding)
    (nativeDeepRootSourceEvent R τ) = _
  rw [liveRootEmbedding_measurableEmbedding.map_apply,nativeDeepRootSourceEvent,
    liveRootEmbedding_measurableEmbedding.injective.preimage_image]
  let μ : Measure (CompleteDecoration × Spine halfType) :=
    infiniteCompleteDecorationLaw.prod S.probability
  let f : CompleteDecoration × Spine halfType → InfiniteStarSeed := fun p => attachSource p.1 p.2
  have hf : Measurable f := measurable_attachSource
  have hF : μ.map f = infiniteStarLaw S := actual_complete_source_attachment_law S
  change μ (f ⁻¹' B) = _
  rw [← Measure.map_apply hf hB,hF,supportedSeedLaw]
  let h : MeasurableEmbedding (Subtype.val : SupportedSeed → InfiniteStarSeed) :=
    MeasurableEmbedding.subtype_coe measurableSet_seedSupport
  exact (h.comap_apply (infiniteStarLaw S) (nativeShallowSeeds R τ)ᶜ).symm

/-- The exact mass used to trim the native branch vanishes with depth,
uniformly over all raw couplings with the same native marginal. -/
theorem tendsto_nativeDeepRawEvent_mass_zero (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (Q : ℕ → Measure CodeJoined)
    (hQ : ∀ n, (Q n).map Prod.snd = rootSourceLaw S) :
    Tendsto (fun n : ℕ => (Q n) (nativeDeepRawEvent R n)) atTop (𝓝 0) := by
  let := supportedSeedLaw_probability S he
  simp_rw [nativeDeepRawEvent_measure R _ S _ (hQ _)]
  exact tendsto_native_deep_seed_mass_zero R (supportedSeedLaw S)

end WP.V5.Brownian.BC.WPQStarClassCoupling
