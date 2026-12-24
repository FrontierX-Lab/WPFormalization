import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledRawCoupling

/-! Exact joint law on the two actual supported marks. Removing the
zero-mass cemetery part leaves both original source marginals intact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] Sum.instMeasurableSpace

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor PhysicalLabelCutoff RootPrefixGeometry RootPrefixGluing
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open RootSourceAttachment WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal

local instance cemeteryJoinedMeasurable : MeasurableSpace CemeteryJoined :=
  inferInstanceAs (MeasurableSpace (CodeForestTip × Unit × Spine (Real.pi/2)))

local instance liveJoinedMeasurable : MeasurableSpace LiveJoined :=
  inferInstanceAs (MeasurableSpace (CodeForestTip × CompleteDecoration × Spine (Real.pi/2)))

local instance splitJoinedMeasurable : MeasurableSpace (CemeteryJoined ⊕ LiveJoined) :=
  Sum.instMeasurableSpace

abbrev SupportedJoined := {p : LiveJoined // LiveSupport p}

def supportedJoinedInclusion : SupportedJoined → CodeJoined :=
  splitJoined.symm ∘ Sum.inr ∘ Subtype.val

theorem supportedJoinedInclusion_measurableEmbedding :
    MeasurableEmbedding supportedJoinedInclusion := by
  have hInr : MeasurableEmbedding (Sum.inr : LiveJoined → CemeteryJoined ⊕ LiveJoined) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  exact splitJoined.symm.measurableEmbedding.comp
    (hInr.comp (MeasurableEmbedding.subtype_coe measurableSet_liveSupport))

@[simp] theorem supportedJoinedInclusion_apply (q : SupportedJoined) :
    supportedJoinedInclusion q = (q.val.1,(Sum.inr q.val.2.1,q.val.2.2)) := rfl

def supportedJoinedFiniteMark (q : SupportedJoined) : StrictMarkedCode :=
  ⟨q.val.1.1.1,q.property.1⟩

def supportedJoinedNativeMark (q : SupportedJoined) : SupportedSeed :=
  ⟨attachSource q.val.2.1 q.val.2.2,q.property.2⟩

theorem measurable_supportedJoinedFiniteMark : Measurable supportedJoinedFiniteMark :=
  (measurable_fst.fst.fst.comp measurable_subtype_coe).subtype_mk

theorem measurable_supportedJoinedNativeMark : Measurable supportedJoinedNativeMark :=
  (measurable_attachSource.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk

def supportedJoinedLaw (Q : Measure CodeJoined) : Measure SupportedJoined :=
  Q.comap supportedJoinedInclusion

theorem supportedJoinedInclusion_map_eq (Q : Measure CodeJoined) (N : ℕ) (hN : 0 < N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S) :
    (supportedJoinedLaw Q).map supportedJoinedInclusion = Q := by
  rw [supportedJoinedLaw,supportedJoinedInclusion_measurableEmbedding.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [raw_joined_support_ae Q N hN S he hc hs] with p hp
  rcases p with ⟨a,t,w⟩
  obtain ⟨hq,d,hd,hSupp⟩ := hp
  change t = Sum.inr d at hd
  subst t
  exact ⟨⟨(a,d,w),hq,hSupp⟩,rfl⟩

theorem supportedJoinedLaw_finiteMark (Q : Measure CodeJoined) (N : ℕ) (hN : 0 < N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S) :
    (supportedJoinedLaw Q).map supportedJoinedFiniteMark = strictMarkedLaw N := by
  let v : StrictMarkedCode → MarkedCode := Subtype.val
  let p : CodeJoined → MarkedCode := fun s => s.1.1.1
  have hp : Measurable p := measurable_fst.fst.fst
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_strictMarkedCode
  apply hv.map_injective
  rw [Measure.map_map hv.measurable measurable_supportedJoinedFiniteMark,strictMarkedLaw_map_val N hN]
  change (supportedJoinedLaw Q).map (p ∘ supportedJoinedInclusion) = _
  rw [← Measure.map_map hp supportedJoinedInclusion_measurableEmbedding.measurable,
    supportedJoinedInclusion_map_eq Q N hN S he hc hs]
  exact hc

theorem supportedJoinedLaw_nativeMark (Q : Measure CodeJoined) (N : ℕ) (hN : 0 < N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S) :
    (supportedJoinedLaw Q).map supportedJoinedNativeMark = supportedSeedLaw S := by
  let v : SupportedSeed → InfiniteStarSeed := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_seedSupport
  let i : CompleteDecoration → CompleteWithCemetery := Sum.inr
  have hi : MeasurableEmbedding i :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  let e : CompleteDecoration × Spine halfType → RootSourcePair := Prod.map i id
  have hemb : MeasurableEmbedding e := hi.prodMap .id
  let f : SupportedJoined → CompleteDecoration × Spine halfType := fun q => q.val.2
  have hf : Measurable f := measurable_snd.comp measurable_subtype_coe
  have hPair : (supportedJoinedLaw Q).map f = infiniteCompleteDecorationLaw.prod S.probability := by
    apply hemb.map_injective
    rw [Measure.map_map hemb.measurable hf]
    change (supportedJoinedLaw Q).map (Prod.snd ∘ supportedJoinedInclusion) = _
    rw [← Measure.map_map measurable_snd supportedJoinedInclusion_measurableEmbedding.measurable,
      supportedJoinedInclusion_map_eq Q N hN S he hc hs,hs]
    exact (complete_source_live_embedding S).symm
  apply hv.map_injective
  rw [Measure.map_map hv.measurable measurable_supportedJoinedNativeMark,supportedSeedLaw_map_val S he]
  let g : CompleteDecoration × Spine halfType → InfiniteStarSeed := fun p => attachSource p.1 p.2
  have hg : Measurable g := measurable_attachSource
  change (supportedJoinedLaw Q).map (g ∘ f) = _
  rw [← Measure.map_map hg hf,hPair]
  exact actual_complete_source_attachment_law S

end WP.V5.Brownian.BC.WPQStarClassCoupling
