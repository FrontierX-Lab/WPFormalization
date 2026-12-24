import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.Support

/-! The original infiniteStarLaw, not a replacement law: original bounded
root-area bias/K size bias/uniform active port/all ordinary other children
and the SAME pi/2 full Source, including every Bool and side tree. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.QInfiniteRealization
open Common VertexRoot CyclicReroot SourceConstruction
open WP.V5.Brownian.BC.Geometry

lemma otherChildren_ae_strict (p : PatchShape) (I : BlackPort p) :
    ∀ᵐ f : OtherChildren p I ∂Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw),
      ∀ j : OtherPort p I,StrictAdmissible (Real.pi/2) (f j).1 (f j).2 := by
  let : IsProbabilityMeasure ordinaryChildLaw :=
    (finite_and_critical_probability (Real.pi/2) (by constructor <;> linarith [Real.pi_pos]) 1 (by omega)).2.2
  apply ae_all_iff.mpr
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : OtherPort p I => ordinaryChildLaw) (i := j)).eventually
    ordinaryChildLaw_ae_strict

lemma atPort_ae_seedSupport (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (d : RootDecoration) (hd : BlobPatchCell d.1 d.2.1) (I : BlackPort d.1) :
    ∀ᵐ q ∂infiniteStarAtPort S d I,SeedSupport q := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  have hinc : Measurable (fun q : OtherChildren d.1 I × Spine (Real.pi/2) =>
      (⟨d.1,(d.2,⟨I,q⟩)⟩ : InfiniteStarSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp
      (measurable_const.prodMk (WP.V5.BC.measurable_sigma_inclusion I))
  unfold infiniteStarAtPort
  apply (ae_map_iff hinc.aemeasurable measurableSet_seedSupport).mpr
  apply (Measure.ae_prod_iff_ae_ae
    (μ := Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw))
    (ν := (S.probability : Measure (Spine (Real.pi/2))))
    (measurableSet_seedSupport.preimage hinc)).mpr
  filter_upwards [otherChildren_ae_strict d.1 I] with f hf
  exact he.mono fun w hw => ⟨hd,hf,hw⟩

lemma attach_ae_seedSupport (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (d : RootDecoration) (hd : BlobPatchCell d.1 d.2.1) :
    ∀ᵐ q ∂attachInfiniteStar S d,SeedSupport q := by
  change ∀ᵐ q ∂(uniformBlackPort d.1).bind (infiniteStarAtPort S d),SeedSupport q
  apply ae_bind_of_measurable _ _ (measurable_of_countable _).aemeasurable _ measurableSet_seedSupport
  exact Filter.Eventually.of_forall fun I => atPort_ae_seedSupport S he d hd I

theorem actual_infiniteStarLaw_ae_seedSupport (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    ∀ᵐ d ∂infiniteStarLaw S,SeedSupport d := by
  unfold infiniteStarLaw
  apply ae_bind_of_measurable _ _ (measurable_attachInfiniteStar S).aemeasurable _ measurableSet_seedSupport
  exact sizeBiasedRootQ_ae_blobCell.mono fun d hd => attach_ae_seedSupport S he d hd

end WP.V5.Brownian.BC.QInfiniteRealization
