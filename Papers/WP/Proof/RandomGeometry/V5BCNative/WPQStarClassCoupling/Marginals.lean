import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.Joint

/-! Genuine pair-class probability with the SAME original finite WP law
and SAME original q-star law as marginals, consumed from actual raw Q.
Neither these marginal identities nor geometric success is a Source field. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped ENNReal
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open MeasureTheory Set Common VertexRoot StarFactor PhysicalLabelCutoff RootPrefixGeometry RootPrefixGluing
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open GraftQuotientBallTransfer RootSourceAttachment
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking
open WP.V5.Local.AreaRootedClasses

def classCoupling (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (Q : Measure CodeJoined) : Measure (ProperGHP × ProperGHP) :=
  Q.bind (jointClassKernel C F R)

theorem raw_joined_support_ae (Q : Measure CodeJoined) (N : ℕ) (hN : 0<N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (hc : Q.map (fun p => p.1.1.1)=markedCodeLaw 0 N)
    (hs : Q.map Prod.snd=rootSourceLaw S) :
    ∀ᵐ p ∂Q,StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2 ∧
      ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧ SeedSupport (attachSource d p.2.2) := by
  have hq := actual_joined_code_ae_strict Q N hN hc
  have hr : ∀ᵐ p ∂Q.map Prod.snd,∃ d : CompleteDecoration,
      p.1=Sum.inr d ∧ SeedSupport (attachSource d p.2) := by
    rw [hs]
    exact rootSource_seedSupport_ae S he
  filter_upwards [hq,ae_of_ae_map measurable_snd.aemeasurable hr] with p hp hp'
  exact ⟨hp,hp'⟩

theorem classCoupling_probability (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (Q : Measure CodeJoined) [IsProbabilityMeasure Q]
    (N : ℕ) (hN : 0<N) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (hc : Q.map (fun p => p.1.1.1)=markedCodeLaw 0 N)
    (hs : Q.map Prod.snd=rootSourceLaw S) : IsProbabilityMeasure (classCoupling C F R Q) := by
  constructor
  rw [classCoupling,Measure.bind_apply MeasurableSet.univ (measurable_jointClassKernel C F R).aemeasurable]
  have h : (fun p => jointClassKernel C F R p univ)=ᵐ[Q] (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [raw_joined_support_ae Q N hN S he hc hs] with p hp
    rcases p with ⟨a,t,w⟩
    obtain ⟨hq,d,hd,hsupp⟩ := hp
    change t=Sum.inr d at hd
    subst t
    rw [jointClassKernel_live C F R a d w hq hsupp]
    exact measure_univ
  rw [lintegral_congr_ae h,lintegral_one,measure_univ]

theorem classCoupling_left (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (Q : Measure CodeJoined) (N : ℕ) (hN : 0<N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (hc : Q.map (fun p => p.1.1.1)=markedCodeLaw 0 N)
    (hs : Q.map Prod.snd=rootSourceLaw S) :
    (classCoupling C F R Q).map Prod.fst=(markedCodeLaw 0 N).bind (codeClassKernel C F) := by
  rw [classCoupling,map_bind_eq Q (jointClassKernel C F R) Prod.fst
    (measurable_jointClassKernel C F R) measurable_fst]
  calc
    Q.bind (fun p => (jointClassKernel C F R p).map Prod.fst)=
        Q.bind (fun p => codeClassKernel C F p.1.1.1) := by
      apply Measure.bind_congr_right
      filter_upwards [raw_joined_support_ae Q N hN S he hc hs] with p hp
      rcases p with ⟨a,t,w⟩
      obtain ⟨hq,d,hd,hsupp⟩ := hp
      change t=Sum.inr d at hd
      subst t
      rw [jointClassKernel_live C F R a d w hq hsupp,Measure.map_dirac' measurable_fst]
      rw [codeClassKernel,dite_eq_left hq,finiteCodeClass_eq_native]
    _ = (Q.map (fun p => p.1.1.1)).bind (codeClassKernel C F) := by
      unfold Measure.bind
      rw [Measure.map_map (measurable_codeClassKernel C F) measurable_fst.fst.fst]
      rfl
    _ = (markedCodeLaw 0 N).bind (codeClassKernel C F) := by rw [hc]

theorem classCoupling_right (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (Q : Measure CodeJoined) (N : ℕ) (hN : 0<N)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (hc : Q.map (fun p => p.1.1.1)=markedCodeLaw 0 N)
    (hs : Q.map Prod.snd=rootSourceLaw S) :
    (classCoupling C F R Q).map Prod.snd=infiniteClassLaw R S := by
  rw [classCoupling,map_bind_eq Q (jointClassKernel C F R) Prod.snd
    (measurable_jointClassKernel C F R) measurable_snd]
  calc
    Q.bind (fun p => (jointClassKernel C F R p).map Prod.snd)=
        Q.bind (fun p => rootClassKernel R p.2) := by
      apply Measure.bind_congr_right
      filter_upwards [raw_joined_support_ae Q N hN S he hc hs] with p hp
      rcases p with ⟨a,t,w⟩
      obtain ⟨hq,d,hd,hsupp⟩ := hp
      change t=Sum.inr d at hd
      subst t
      rw [jointClassKernel_live C F R a d w hq hsupp,Measure.map_dirac' measurable_snd]
      change _=seedClassKernel R (attachSource d w)
      rw [seedClassKernel,dite_eq_left hsupp]
    _ = (Q.map Prod.snd).bind (rootClassKernel R) := by
      unfold Measure.bind
      erw [Measure.map_map (measurable_rootClassKernel C R) measurable_snd]
      rfl
    _ = infiniteClassLaw R S := by rw [hs,rootSource_class_law C R S he]

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

theorem actual_classCoupling_wp_marginals (C : QuotientClassicalGeometry)
    {B : SourceBundle A hcomplete} {N : ℕ} (hN : 0<N) {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) (R : SupportedRealizations)
    (Q : Measure CodeJoined) [IsProbabilityMeasure Q] (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M)
    (hc : Q.map (fun p => p.1.1.1)=markedCodeLaw 0 N)
    (hsource : Q.map Prod.snd=rootSourceLaw S) :
    IsProbabilityMeasure (classCoupling C F R Q) ∧
      (classCoupling C F R Q).map Prod.fst=wpGHPLaw C B 0 (N+2) hs ∧
      (classCoupling C F R Q).map Prod.snd=infiniteClassLaw R S := by
  refine ⟨classCoupling_probability C F R Q N hN S he hc hsource,?_,
    classCoupling_right C F R Q N hN S he hc hsource⟩
  rw [classCoupling_left C F R Q N hN S he hc hsource]
  exact (actual_wp_marked_code_class_law C D).symm

end WP.V5.Brownian.BC.WPQStarClassCoupling
