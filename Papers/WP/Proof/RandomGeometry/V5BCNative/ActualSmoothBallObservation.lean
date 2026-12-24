import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledCouplingSupport
import Papers.WP.Proof.Local.FrameCosetBorel.States

/-! Smooth closed-ball observations of the actual hyperbolic surfaces.
A measurable event pulls back to a Borel event of the rooted subgroup
and physical mark. The quotient remembers the ambient measured metric
and the smooth identification on a neighborhood of the whole ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped UpperHalfPlane NNReal ENNReal MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry StarFactor FiniteUniformRootMark PhysicalLabelCutoff WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel QInfiniteRealization
open GraftRealizationProposal SmoothNativeBalls GraftAtlasUnique RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.QuotientClassBorel WP.V5.Local.SurfaceRooting
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource

/-- Two actual rooted native surfaces have the same smooth window if
their closed measured balls are identified by a smooth local isometry. -/
def NativeBallAgreement (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (x y : SurfaceGroup × ℍ) : Prop :=
  NativeSmoothBallRelation C x.1 y.1 (projection x.1 x.2) (projection y.1 y.2) r

/-- Observable classes of the native rooted smooth closed balls. -/
def NativeSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :=
  Quot (NativeBallAgreement C r)

def nativeSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) (x : SurfaceGroup × ℍ) :
    NativeSmoothBall C r := Quot.mk _ x

instance (C : QuotientClassicalGeometry) (r : ℝ≥0) : MeasurableSpace (NativeSmoothBall C r) :=
  MeasurableSpace.map (nativeSmoothBall C r) inferInstance

theorem measurable_nativeSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (nativeSmoothBall C r) := Measurable.of_le_map le_rfl

private def physicalRootClass (C : QuotientClassicalGeometry) (x : SurfaceGroup × ℍ) : ProperGHP :=
  toProperGHP (quotientPointedAt C x.1 (projection x.1 x.2))

private theorem measurable_physicalRootClass (C : QuotientClassicalGeometry) :
    Measurable (physicalRootClass C) := by
  have h (x : SurfaceGroup × ℍ) : physicalRootClass C x =
      quotientClass C (TupleIntegral.reframedSurface x.1 (modelFrame (x.2,0))) :=
    (AreaRootedClasses.quotientClass_modelFrame_eq_rootAt C x.1 (x.2,0)).symm
  rw [funext h]
  exact (measurable_quotientClass C).comp
    (SurfaceRooting.measurable_reframedSurface.comp
      (measurable_fst.prodMk (continuous_modelFrame.measurable.comp
        (measurable_snd.prodMk measurable_const))))

private theorem nativeSmoothBall_eq_of_largerBall_eq (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (x y : SurfaceGroup × ℍ)
    (h : measuredBall (physicalRootClass C x) (r+1) = measuredBall (physicalRootClass C y) (r+1)) :
    nativeSmoothBall C r x = nativeSmoothBall C r y := by
  unfold physicalRootClass at h
  rw [measuredBall_mk_proved, measuredBall_mk_proved] at h
  apply Quot.sound
  exact actual_native_ball_measured_smooth_restriction C x.1 y.1 (projection x.1 x.2)
    (projection y.1 y.2) r (r+1) (lt_add_of_pos_right r zero_lt_one)
    ((CompactGHPQuotient.quotient_eq_iff _ _).mp h)

/-- Every measurable smooth window event can be read from a larger
ordinary compact measured ball. This uses separation of the disjoint
analytic images of the event and its complement, with no choice of atlas
as a function of the metric window. -/
private theorem measurable_smoothBall_event_of_largerBall (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (U : Set (NativeSmoothBall C r)) (hU : MeasurableSet U) :
    ∃ V : Set CompactGHP, MeasurableSet V ∧ ∀ x : SurfaceGroup × ℍ,
      nativeSmoothBall C r x ∈ U ↔ measuredBall (physicalRootClass C x) (r+1) ∈ V := by
  let : StandardBorelSpace SurfaceGroup := FrameCoset.actual_surfaceGroup_standardBorel
  let := compactGHP_polish
  let A := (nativeSmoothBall C r) ⁻¹' U
  let Q (x : SurfaceGroup × ℍ) := measuredBall (physicalRootClass C x) (r+1)
  have hA : MeasurableSet A := hU.preimage (measurable_nativeSmoothBall C r)
  have hQ : Measurable Q := (measurable_properClosedBall _).comp (measurable_physicalRootClass C)
  obtain ⟨V,hV,hDisj,hMeas⟩ : ∃ V : Set CompactGHP, Q '' A ⊆ V ∧
      Disjoint (Q '' Aᶜ) V ∧ MeasurableSet V := by
    apply AnalyticSet.measurablySeparable (hA.analyticSet_image hQ) (hA.compl.analyticSet_image hQ)
    rw [Set.disjoint_left]
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    apply hy
    change nativeSmoothBall C r y ∈ U
    rw [← nativeSmoothBall_eq_of_largerBall_eq C r x y (hxz.trans hyz.symm)]
    exact hx
  refine ⟨V,hMeas,fun x => ⟨fun hx => hV ⟨x,hx,rfl⟩,?_⟩⟩
  intro hx
  by_contra hnot
  exact (Set.disjoint_left.mp hDisj) ⟨x,hnot,rfl⟩ hx

/-- The original finite marked triangle yields a smooth window with its
true ambient metric and its unnormalized area. -/
def finiteSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) (F : ClassicalFiniteGeometrySource)
    (q : StrictMarkedCode) := nativeSmoothBall C r (markedCoordinates F q)

/-- The original supported graft point yields the corresponding
infinite smooth window of the same observable type. -/
def starSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) (R : SupportedRealizations)
    (d : SupportedSeed) := nativeSmoothBall C r
      (actualGraftGroup (R d).atlas (R d).holonomy,seedPoint d.val)

theorem measurable_finiteSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : ClassicalFiniteGeometrySource) : Measurable (finiteSmoothBall C r F) :=
  (measurable_nativeSmoothBall C r).comp (measurable_markedCoordinates F)

theorem measurable_starSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (R : SupportedRealizations) : Measurable (starSmoothBall C r R) :=
  (measurable_nativeSmoothBall C r).comp
    ((measurable_actualGroup_family Subtype.val measurable_subtype_coe R).prodMk
      (measurable_seedPoint.comp measurable_subtype_coe))

/-- Forget the smooth charts and keep the same rooted compact ball with
its ambient metric and area. -/
def forgetNativeSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    NativeSmoothBall C r → CompactGHP :=
  Quot.lift (fun x => measuredBall (physicalRootClass C x) r) (by
    intro x y h
    unfold physicalRootClass
    rw [measuredBall_mk_proved,measuredBall_mk_proved]
    obtain ⟨e,he,hm,_⟩ := h
    exact Quot.sound ⟨e,he,hm⟩)

theorem measurable_forgetNativeSmoothBall (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (forgetNativeSmoothBall C r) := by
  intro U hU
  change MeasurableSet ((fun x => measuredBall (physicalRootClass C x) r) ⁻¹' U)
  exact hU.preimage ((measurable_properClosedBall r).comp (measurable_physicalRootClass C))

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The smooth measured closed ball drawn directly from the original
WP law of physically area-rooted quotients. -/
def wpSmoothBallLaw (B : SourceBundle M hc) (C : QuotientClassicalGeometry)
    (N : ℕ) (hs : WP.Stable 0 (N+2)) (r : ℝ≥0) : Measure (NativeSmoothBall C r) :=
  (surfaceRootedWPLaw B 0 (N+2) hs).map (fun Γ => nativeSmoothBall C r (Γ,UpperHalfPlane.I))

/-- The true WP smooth observation law is the one from the strict finite
dictionary, even on events which require a neighborhood of the boundary. -/
theorem wpSmoothBallLaw_eq_strictMark (B : SourceBundle M hc) (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
    (D : ClassicalFiniteWPDictionary B N hs W F) (r : ℝ≥0) :
    wpSmoothBallLaw B C N hs r = (strictMarkedLaw N).map (finiteSmoothBall C r F) := by
  ext U hU
  obtain ⟨V,hV,hEq⟩ := measurable_smoothBall_event_of_largerBall C r U hU
  let b (X : ProperGHP) := measuredBall X (r+1)
  have hb : Measurable b := measurable_properClosedBall _
  have hm : Measurable (fun Γ : SurfaceGroup => nativeSmoothBall C r (Γ,UpperHalfPlane.I)) :=
    (measurable_nativeSmoothBall C r).comp (measurable_id.prodMk measurable_const)
  rw [wpSmoothBallLaw,Measure.map_apply hm hU,Measure.map_apply (measurable_finiteSmoothBall C r F) hU]
  have hWP : (fun Γ : SurfaceGroup => nativeSmoothBall C r (Γ,UpperHalfPlane.I)) ⁻¹' U =
      (quotientClass C) ⁻¹' (b ⁻¹' V) := by
    ext Γ
    exact hEq (Γ,UpperHalfPlane.I)
  have hF : (finiteSmoothBall C r F) ⁻¹' U =
      (fun q => toProperGHP (finiteCodeProper F q)) ⁻¹' (b ⁻¹' V) := by
    ext q
    change finiteSmoothBall C r F q ∈ U ↔ b (toProperGHP (finiteCodeProper F q)) ∈ V
    rw [finiteCodeClass_eq_native C F]
    exact hEq (markedCoordinates F q)
  rw [hWP,hF,← Measure.map_apply (measurable_quotientClass C) (hV.preimage hb),
    ← Measure.map_apply (measurable_finiteCodeClass C F) (hV.preimage hb)]
  exact congrArg (fun μ : Measure ProperGHP => μ (b ⁻¹' V))
    (actual_wp_strict_marked_code_class_law C hN D)

theorem wpSmoothBallLaw_forget (B : SourceBundle M hc) (C : QuotientClassicalGeometry)
    (N : ℕ) (hs : WP.Stable 0 (N+2)) (r : ℝ≥0) :
    (wpSmoothBallLaw B C N hs r).map (forgetNativeSmoothBall C r) =
      (wpGHPLaw C B 0 (N+2) hs).map (fun x => measuredBall x r) := by
  let b (x : ProperGHP) := measuredBall x r
  have hb : Measurable b := measurable_properClosedBall r
  have hm : Measurable (fun Γ : SurfaceGroup => nativeSmoothBall C r (Γ,UpperHalfPlane.I)) :=
    (measurable_nativeSmoothBall C r).comp (measurable_id.prodMk measurable_const)
  change ((surfaceRootedWPLaw B 0 (N+2) hs).map
    (fun Γ => nativeSmoothBall C r (Γ,UpperHalfPlane.I))).map (forgetNativeSmoothBall C r) =
    ((surfaceRootedWPLaw B 0 (N+2) hs).map (quotientClass C)).map b
  rw [Measure.map_map (measurable_forgetNativeSmoothBall C r) hm,
    Measure.map_map hb (measurable_quotientClass C)]
  rfl

theorem starSmoothBallLaw_forget (C : QuotientClassicalGeometry) (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType) (r : ℝ≥0) :
    ((supportedSeedLaw S).map (starSmoothBall C r R)).map (forgetNativeSmoothBall C r) =
      (infiniteClassLaw R S).map (fun x => measuredBall x r) := by
  let b (x : ProperGHP) := measuredBall x r
  have hb : Measurable b := measurable_properClosedBall r
  change _ = ((supportedSeedLaw S).map (supportedGraftClass R)).map b
  rw [Measure.map_map (measurable_forgetNativeSmoothBall C r) (measurable_starSmoothBall C r R),
    Measure.map_map hb (measurable_supportedGraftClass C R)]
  congr 1
  funext d
  change forgetNativeSmoothBall C r (starSmoothBall C r R d) = b (supportedGraftClass R d)
  rw [supportedGraftClass_eq_native C R d (R d)]
  rfl

theorem actual_smooth_observations_agree (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (q : SupportedJoined)
    (h : ActualClassSmoothSuccess C F R r (supportedJoinedInclusion q)) :
    finiteSmoothBall C r F (supportedJoinedFiniteMark q) =
      starSmoothBall C r R (supportedJoinedNativeMark q) := by
  rcases q with ⟨⟨a,d,w⟩,hsupp⟩
  rcases h with ⟨hq,e,he,RI,_,_,_,hSmooth⟩
  change (Sum.inr d : CompleteWithCemetery) = Sum.inr e at he
  have hd : d = e := Sum.inr.inj he
  subst e
  change nativeSmoothBall C r
      (markedGroup F ⟨a.1.1,hsupp.1⟩,developedPoint F ⟨a.1.1,hsupp.1⟩) =
    nativeSmoothBall C r (actualGraftGroup (R ⟨attachSource d w,hsupp.2⟩).atlas
      (R ⟨attachSource d w,hsupp.2⟩).holonomy,seedPoint (attachSource d w))
  have hG := actual_graft_group_unique (R ⟨attachSource d w,hsupp.2⟩) RI
  rw [hG]
  exact Quot.sound hSmooth

/-- The original same-sample smooth window comparison bounds every
measurable event on the smooth observation carrier. -/
theorem smooth_ball_tv_le_class_coupling_failure (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (Q : Measure CodeJoined)
    [IsProbabilityMeasure Q] (N : ℕ) (hN : 0 < N) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (hc : Q.map (fun p => p.1.1.1) = markedCodeLaw 0 N)
    (hs : Q.map Prod.snd = rootSourceLaw S)
    (E : Set CodeJoined) (hE : MeasurableSet E)
    (hg : ∀ᵐ p ∂Q, p ∉ E → ActualClassSmoothSuccess C F R r p) :
    totalVariationDistance ((strictMarkedLaw N).map (finiteSmoothBall C r F))
      ((supportedSeedLaw S).map (starSmoothBall C r R)) ≤ Q.real E := by
  let μ := supportedJoinedLaw Q
  let i := supportedJoinedInclusion
  have hi := supportedJoinedInclusion_measurableEmbedding.measurable
  have hm : μ.map i = Q := supportedJoinedInclusion_map_eq Q N hN S he hc hs
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).mp (hm.symm ▸ inferInstanceAs (IsProbabilityMeasure Q))
  let f := finiteSmoothBall C r F ∘ supportedJoinedFiniteMark
  let g := starSmoothBall C r R ∘ supportedJoinedNativeMark
  have hf : Measurable f := (measurable_finiteSmoothBall C r F).comp measurable_supportedJoinedFiniteMark
  have h'g : Measurable g := (measurable_starSmoothBall C r R).comp measurable_supportedJoinedNativeMark
  have hAgree : ∀ᵐ q ∂μ, i q ∉ E → f q = g q := by
    have hg' : ∀ᵐ p ∂μ.map i, p ∉ E → ActualClassSmoothSuccess C F R r p := hm.symm ▸ hg
    filter_upwards [ae_of_ae_map hi.aemeasurable hg'] with q hq hnot
    exact actual_smooth_observations_agree C r F R q (hq hnot)
  apply totalVariationDistance_le
  intro U hU
  rw [← supportedJoinedLaw_finiteMark Q N hN S he hc hs,
    ← supportedJoinedLaw_nativeMark Q N hN S he hc hs,
    Measure.map_map (measurable_finiteSmoothBall C r F) measurable_supportedJoinedFiniteMark,
    Measure.map_map (measurable_starSmoothBall C r R) measurable_supportedJoinedNativeMark]
  change |(μ.map f U).toReal - (μ.map g U).toReal| ≤ _
  rw [Measure.map_apply hf hU,Measure.map_apply h'g hU]
  have hmap : Q.real E = μ.real (i ⁻¹' E) := by
    rw [← hm,Measure.real,Measure.real,Measure.map_apply hi hE]
  rw [hmap]
  apply (abs_measureReal_sub_le_measureReal_symmDiff
    (hU.preimage hf).nullMeasurableSet (hU.preimage h'g).nullMeasurableSet).trans
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
    filter_upwards [hAgree] with q hq
    intro hmem
    by_contra hnot
    have hEq := hq hnot
    rcases hmem with hmem | hmem
    · exact hmem.2 (by simpa only [mem_preimage,hEq] using hmem.1)
    · exact hmem.2 (by simpa only [mem_preimage,hEq.symm] using hmem.1)))

end WP.V5.Brownian.BC.WPQStarClassCoupling
