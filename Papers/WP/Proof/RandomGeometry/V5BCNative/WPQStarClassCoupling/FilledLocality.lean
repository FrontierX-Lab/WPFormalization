import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.Subscale
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledLocality
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup

/-! Deterministic transfer on the genuine common finite/infinite coupling
sample used for N.2. The observations use the actual filled metric and
unnormalized area on each original source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry SmoothNativeBalls PhysicalLabelCutoff
open RootSourceAttachment
open FiniteUniformRootMark FiniteMarkedBorel InfiniteAreaClassLaw InfiniteGraftBorel
open GraftRealizationProposal QInfiniteRealization WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.FN
open WP.V5.Local.BallBorel WP.V5.Local.SurfaceRooting WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Stage1
open WP.V5.MeasuredGeometry WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicCusps

abbrev finiteMarkedLift (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    SL2Lift (Deck (markedGroup F q)) :=
  OpeningHead.finiteAtlasLift (markedRealization F q).atlas (markedRealization F q).holonomy

local instance finiteMarkedLiftDiscrete (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete _ (finiteMarkedLift F q)

local instance finiteMarkedLiftFree (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (markedGroup F q).property.2
  exact CoherentLift.lift_free _ (finiteMarkedLift F q)

local instance infiniteMarkedLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.classicalLift_discrete _ (seedNativeGroup R d).property.2

local instance infiniteMarkedLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ :=
  CoherentLift.classicalLift_free _ (seedNativeGroup R d).property.2

def finiteMarkedOldPoint (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    WP.Geometry.HyperbolicModel.OrbitSurface (finiteMarkedLift F q).group :=
  WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteMarkedLift F q).group (developedPoint F q)

/-- The actual regularization at the original retained finite area mark on
the same exact finite-code surface. -/
def finiteMarkedFilledPointed (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    ProperPointedMeasured :=
  groupPointed (finiteMarkedLift F q).group (oldPoint _ (finiteMarkedOldPoint F q))

def finiteMarkedShallowSeeds (F : ClassicalFiniteGeometrySource) (τ : ℝ) : Set StrictMarkedCode :=
  {q | finiteMarkedOldPoint F q ∈ groupRootDepthCore (finiteMarkedLift F q).group τ}

theorem finite_marked_deep_seed_iff_original_root_window
    (F : ClassicalFiniteGeometrySource) (τ : ℝ) (q : StrictMarkedCode) :
    q ∉ finiteMarkedShallowSeeds F τ ↔
      (markedRootedSurface F q).val ∈ shortParabolicRootEvent (2*rootDepthParameter τ) := by
  let G := markedGroup F q
  let l := finiteMarkedLift F q
  let o := developedPoint F q
  let h := modelFrame (o,0)
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group o ∉
    groupRootDepthCore l.group τ ↔
      (reframedSurface G h).val ∈ shortParabolicRootEvent (2*rootDepthParameter τ)
  rw [old_root_not_in_groupDepthCore_iff l.group,reframe_cusp_event_iff_lift_at G l h o
    (modelFrame_smul_I (o,0))]
  exact primitive_short_parabolic_iff_short_parabolic l.group o (2*rootDepthParameter τ)

theorem measurableSet_finiteMarkedShallowSeeds (F : ClassicalFiniteGeometrySource) (τ : ℝ) :
    MeasurableSet (finiteMarkedShallowSeeds F τ) := by
  have hm := measurable_subtype_coe.comp (measurable_markedRootedSurface F)
  have hEvent := (measurableSet_shortParabolicRootEvent (2*rootDepthParameter τ)).preimage hm
  have he : finiteMarkedShallowSeeds F τ =
      (fun q : StrictMarkedCode => (markedRootedSurface F q).val) ⁻¹'
        (shortParabolicRootEvent (2*rootDepthParameter τ))ᶜ := by
    classical
    ext q
    change q ∈ finiteMarkedShallowSeeds F τ ↔
      (markedRootedSurface F q).val ∉ shortParabolicRootEvent (2*rootDepthParameter τ)
    simpa only [not_not] using not_congr (finite_marked_deep_seed_iff_original_root_window F τ q)
  rw [he,preimage_compl]
  exact hEvent.compl

/-- The exact existing original old observed ball on a marked finite code
and a supported native seed yields exactly matching filled balls when the
original cusp-depth cutoff holds. -/
theorem filled_ball_eq_of_finite_marked_and_native_old_ball_eq
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (q : StrictMarkedCode) (d : SupportedSeed)
        (r : ℝ≥0), r₀ ≤ r → q ∈ finiteMarkedShallowSeeds F τ → d ∈ nativeShallowSeeds A τ →
        measuredBall (finiteMarkedClass C F q) r = measuredBall (supportedGraftClass A d) r →
        compactBallGHP (finiteMarkedFilledPointed F q) R = compactBallGHP (nativeFilledPointed A d) R := by
  obtain ⟨r₀,hr₀,hLocal⟩ := group_filled_ball_eq_of_native_quotientBallAt_eq R τ hτ
  refine ⟨r₀,hr₀,?_⟩
  intro C F A q d r hr hq hd hOld
  rw [supportedGraftClass_eq_native C A d (A d)] at hOld
  unfold finiteMarkedClass nativeClass at hOld
  rw [measuredBall_mk,measuredBall_mk] at hOld
  exact hLocal C (markedGroup F q) (seedNativeGroup A d) (finiteMarkedLift F q) (seedNativeLift A d)
    (developedPoint F q) (seedPoint d.val) r hr hq hd hOld

/-- For an exact sufficiently large old observation, the finite root has
the same original depth classification as the native coupled root. -/
theorem finite_shallow_iff_native_shallow_of_old_ball_eq
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (q : StrictMarkedCode) (d : SupportedSeed)
    (r : ℝ≥0) (hr : 0 < r) (τ : ℝ) (hLarge : rootDepthParameter τ ≤ (r:ℝ))
    (hOld : measuredBall (finiteMarkedClass C F q) r = measuredBall (supportedGraftClass A d) r) :
    q ∈ finiteMarkedShallowSeeds F τ ↔ d ∈ nativeShallowSeeds A τ := by
  rw [supportedGraftClass_eq_native C A d (A d)] at hOld
  unfold finiteMarkedClass nativeClass at hOld
  rw [measuredBall_mk,measuredBall_mk] at hOld
  exact group_root_shallow_iff_of_quotientBallAt_eq C (markedGroup F q) (seedNativeGroup A d)
    (finiteMarkedLift F q) (seedNativeLift A d) (developedPoint F q) (seedPoint d.val) r hr τ hLarge hOld

theorem actual_raw_success_old_ball_eq
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (p : CodeJoined) (r : ℝ≥0)
    (hp : ActualClassSmoothSuccess C F A r p)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    measuredBall (finiteMarkedClass C F ⟨p.1.1.1,hq⟩) r =
      measuredBall (supportedGraftClass A ⟨attachSource d p.2.2,hs⟩) r := by
  obtain ⟨hq',d',hd',RI,_,_,_,hRel⟩ := hp
  have hdd : d' = d := Sum.inr.inj (hd'.symm.trans hd)
  subst d'
  rw [supportedGraftClass_eq_native C A ⟨attachSource d p.2.2,hs⟩ RI]
  obtain ⟨i,hRoot,hArea,_⟩ := hRel
  unfold finiteMarkedClass nativeClass
  rw [measuredBall_mk,measuredBall_mk]
  exact Quot.sound ⟨i,hRoot,hArea⟩

/-- The recorded original successful raw coupling sample retains its exact
filled ball on the original shallow-root event. The two filled points use
the original marked code and attached native seed of the same raw (p). -/
theorem filled_ball_eq_of_actual_raw_success
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (p : CodeJoined) (r : ℝ≥0),
        r₀ ≤ r → ActualClassSmoothSuccess C F A r p →
        ∀ (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
          (d : CompleteDecoration) (_hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)),
          let q : StrictMarkedCode := ⟨p.1.1.1,hq⟩
          let seed : SupportedSeed := ⟨attachSource d p.2.2,hs⟩
          q ∈ finiteMarkedShallowSeeds F τ → seed ∈ nativeShallowSeeds A τ →
          compactBallGHP (finiteMarkedFilledPointed F q) R =
            compactBallGHP (nativeFilledPointed A seed) R := by
  obtain ⟨r₀,hr₀,hLocal⟩ := filled_ball_eq_of_finite_marked_and_native_old_ball_eq R τ hτ
  refine ⟨r₀,hr₀,?_⟩
  intro C F A p r hr hp hq d hd hs q seed hqDeep hsDeep
  exact hLocal C F A q seed r hr hqDeep hsDeep
    (actual_raw_success_old_ball_eq C F A p r hp hq d hd hs)

/-- On the actual successful raw sample, it suffices to trim the original
native root. Equality of the old observations supplies the finite cutoff. -/
theorem filled_ball_eq_of_actual_raw_success_of_native_shallow
    (R : ℝ≥0) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (p : CodeJoined) (r : ℝ≥0),
        r₀ ≤ r → ActualClassSmoothSuccess C F A r p →
        ∀ (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
          (d : CompleteDecoration) (_hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)),
          let q : StrictMarkedCode := ⟨p.1.1.1,hq⟩
          let seed : SupportedSeed := ⟨attachSource d p.2.2,hs⟩
          seed ∈ nativeShallowSeeds A τ →
          compactBallGHP (finiteMarkedFilledPointed F q) R =
            compactBallGHP (nativeFilledPointed A seed) R := by
  obtain ⟨s₀,hs₀,hLocal⟩ := filled_ball_eq_of_finite_marked_and_native_old_ball_eq R τ hτ
  let r₀ := s₀+1
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨r₀,hr₀,?_⟩
  intro C F A p r hr hp hq d hd hs q seed hSeed
  have hOld := actual_raw_success_old_ball_eq C F A p r hp hq d hd hs
  have hLarge : rootDepthParameter τ ≤ (r:ℝ) := by
    have h₁ : (1:ℝ) ≤ (r:ℝ) := by
      exact_mod_cast (le_add_of_nonneg_left s₀.2 : 1 ≤ r₀).trans hr
    exact (root_depth_parameter_le_inner τ hτ).trans
      ((WP.V5.Spectral.CuspAngularNorm.normInnerCut_le_outer.trans (by norm_num)).trans h₁)
  have hFinite := (finite_shallow_iff_native_shallow_of_old_ball_eq C F A q seed r (hr₀.trans_le hr)
    τ hLarge hOld).mpr hSeed
  exact hLocal C F A q seed r ((le_add_of_nonneg_right zero_le_one).trans hr) hFinite hSeed hOld

end WP.V5.Brownian.BC.WPQStarClassCoupling
