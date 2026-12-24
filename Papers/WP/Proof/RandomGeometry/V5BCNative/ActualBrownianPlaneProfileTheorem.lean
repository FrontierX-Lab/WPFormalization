import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneTheorem
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRootedProfileFromGPLaws

/-! Corollary 21.2, on the same raw Weil–Petersson samples and
Brownian plane as Theorem 21.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

universe u v w
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteMarkedBorel FiniteUniformRootMark
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

local instance (A : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift A d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup A d)) (seedNativeLift A d)

local instance (A : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift A d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup A d)) (seedNativeGroup A d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup A d)) (seedNativeLift A d)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete (Deck (markedGroup F q)) (finiteMarkedLift F q)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (markedGroup F q)) (markedGroup F q).property.2
  exact CoherentLift.lift_free (Deck (markedGroup F q)) (finiteMarkedLift F q)

open WP.Geometry.HyperbolicModel.OrbitSurface (fullAreaProfile)

private abbrev nativePhysicalRoot (A : SupportedRealizations) (d : SupportedSeed) :=
  WP.Geometry.HyperbolicModel.OrbitSurface.projection (seedNativeLift A d).group (seedPoint d.val)

private abbrev finitePhysicalRoot (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :=
  WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteMarkedLift F q).group (developedPoint F q)

/-- Original full-area ball of the area-rooted native q-star sample. -/
def nativeRootedBallArea (A : SupportedRealizations) (d : SupportedSeed) (r : ℝ) : ℝ≥0∞ :=
  WP.Geometry.HyperbolicModel.OrbitSurface.area (seedNativeLift A d).group
    (closedBall (nativePhysicalRoot A d) r)

/-- Original full-area ball of the physically marked finite WP sphere. -/
def finiteRootedBallArea (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) (r : ℝ) : ℝ≥0∞ :=
  WP.Geometry.HyperbolicModel.OrbitSurface.area (finiteMarkedLift F q).group
    (closedBall (finitePhysicalRoot F q) r)

/-- The full native area in the original Brownian-plane units. -/
def nativeRootedAreaProfile (A : SupportedRealizations) (d : SupportedSeed) (L : ℝ) : C(ℝ≥0,ℝ) :=
  fullAreaProfile (seedNativeLift A d).group (nativePhysicalRoot A d) L vWP

/-- The full finite WP area in the same units. -/
def finiteRootedAreaProfile (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) (L : ℝ) : C(ℝ≥0,ℝ) :=
  fullAreaProfile (finiteMarkedLift F q).group (finitePhysicalRoot F q) L vWP

/-- Original native ball area with the coherent lift supplied by the
limit theorem on the same underlying surface and distinguished point. -/
def nativeRootedBallAreaOfExistence (A : SupportedRealizations) (h : NativeSeedLiftExists A)
    (d : SupportedSeed) (r : ℝ) : ℝ≥0∞ :=
  let l := seedNativeLiftOfExistence A h d
  let _ : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck (seedNativeGroup A d)) l
  let _ : IsCancelSMul (Deck (seedNativeGroup A d)) ℍ :=
    CoherentLift.native_free_of_torsionFree _ (seedNativeGroup A d).property.2
  let _ : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck (seedNativeGroup A d)) l
  WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
    (closedBall (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (seedPoint d.val)) r)

/-- The original native area profile with the same explicit lift certificate. -/
def nativeRootedAreaProfileOfExistence (A : SupportedRealizations) (h : NativeSeedLiftExists A)
    (d : SupportedSeed) (L : ℝ) : C(ℝ≥0,ℝ) :=
  let l := seedNativeLiftOfExistence A h d
  let _ : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck (seedNativeGroup A d)) l
  let _ : IsCancelSMul (Deck (seedNativeGroup A d)) ℍ :=
    CoherentLift.native_free_of_torsionFree _ (seedNativeGroup A d).property.2
  let _ : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck (seedNativeGroup A d)) l
  fullAreaProfile l.group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (seedPoint d.val)) L vWP

theorem nativeRootedBallAreaOfExistence_eq (A : SupportedRealizations) (h : NativeSeedLiftExists A)
    (d : SupportedSeed) (r : ℝ) :
    nativeRootedBallAreaOfExistence A h d r = nativeRootedBallArea A d r := rfl

theorem nativeRootedAreaProfileOfExistence_eq (A : SupportedRealizations) (h : NativeSeedLiftExists A)
    (d : SupportedSeed) (L : ℝ) :
    nativeRootedAreaProfileOfExistence A h d L = nativeRootedAreaProfile A d L := rfl

private theorem plane_fullSupport_map {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure NonnegativeProperPlanePaths) (good : Set NonnegativeProperPlanePaths)
    (Q : ProbabilityMeasure good) (hQ : Q.map Subtype.val = μ)
    (read : NonnegativeProperPlanePaths → X) (hRead : Measurable read) :
    Q.map (read ∘ Subtype.val) = μ.map read := by
  have hQ' : Q.toMeasure.map Subtype.val = μ.toMeasure := congrArg ProbabilityMeasure.toMeasure hQ
  apply Subtype.ext
  change (Q.toMeasure.map (read ∘ Subtype.val)) = μ.toMeasure.map read
  rw [←Measure.map_map hRead measurable_subtype_coe,hQ']

/-- The radial profiles and volume exponents from the original two
full-area GP limits, on the same finite marks and native area-root law. -/
theorem actual_radial_profile_of_original_raw_laws
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (B : SourceBundle M hc)
    (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
    (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
    (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
    (S : ClassicalSpineSource halfType) (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hNatProb : IsProbabilityMeasure (supportedSeedLaw S))
    (hRaw : ∀ L : Ioi (0 : ℝ), IsProbabilityMeasure
      (nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property) ((vWP*(L:ℝ)^4)⁻¹).toNNReal))
    (hRawWeak :
      let raw (L : Ioi (0 : ℝ)) : ProbabilityMeasure ProperGP :=
        ⟨nativeScaledRawProperLaw A S (L:ℝ)⁻¹ (inv_pos.mpr L.property)
          ((vWP*(L:ℝ)^4)⁻¹).toNNReal, hRaw L⟩
      Tendsto raw atTop (𝓝 (μP.map (fun w => toProperGP (labelledPlane w.val)))))
    (hFiniteWeak : ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
      let rawFinite (n : ℕ) : ProbabilityMeasure ProperGP :=
        ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
          (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
          finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
      Tendsto rawFinite atTop (𝓝 (μP.map (fun w => toProperGP (labelledPlane w.val)))))
    (hAC : ∀ᵐ w ∂μP.toMeasure, PlaneRadialAbsoluteContinuity w) :
    ∃ (hLift : NativeSeedLiftExists A)
      (profile : NonnegativeProperPlanePaths → C(ℝ≥0,ℝ)) (_hProfile : Measurable profile)
      (hNative : IsProbabilityMeasure (supportedSeedLaw S))
      (hFinite : ∀ n : ℕ, IsProbabilityMeasure (strictMarkedLaw (n+1))),
      (∀ᵐ w ∂μP.toMeasure, ∀ r : ℝ≥0, profile w r = (planeClosedBallArea w r).toReal) ∧
      let native : ProbabilityMeasure SupportedSeed := ⟨supportedSeedLaw S,hNative⟩
      let finite (n : ℕ) : ProbabilityMeasure StrictMarkedCode := ⟨strictMarkedLaw (n+1),hFinite n⟩
      let limit := μP.map profile
      Tendsto (fun L : Ioi (0:ℝ) => native.map (fun d => nativeRootedAreaProfileOfExistence A hLift d L))
        atTop (𝓝 limit) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun L : Ioi (0:ℝ) => native.toMeasure
        {d | ε ≤ |Real.log (nativeRootedBallAreaOfExistence A hLift d L).toReal / Real.log (L:ℝ) - 4|})
          atTop (𝓝 0)) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
        Tendsto (fun n => (finite n).map (fun q => finiteRootedAreaProfile F q (L n)))
          atTop (𝓝 limit) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (finite n).toMeasure
          {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
            atTop (𝓝 0) := by
  obtain ⟨good,hGood,hNull,hACGood,profile,hProfile,hValues⟩ :=
    exists_measurable_planeRadialProfile μP hAC
  obtain ⟨Q,_,hQ⟩ := probability_plane_on_full_borel_support μP good hGood hNull
  have hProperGP : Measurable (fun w : NonnegativeProperPlanePaths => toProperGP (labelledPlane w.val)) :=
    continuous_properGHPToGP.measurable.comp measurable_nonnegative_labelledPlane_proper
  have hQGP : Q.map (fun w : good => toProperGP (labelledPlane w.val.val)) =
      μP.map (fun w => toProperGP (labelledPlane w.val)) := plane_fullSupport_map μP good Q hQ _ hProperGP
  have hQProfile : Q.map (fun w : good => properLimitAreaProfile (labelledPlane w.val.val)
      (labelledPlane_null_sphere_of_radial_absCont w.val.val (hACGood w.val w.property))) =
      μP.map profile := by
    have he : (fun w : good => properLimitAreaProfile (labelledPlane w.val.val)
        (labelledPlane_null_sphere_of_radial_absCont w.val.val (hACGood w.val w.property))) =
        profile ∘ Subtype.val := by
      funext w
      apply ContinuousMap.ext
      intro r
      exact (hValues w.val w.property r).symm
    rw [he,plane_fullSupport_map μP good Q hQ profile hProfile]
  have hFinProb (n : ℕ) : IsProbabilityMeasure (strictMarkedLaw (n+1)) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val _ (by omega)]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ _ (by omega)
  let nativeProb : ProbabilityMeasure SupportedSeed := ⟨supportedSeedLaw S,hNatProb⟩
  let PF' (n : ℕ) : ProbabilityMeasure StrictMarkedCode := ⟨strictMarkedLaw (n+1),hFinProb n⟩
  let limit := μP.map profile
  have hValuesAE : ∀ᵐ w ∂μP.toMeasure, ∀ r : ℝ≥0, profile w r = (planeClosedBallArea w r).toReal := by
    filter_upwards [ae_iff.mpr hNull] with q hq
    exact hValues q hq
  refine ⟨native_seed_lifts_exist A,profile,hProfile,hNatProb,hFinProb,hValuesAE,?_⟩
  have hCofinal (a : ℝ) : ∃ z : Ioi (0:ℝ), a ≤ (z:ℝ) :=
    ⟨⟨max a 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right a 1))⟩,le_max_left _ _⟩
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (Subtype.mono_coe _) hCofinal
  let _ : (atTop : Filter (Ioi (0:ℝ))).IsCountablyGenerated := by
    rw [←comap_embedding_atTop (e := (Subtype.val : Ioi (0:ℝ) → ℝ)) (fun _ _ => Iff.rfl) hCofinal]
    infer_instance
  have hBorelG : Measurable (seedNativeGroup A) :=
    measurable_actualGroup_family (fun d : SupportedSeed => d.val) measurable_subtype_coe A
  have hBorelo : Measurable (fun d : SupportedSeed => seedPoint d.val) :=
    measurable_seedPoint.comp measurable_subtype_coe
  have hNativeSeq (s : ℕ → Ioi (0:ℝ)) (hs' : Tendsto s atTop atTop) :
      Tendsto (fun n => nativeProb.map (fun d => nativeRootedAreaProfile A d (s n))) atTop (𝓝 limit) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => nativeProb.toMeasure
        {d | ε ≤ |Real.log (nativeRootedBallArea A d (s n)).toReal / Real.log (s n:ℝ)-4|}) atTop (𝓝 0) := by
    let L (n : ℕ) : ℝ := s n
    have hL (n : ℕ) : 0 < L n := (s n).property
    let rescale (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
    have hObs (n : ℕ) : Measurable (rescale n) :=
      continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale _ _ _)
    let rawNative (n : ℕ) : ProbabilityMeasure ProperGP :=
      ⟨nativeScaledRawProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hRaw (s n)⟩
    have he (n : ℕ) : nativeProb.map (rescale n ∘ supportedGraftClass A) = rawNative n := by
      apply Subtype.ext
      change (supportedSeedLaw S).map (rescale n ∘ supportedGraftClass A) =
        ((supportedSeedLaw S).map (supportedGraftClass A)).map (rescale n)
      rw [Measure.map_map (hObs n) (measurable_supportedGraftClass C A)]
    have hFirst : Tendsto (fun n => nativeProb.map (rescale n ∘ supportedGraftClass A)) atTop
        (𝓝 (Q.map (fun w : good => toProperGP (labelledPlane w.val.val)))) := by
      rw [hQGP]
      simp_rw [he]
      simpa only [rawNative,L,Function.comp_def] using hRawWeak.comp hs'
    have hRawEq : (fun d : SupportedSeed => toProperGHP (quotientPointedAt C (seedNativeGroup A d)
        (projection (seedNativeGroup A d) (seedPoint d.val)))) = supportedGraftClass A := by
      funext d
      exact (supportedGraftClass_eq_native C A d (A d)).symm
    have h := @actual_rooted_profile_of_original_raw_weak
      (fun _ => SupportedSeed) (fun _ => inferInstance) good inferInstance C (fun _ => nativeProb) Q
      (fun _ => seedNativeGroup A) (fun _ => hBorelG) (fun _ d => seedPoint d.val) (fun _ => hBorelo)
      (fun _ => seedNativeLift A) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
      L hL (hVal.comp hs') Subtype.val measurable_subtype_coe
      (fun w => hACGood w.val w.property) (by
        simp_rw [hRawEq]
        simpa only [rescale,Function.comp_def] using hFirst)
    simpa only [hQProfile,nativeRootedAreaProfile,nativeRootedBallArea,L,limit] using h
  refine ⟨tendsto_of_seq_tendsto (fun s hs' => (hNativeSeq s hs').1),
    (fun ε hε => tendsto_of_seq_tendsto (fun s hs' => (hNativeSeq s hs').2 ε hε)),?_⟩
  intro L hL hLim hMeso
  let rescale (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹
    (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal
  have hObs (n : ℕ) : Measurable (rescale n) :=
    continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale _ _ _)
  let rawFinite (n : ℕ) : ProbabilityMeasure ProperGP :=
    ⟨finiteScaledRawProperLaw C B (n+1) (hs n) (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
      finiteScaledRawProperLaw_probability C F B (n+1) (by omega) (hs n) (W n) (D n) _ _ _⟩
  have he (n : ℕ) : (PF' n).map (rescale n ∘ finiteMarkedClass C F) = rawFinite n := by
    apply Subtype.ext
    change (strictMarkedLaw (n+1)).map (rescale n ∘ finiteMarkedClass C F) =
      (wpGHPLaw C B 0 ((n+1)+2) (hs n)).map (rescale n)
    rw [actual_wp_strict_marked_code_class_law C (by omega) (D n),
      Measure.map_map (hObs n) (measurable_finiteCodeClass C F)]
    simp_rw [finiteCodeClass_eq_native C F]
  have hSecond : Tendsto (fun n => (PF' n).map (rescale n ∘ finiteMarkedClass C F)) atTop
      (𝓝 (Q.map (fun w : good => toProperGP (labelledPlane w.val.val)))) := by
    rw [hQGP]
    simpa only [he] using hFiniteWeak L hL hLim hMeso
  have h := @actual_rooted_profile_of_original_raw_weak
    (fun _ => StrictMarkedCode) (fun _ => inferInstance) good inferInstance C PF' Q
    (fun _ => markedGroup F) (fun _ => measurable_markedGroup F)
    (fun _ => developedPoint F) (fun _ => measurable_developedPoint F)
    (fun _ => finiteMarkedLift F) (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    L hL hLim Subtype.val measurable_subtype_coe (fun w => hACGood w.val w.property) hSecond
  simpa only [hQProfile,finiteRootedAreaProfile,finiteRootedBallArea,PF'] using h

/-- The original radial laws and the logarithmic exponent for the native
infinite surface and every finite mesoscopic scale. The continuous limit
profile reads the natural area on the same coded plane. -/
theorem actual_Corollary21_2_of_BC_CLG_sources :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
          (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
          (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
        (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
        StrictFiniteBCContourLeafInputs F μS ΩF PF tree hTree →
        (∀ᵐ w ∂μP.toMeasure, PlaneRadialAbsoluteContinuity w) →
        ∃ (hLift : NativeSeedLiftExists A)
          (profile : NonnegativeProperPlanePaths → C(ℝ≥0,ℝ)) (_hProfile : Measurable profile)
          (hNative : IsProbabilityMeasure (supportedSeedLaw S))
          (hFinite : ∀ n : ℕ, IsProbabilityMeasure (strictMarkedLaw (n+1))),
          (∀ᵐ w ∂μP.toMeasure, ∀ r : ℝ≥0, profile w r = (planeClosedBallArea w r).toReal) ∧
          let native : ProbabilityMeasure SupportedSeed := ⟨supportedSeedLaw S,hNative⟩
          let finite (n : ℕ) : ProbabilityMeasure StrictMarkedCode := ⟨strictMarkedLaw (n+1),hFinite n⟩
          let limit := μP.map profile
          Tendsto (fun L : Ioi (0:ℝ) => native.map (fun d => nativeRootedAreaProfileOfExistence A hLift d L))
            atTop (𝓝 limit) ∧
          (∀ ε : ℝ, 0 < ε → Tendsto (fun L : Ioi (0:ℝ) => native.toMeasure
            {d | ε ≤ |Real.log (nativeRootedBallAreaOfExistence A hLift d L).toReal / Real.log (L:ℝ) - 4|})
              atTop (𝓝 0)) ∧
          ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
            Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
            Tendsto (fun n => (finite n).map (fun q => finiteRootedAreaProfile F q (L n)))
              atTop (𝓝 limit) ∧
            ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (finite n).toMeasure
              {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
                atTop (𝓝 0) := by
  obtain ⟨spineScale,hSpineScale,hFull⟩ :=
    actual_Theorem21_1_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw hFiniteSource hAC
  obtain ⟨_, _, hRaw, _, hRawWeak, hFiniteWeak⟩ :=
    hFull C F A B hs W D S ΩB νB BB hBB Z hZ hPath μS μP
      hGeo hMarks hTangent ΩF PF tree hTree hTreeLaw hFiniteSource
  have hEscape := actual_source_escape_of_any_positive_scale spineScale hSpineScale
    halfType S ΩB νB BB hBB Z hZ hPath
  exact actual_radial_profile_of_original_raw_laws C F A B hs W D S μP
    (supportedSeedLaw_probability S hEscape) hRaw hRawWeak
    (fun L hL hLim hMeso => (hFiniteWeak L hL hLim hMeso).2) hAC

open WP.V5.Brownian WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact CoherentLift.lift_free _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

/-- Corollary 21.2 on the original finite and infinite area-rooted
surfaces with the actual finite contour and area laws assembled from
the published Budd–Curien input. The original plane radial source
gives the null-sphere property used by the profile proof. -/
theorem actual_Corollary21_2_of_BC_developed_CLG_sources :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        ∀ (ΩF : ℕ → Type) [∀ n, MeasurableSpace (ΩF n)]
          (PF : ∀ n, Measure (ΩF n)) [∀ n, IsProbabilityMeasure (PF n)]
          (tree : ∀ n, ΩF n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
        (∀ n > 0, (PF n).map (tree n) = strictFiniteBCTreeLaw n) →
        ∀ (code : ∀ n, ΩF n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
        (hCodeLaw : ∀ n, (PF n).map (code n) = μS.toMeasure)
        (abscissa : StrictFiniteTree 0 → I → ℝ) (hMono : ∀ t, Monotone (abscissa t))
        (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
        (good : ∀ n, Set (ΩF n))
        (hGood : Tendsto (fun n => PF n (good n)ᶜ) atTop (𝓝 0))
        (err : ∀ n, ΩF n → ℝ),
        let Γ (n : ℕ) (w : ΩF n) := finiteCofiniteGroup F (tree n w)
        let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
        let l (n : ℕ) (w : ΩF n) := finiteStrictLift F (tree n w)
        let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
        let X (n : ℕ) (w : ΩF n) := range (originalSphereUnitCuspProjection (l n w).group)
        let H (n : ℕ) (w : ΩF n) (j : Fin ((tree n w).val.1.numLeaves+2))
            (x : WP.Geometry.HyperbolicModel.OrbitSurface (l n w).group) :=
          liftForward (Γ n w).val (l n w) x ∈ cuspUnitHorocycle (F.realize (tree n w)).cusps j
        let d (n : ℕ) := 19 * Real.log (((n+1 : ℕ) : ℝ)) ^ 2
        let e (n : ℕ) := Real.log (8 * (((n+1 : ℕ) : ℝ)))
        let times (n : ℕ) (w : ΩF n) := actualFiniteContourLeafTimes n (tree n w)
        let time (q : StrictFiniteTree 0 × ℍ) :=
          developedContourTime (abscissa q.1)
            (((finiteOriginUnitFrame q.1 (F.realize q.1))⁻¹) • finiteOriginLift F q).re
        let contourTime (n : ℕ) (w : ΩF n × ℍ) := time (tree n w.1,w.2)
        let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
        let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
          (Γ n) (hΓ n) (times n) (fun i => (measurable_actualFiniteContourLeafTimes n i).comp (hTree n))
          (contourTime n) ((measurable_finiteOriginContourTime F abscissa hMono hAbscissa).comp
            (((hTree n).comp measurable_fst).prodMk measurable_snd))
        let distToHorocycle (n : ℕ) (w : ΩF n × (I × ℍ)) :=
          infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w.1).group w.2.2)
            (actualFiniteContourHorocycle F n (tree n w.1) w.2.1)
        let bm (n : ℕ) (w : ΩF n) (t u : I) :=
          cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) t u).toReal
        (∀ n w, w ∈ good n → ∀ x ∈ X n w, ∃ j y, H n w j y ∧ dist x y ≤ d n) →
        (∀ n w, w ∈ good n →
          ∃ (j : Fin ((tree n w).val.1.numLeaves+1)) (u v : WP.Geometry.HyperbolicModel.OrbitSurface (l n w).group),
            H n w ⟨(tree n w).val.1.numLeaves+1,by omega⟩ u ∧ H n w ⟨j.val,by omega⟩ v ∧ dist u v ≤ e n) →
        (∀ n w t u, |s n * actualFiniteContourProxyDistance F n (tree n w) t u - bm n w t u| ≤ err n w) →
        (∀ ε > 0, Tendsto (fun n => PF n {w | ε < err n w}) atTop (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun n => (PF n ⊗ₘ ρ n) {w | ε < s n * distToHorocycle n w}) atTop (𝓝 0)) →
        WeakInProbabilityToUniform PF (fun n => (ρ n).fst) →
        (∀ᵐ w ∂μP.toMeasure, PlaneRadialAbsoluteContinuity w) →
        ∃ (hLift : NativeSeedLiftExists A)
          (profile : NonnegativeProperPlanePaths → C(ℝ≥0,ℝ)) (_hProfile : Measurable profile)
          (hNative : IsProbabilityMeasure (supportedSeedLaw S))
          (hFinite : ∀ n : ℕ, IsProbabilityMeasure (strictMarkedLaw (n+1))),
          (∀ᵐ w ∂μP.toMeasure, ∀ r : ℝ≥0, profile w r = (planeClosedBallArea w r).toReal) ∧
          let native : ProbabilityMeasure SupportedSeed := ⟨supportedSeedLaw S,hNative⟩
          let finite (n : ℕ) : ProbabilityMeasure StrictMarkedCode := ⟨strictMarkedLaw (n+1),hFinite n⟩
          let limit := μP.map profile
          Tendsto (fun L : Ioi (0:ℝ) => native.map (fun d => nativeRootedAreaProfileOfExistence A hLift d L))
            atTop (𝓝 limit) ∧
          (∀ ε : ℝ, 0 < ε → Tendsto (fun L : Ioi (0:ℝ) => native.toMeasure
            {d | ε ≤ |Real.log (nativeRootedBallAreaOfExistence A hLift d L).toReal / Real.log (L:ℝ) - 4|})
              atTop (𝓝 0)) ∧
          ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
            Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
            Tendsto (fun n => (finite n).map (fun q => finiteRootedAreaProfile F q (L n)))
              atTop (𝓝 limit) ∧
            ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (finite n).toMeasure
              {q | ε ≤ |Real.log (finiteRootedBallArea F q (L n)).toReal / Real.log (L n) - 4|})
                atTop (𝓝 0) := by
  obtain ⟨spineScale,hSpineScale,hProfile⟩ :=
    actual_Corollary21_2_of_BC_CLG_sources (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W Dict S ΩB _ νB _ BB hBB Z hZ hPath μS μP S₀ P₀
    hGeo hMarks hTangent ΩF _ PF _ tree hTree hTreeLaw code hCode hCodeLaw
    abscissa hMono hAbscissa good hGood err Γ hΓ l s X H d e times time contourTime ρ _ distToHorocycle bm
    hDensity hOrigin hProxy hErr hNear hUniform hAC
  have hFinite := (actual_finite_marked_Y13_of_BC_developed_sources PF F μS tree hTree hTreeLaw code hCode
    hCodeLaw abscissa hMono hAbscissa good hGood err hDensity hOrigin hProxy hErr hNear hUniform).1
  exact hProfile C F A B hs W Dict S ΩB νB BB hBB Z hZ hPath μS μP hGeo hMarks hTangent
    ΩF PF tree hTree hTreeLaw hFinite hAC

end WP.V5.Brownian.BC.WPQStarClassCoupling
