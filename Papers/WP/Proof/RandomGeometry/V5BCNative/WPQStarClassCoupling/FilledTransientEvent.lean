import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBrownian
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.ParabolicClassCompletion
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Borel
import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Carrier
import Papers.WP.Proof.Local.ConformalWitness.NativeConformalReadout
import Papers.WP.Proof.Local.ConformalWitness.NativePoincareBorel

/-! The event needed in N.2 can be read on the actual infinite seed.
The finite original Poincaré sum labels the bad filled class set, whose
analyticity suffices for the deterministic-limit mixture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot InfiniteAreaClassLaw InfiniteGraftBorel QInfiniteRealization RootTV
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Stage1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Local.ConformalWitness
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.CuspDiskFamily

local instance transientLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance transientLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

private theorem supportedSeed_standardBorel : StandardBorelSpace SupportedSeed := by
  let (p : PatchShape) : StandardBorelSpace (Σ I : BlackPort p, OtherChildren p I × Spine (Real.pi/2)) :=
    countableSigma_standardBorel
  let _ : StandardBorelSpace InfiniteStarSeed := countableSigma_standardBorel
  exact measurableSet_seedSupport.standardBorel

/-- On the actual simply connected filled carrier, class parabolicity
is equivalent to divergence of the old complete hyperbolic series. -/
theorem native_filled_parabolic_iff_poincare_diverges (R : SupportedRealizations) (d : SupportedSeed)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ParabolicClass (toProperGHP (nativeFilledPointed R d)) ↔
      nativePoincareMass (seedNativeGroup R d) UpperHalfPlane.I = ⊤ := by
  rw [← not_ne_iff, native_poincareMass_finite_iff_summable]
  constructor
  · intro h
    exact actual_native_poincare_diverges_of_filled_plane (seedNativeGroup R d)
      (seedNativeLift R d) UpperHalfPlane.I
      (native_filled_conformal_plane_of_parabolic_class R d hRecognition h)
  · intro h
    let _ : SimplyConnectedSpace (FilledPoint (seedNativeLift R d).group) :=
      native_filled_simplyConnected R d
    let _ : NoncompactSpace (FilledPoint (seedNativeLift R d).group) :=
      ⟨fun h => not_compact_native_seed_filling R d ⟨h⟩⟩
    let _ : SecondCountableTopology (FilledPoint (seedNativeLift R d).group) :=
      filled_secondCountable (seedNativeLift R d).group
    obtain hp | hd := WP.V5.Local.simply_connected_uniformization (FilledPoint (seedNativeLift R d).group)
    · exact ⟨nativeFilledPointed R d,rfl,nativeFilledConformalRealization R d,Or.inl hp⟩
    · exact (h ((actual_native_poincare_summable_iff_lift (seedNativeGroup R d)
        (seedNativeLift R d) UpperHalfPlane.I).mpr
          (actual_poincare_summable_of_filled_disk (seedNativeLift R d).group UpperHalfPlane.I hd))).elim

/-- Every transient actual native filled class is represented by its
original marked subgroup with finite physical Poincaré mass. -/
def nativeFilledTransientClassSet (R : SupportedRealizations) : Set ProperGHP :=
  (fun d : SupportedSeed => toProperGHP (nativeFilledPointed R d)) ''
    {d | nativePoincareMass (seedNativeGroup R d) UpperHalfPlane.I ≠ ⊤}

theorem nativeFilledTransientClassSet_nullMeasurable (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (μ : ProbabilityMeasure ProperGHP) :
    NullMeasurableSet (nativeFilledTransientClassSet R) (μ : Measure ProperGHP) := by
  apply nullMeasurableSet_of_completed_analytic
  unfold nativeFilledTransientClassSet
  rw [image_image]
  let _ : StandardBorelSpace SupportedSeed := supportedSeed_standardBorel
  apply analyticSet_completedProperGHP_measurable_image _ (measurable_native_filled_class C R)
  have hm := (native_poincareMass_measurable UpperHalfPlane.I).comp
    (measurable_actualGroup_family Subtype.val measurable_subtype_coe R)
  exact (measurableSet_eq_fun hm measurable_const).compl

theorem nativeFilledTransientClassSet_subset_nonparabolic (R : SupportedRealizations)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    nativeFilledTransientClassSet R ⊆ {c : ProperGHP | ¬ ParabolicClass c} := by
  rintro _ ⟨d,hd,rfl⟩ h
  exact hd ((native_filled_parabolic_iff_poincare_diverges R d hRecognition).mp h)

theorem native_filled_plane_ae_of_transient_class_set_null (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hRecognition : ConformalPlaneIsometryRecognition)
    (hNull : nativeFilledClassLaw R S (nativeFilledTransientClassSet R) = 0) :
    ∀ᵐ d ∂supportedSeedLaw S,
      Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ) := by
  have hAvoid : ∀ᵐ c ∂nativeFilledClassLaw R S, c ∉ nativeFilledTransientClassSet R := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using hNull
  filter_upwards [ae_of_ae_map (measurable_native_filled_class C R).aemeasurable hAvoid] with d hd
  apply native_filled_conformal_plane_of_parabolic_class R d hRecognition
  apply (native_filled_parabolic_iff_poincare_diverges R d hRecognition).mpr
  by_contra h
  exact hd ⟨d,h,rfl⟩

/-- The actual native class law is almost surely parabolic when its
proved finite-Poincaré-mass image has zero probability. The original
range is universally measurable via the same actual seed coding. -/
theorem native_filled_class_parabolic_ae_of_transient_class_set_null
    (Q : QuotientClassicalGeometry) (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType) (hRecognition : ConformalPlaneIsometryRecognition)
    (ν : ProbabilityMeasure ProperGHP) (hν : (ν : Measure ProperGHP) = nativeFilledClassLaw R S)
    (hNull : nativeFilledClassLaw R S (nativeFilledTransientClassSet R) = 0) :
    ∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c := by
  let f (d : SupportedSeed) := toProperGHP (nativeFilledPointed R d)
  let C : Set ProperGHP := f '' univ
  have hf : Measurable f := measurable_native_filled_class Q R
  let _ : StandardBorelSpace SupportedSeed := supportedSeed_standardBorel
  have hC : NullMeasurableSet C (ν : Measure ProperGHP) := by
    apply nullMeasurableSet_of_completed_analytic
    change AnalyticSet ((fun c : ProperGHP => (c : ProperGHPCompletion)) '' (f '' univ))
    rw [image_image]
    exact analyticSet_completedProperGHP_measurable_image f hf univ MeasurableSet.univ
  have hLaw : (ν : Measure ProperGHP) = Measure.map f (supportedSeedLaw S) := hν
  have hOn : ∀ᵐ c ∂(ν : Measure ProperGHP), c ∈ C := by
    apply ae_iff.mpr
    change (ν : Measure ProperGHP) Cᶜ = 0
    rw [hLaw] at hC ⊢
    rw [Measure.map_apply₀ hf.aemeasurable hC.compl]
    have hEmpty : f ⁻¹' Cᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hd ⟨d,mem_univ d,rfl⟩
    rw [hEmpty,measure_empty]
  have hAvoid : ∀ᵐ c ∂(ν : Measure ProperGHP), c ∉ nativeFilledTransientClassSet R := by
    apply ae_iff.mpr
    simpa only [hν,not_not,ofPred_mem_eq] using hNull
  filter_upwards [hOn,hAvoid] with c hc hbad
  obtain ⟨d,_,rfl⟩ := hc
  apply (native_filled_parabolic_iff_poincare_diverges R d hRecognition).mpr
  by_contra h
  exact hbad ⟨d,h,rfl⟩

/-- The original finite Poincaré-mass image on the filled seed classes. -/
def nativeFilledTransientClassSetWithLiftWitness (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) : Set ProperGHP :=
  (fun d : SupportedSeed => toProperGHP (nativeFilledPointedWithLiftWitness R h d)) ''
    {d | nativePoincareMass (seedNativeGroup R d) UpperHalfPlane.I ≠ ⊤}

theorem nativeFilledTransientClassSet_nullMeasurable_with_lift_witness
    (C : QuotientClassicalGeometry) (R : SupportedRealizations) (μ : ProbabilityMeasure ProperGHP) :
    ∃ h : NativeSeedLiftExists R,
      NullMeasurableSet (nativeFilledTransientClassSetWithLiftWitness R h) (μ : Measure ProperGHP) :=
  ⟨native_seed_lifts_exist R, nativeFilledTransientClassSet_nullMeasurable C R μ⟩

/-- The same almost-sure parabolicity implication with the native lift
produced on the exact seed carrier. -/
theorem native_filled_class_parabolic_ae_of_transient_class_set_null_with_lift_witness
    (Q : QuotientClassicalGeometry) (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType) (hRecognition : ConformalPlaneIsometryRecognition)
    (ν : ProbabilityMeasure ProperGHP) :
    ∃ h : NativeSeedLiftExists R,
      (ν : Measure ProperGHP) = nativeFilledClassLawWithLiftWitness R h S →
      nativeFilledClassLawWithLiftWitness R h S (nativeFilledTransientClassSetWithLiftWitness R h) = 0 →
      ∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c :=
  ⟨native_seed_lifts_exist R,
    native_filled_class_parabolic_ae_of_transient_class_set_null Q R S hRecognition ν⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
