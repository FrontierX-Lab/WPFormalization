import Papers.WP.Proof.Local.NativeFilledPlane
import Papers.WP.Proof.Geometry.ActualModifiedArea.ReverseRootLimit
import Papers.WP.Proof.Local.JointPlaneRecurrence
import Papers.WP.Proof.Local.JointActualTransience
import Papers.WP.Proof.RandomGeometry.ActualFilledLocality

/-! Both conformal regimes on the original canonical WP model and the
area-rooted native limit. The compact cutoff criterion applies directly to
the marked filled metric of each seed. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal _root_.Topology MatrixGroups Manifold ContDiff
open WP.V5.Stage1.NativeQuotient WP.V5.Local.InvariantLaw WP.V5.Local.HyperbolicLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.BasedCarrier
open WP.Probability.Wiener
open WP.V5.Brownian.BC.FiniteForestGeometry WP.V5.Brownian.BC.QInfiniteRealization
open WP.V5.Spectral.PlanarCutoffs
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ActualFilledNormal
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1 WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance transitionLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance transitionLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)


open WP.V5.Local.ConformalWitness InfiniteGraftBorel RootTV

local notation "R∞" => (Classical.choice supportedRealizations_nonempty : SupportedRealizations)
local notation "S∞" => canonicalSpineSource halfType
set_option maxHeartbeats 3700000 in
-- Align all original WP, label, cusp and Brownian path dictionaries.
/-- The canonical supported probability law has arbitrarily small covers at
one positive radius, on each realization of its original marked surface. -/
theorem joint_supported_seed_covers (R : SupportedRealizations) :
    IsProbabilityMeasure (supportedSeedLaw S∞) ∧
    IsProbabilityMeasure (nativeFilledClassLaw R S∞) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ d ∂supportedSeedLaw S∞,
      HasArbitrarilySmallCovers δ (toProperGHP (nativeFilledPointed R d)) := by
  let hs (k : ℕ) : WP.Stable 0 (k+3) := by unfold WP.Stable; omega
  obtain ⟨σ,hσ,hCover⟩ := native_ae_arbitrarily_small_covers.{0,0,0,0}
    (A := A₀) (hc := (AC₀).complete_domain)
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z,hZ,hPath⟩ := exists_ae_brownianPath ν B hB σ
  have he := actual_source_escape_of_any_positive_scale σ hσ halfType S∞
    (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath
  have hm := (measurable_actual_filled_source_classes quotientClassicalGeometry
    actualFiniteWPNormalizedGeometrySource R).2
  refine ⟨supportedSeedLaw_probability S∞ he, nativeFilledClassLaw_probability R S∞ he hm, ?_⟩
  exact hCover quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource R B₀ hs W₀
    (fun k => actualFiniteWPDictionary (N := k+1) ((W₀).typeData 0 (k+3) (hs k)))
    T₀ μ₀ J₀ S∞ (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

/-- The conformal plane conclusion and recurrence for every Brownian law
refer to the same original native lift and the same old-area mark. -/
theorem joint_puncture_recurrence
    (R : SupportedRealizations) :
    (∀ᵐ d ∂supportedSeedLaw S∞,
      Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
    (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
      ∀ᵐ d ∂supportedSeedLaw S∞, NativeBrownianRecurrent (seedNativeLift R d).group (L d)) ∧
    ∀ᵐ d ∂supportedSeedLaw S∞, ∀ L : NativeBrownianLaw (seedNativeLift R d).group,
      NativeBrownianRecurrent (seedNativeLift R d).group L := by
  obtain ⟨_,_,δ,hδ,h⟩ := joint_supported_seed_covers R
  have hp := h.mono fun d hd => native_filled_plane_of_covers R d δ hδ hd
  exact ⟨hp,native_plane_returns R S∞ hp⟩

set_option maxHeartbeats 2200000 in
-- Use compatibility of the metric observation itself, without comparing complex atlases.
/-- The full analytic image of seeds with finite Poincaré mass is null
for the law of the original filled classes. -/
theorem joint_native_transient_image_null
    (R : SupportedRealizations) :
    nativeFilledClassLaw R S∞ (nativeFilledTransientClassSet R) = 0 := by
  obtain ⟨_,hp,δ,hδ,h⟩ := joint_supported_seed_covers R
  let ν : ProbabilityMeasure ProperGHP := ⟨nativeFilledClassLaw R S∞,hp⟩
  have hNull := nativeFilledTransientClassSet_nullMeasurable quotientClassicalGeometry R ν
  have hm := measurable_native_filled_class quotientClassicalGeometry R
  rw [nativeFilledClassLaw, Measure.map_apply₀ hm.aemeasurable hNull]
  have hAvoid : ∀ᵐ d ∂supportedSeedLaw S∞,
      toProperGHP (nativeFilledPointed R d) ∉ nativeFilledTransientClassSet R := by
    filter_upwards [h] with d hd
    rintro ⟨d',hfinite,heq⟩
    change toProperGHP (nativeFilledPointed R d') = toProperGHP (nativeFilledPointed R d) at heq
    have hd' := native_filled_plane_of_covers R d' δ hδ (heq.symm ▸ hd)
    exact actual_native_poincare_diverges_of_filled_plane (seedNativeGroup R d')
      (seedNativeLift R d') UpperHalfPlane.I hd'
      ((native_poincareMass_finite_iff_summable _ _).mp hfinite)
  simpa only [not_not, ofPred_mem_eq, Set.preimage] using ae_iff.mp hAvoid

set_option maxHeartbeats 3000000 in
-- The finite-density and endpoint limits use the same canonical WP source.
/-- The two regimes of the original conformal transition. -/
theorem joint_wp_conformal_phase :
    (∀ lam : ℝ, 0 < lam →
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, OriginalFinitePhaseGeometry Γ ∧
        let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_discrete (Deck Γ) l
        let _ := CoherentLift.lift_free (Deck Γ) l
        Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) ∧
        (∀ q, SmoothMinimalGreenAt l.group q) ∧
        (∃ B : NativeBrownianLaw l.group, NativeBrownianTransient l.group B) ∧
        ∀ B : NativeBrownianLaw l.group, NativeBrownianTransient l.group B) ∧
    (∀ᵐ d ∂supportedSeedLaw S∞,
      Nonempty (FilledPoint (seedNativeLift R∞ d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
    (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R∞ d).group,
      ∀ᵐ d ∂supportedSeedLaw S∞, NativeBrownianRecurrent (seedNativeLift R∞ d).group (L d)) ∧
    ∀ᵐ d ∂supportedSeedLaw S∞, ∀ L : NativeBrownianLaw (seedNativeLift R∞ d).group,
      NativeBrownianRecurrent (seedNativeLift R∞ d).group L :=
  ⟨joint_actual_transience, joint_puncture_recurrence R∞⟩

set_option maxHeartbeats 2400000 in
-- Take an analytic image of a full-measure set, so no class recognition theorem is needed.
/-- The native old-area law on pointed measured classes is itself carried
by parabolic classes. Only the actual probability law enters the argument. -/
theorem joint_native_class_parabolic
    (R : SupportedRealizations) :
    ∀ᵐ c ∂nativeFilledClassLaw R S∞, ParabolicClass c := by
  let ν : ProbabilityMeasure ProperGHP :=
    ⟨nativeFilledClassLaw R S∞,(joint_supported_seed_covers R).2.1⟩
  let f (d : SupportedSeed) := toProperGHP (nativeFilledPointed R d)
  let B := {d : SupportedSeed |
    ¬ Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)}
  let T := (toMeasurable (supportedSeedLaw S∞) B)ᶜ
  have hT : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hBad : supportedSeedLaw S∞ B = 0 :=
    ae_iff.mp (joint_puncture_recurrence R).1
  have hf : Measurable f := measurable_native_filled_class quotientClassicalGeometry R
  let _ : StandardBorelSpace SupportedSeed := by
    let (p : PatchShape) : StandardBorelSpace
        (Σ I : BlackPort p, OtherChildren p I × Spine (Real.pi/2)) :=
      countableSigma_standardBorel
    let _ : StandardBorelSpace InfiniteStarSeed := countableSigma_standardBorel
    exact measurableSet_seedSupport.standardBorel
  have hC : NullMeasurableSet (f '' T) (ν : Measure ProperGHP) := by
    apply nullMeasurableSet_of_completed_analytic
    rw [image_image]
    exact analyticSet_completedProperGHP_measurable_image f hf T hT
  have hOn : ∀ᵐ c ∂nativeFilledClassLaw R S∞, c ∈ f '' T := by
    apply ae_iff.mpr
    change (supportedSeedLaw S∞).map f (f '' T)ᶜ = 0
    rw [Measure.map_apply₀ hf.aemeasurable hC.compl]
    refine measure_mono_null (t := Tᶜ) ?_ ?_
    · exact fun d hd hdt => hd ⟨d,hdt,rfl⟩
    · rw [show Tᶜ = toMeasurable (supportedSeedLaw S∞) B from compl_compl _,
        measure_toMeasurable, hBad]
  filter_upwards [hOn] with c hc
  obtain ⟨d,hd,rfl⟩ := hc
  refine ⟨nativeFilledPointed R d,rfl,nativeFilledConformalRealization R d,Or.inl ?_⟩
  by_contra h
  exact hd (subset_toMeasurable (supportedSeedLaw S∞) B h)

local instance phaseWitnessDiscrete (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLiftOfExistence R h d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R h d)

local instance phaseWitnessFree (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLiftOfExistence R h d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R h d)

set_option maxHeartbeats 2200000 in
-- Keep the explicit lift witness in the existing event and both stochastic readouts.
/-- The registered native lift, its null transient image, the parabolic
marked law, and recurrence all use the same supported realization. -/
theorem joint_original_lift_recurrence
    (R : SupportedRealizations) :
    ∃ h : NativeSeedLiftExists R,
      nativeFilledClassLawWithLiftWitness R h S∞
        (nativeFilledTransientClassSetWithLiftWitness R h) = 0 ∧
      (∀ᵐ c ∂nativeFilledClassLawWithLiftWitness R h S∞, ParabolicClass c) ∧
      (∀ᵐ d ∂supportedSeedLaw S∞,
        Nonempty (FilledPoint (seedNativeLiftOfExistence R h d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
      (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLiftOfExistence R h d).group,
        ∀ᵐ d ∂supportedSeedLaw S∞,
          NativeBrownianRecurrent (seedNativeLiftOfExistence R h d).group (L d)) ∧
      ∀ᵐ d ∂supportedSeedLaw S∞, ∀ L : NativeBrownianLaw (seedNativeLiftOfExistence R h d).group,
        NativeBrownianRecurrent (seedNativeLiftOfExistence R h d).group L :=
  ⟨native_seed_lifts_exist R, joint_native_transient_image_null R,
    joint_native_class_parabolic R, joint_puncture_recurrence R⟩

open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry.CompactGlobal

local instance phaseRootMetric : MetricSpace ProperGHP := properClassMetric
local instance phaseRootSecondCountable : SecondCountableTopology ProperGHP :=
  WP.V5.Local.DoubleSurface.properGHP_secondCountable

set_option maxHeartbeats 4600000 in
-- Use a single measured observation for the two root distributions in every genus.
/-- Every subsequential weak limit of the new-area biased mixture is
equivalent to the native old-area limit and is supported on parabolic classes. -/
theorem joint_area_biased_limits_parabolic :
    let hs : ∀ k : ℕ, WP.Stable 0 (k+3) := fun _ => by unfold WP.Stable; omega
    let read := fun k => wpFilledProperGHPObservation W₀ (hs k)
    let hRead := fun k => measurable_wpFilledProperGHPObservation W₀ (hs k)
    let hOld := fun k => (measurable_wp_filled_root_kernels W₀ (hs k)
      quotientClassicalGeometry).1.aemeasurable (μ := wpProbability G₀ 0 (k+3))
    let hNew := fun k => (measurable_wp_filled_root_kernels W₀ (hs k)
      quotientClassicalGeometry).2.aemeasurable (μ := wpProbability G₀ 0 (k+3))
    ∃ ν : ProbabilityMeasure ProperGHP, (ν : Measure ProperGHP) = nativeFilledClassLaw R∞ S∞ ∧
      Tendsto (wpOldRootProbability W₀ hs read hRead hOld) atTop (𝓝 ν) ∧
      (∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c) ∧
      ∀ (i : ℕ → ℕ) (μ : ProbabilityMeasure ProperGHP), Tendsto i atTop atTop →
        Tendsto (wpNewRootProbability W₀ T₀ μ₀ J₀ hs read hRead hNew ∘ i) atTop (𝓝 μ) →
        (ν : Measure ProperGHP) ≪ (μ : Measure ProperGHP) ∧
        (μ : Measure ProperGHP) ≪ (ν : Measure ProperGHP) ∧
        ∀ᵐ c ∂(μ : Measure ProperGHP), ParabolicClass c := by
  intro hs read hRead hOld hNew
  obtain ⟨σ,_,hWeak⟩ := actual_wp_qstar_filled_old_root_probability_weak
    (G := G₀) (H := H₀) (A := A₀) (hc := (AC₀).complete_domain)
  let νB := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure νB := inferInstance
  have hB : IsBrownianReal B νB := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z,hZ,hPath⟩ := exists_ae_brownianPath νB B hB σ
  obtain ⟨ν,hνLaw,hν⟩ := hWeak quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource
    R∞ B₀ hs W₀
    (fun k => actualFiniteWPDictionary (N := k+1) ((W₀).typeData 0 (k+3) (hs k)))
    S∞ (C(ℝ≥0, ℝ)) νB B hB Z hZ hPath
  have hPara : ∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c := by
    rw [hνLaw]
    exact joint_native_class_parabolic R∞
  refine ⟨ν,hνLaw,hν,hPara,fun i μ hi hμ => ?_⟩
  have hAC := wp_filled_root_weak_mutually_absolutelyContinuous W₀ T₀ μ₀ J₀ hs read hRead
    hOld hNew i ν μ (hν.comp hi) hμ
  exact ⟨hAC.1,hAC.2,ae_iff.mpr (hAC.2 (ae_iff.mp hPara))⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
end
