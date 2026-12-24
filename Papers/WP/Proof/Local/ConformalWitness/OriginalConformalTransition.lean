import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeFiniteDensityConformal
import Papers.WP.Proof.Local.ConformalWitness.NativeConformalReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledRecurrentEndpointByPoincare
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedSupportLaws

/-! The conformal and geodesic transitions occur on the same original
finite-density WP family and the actual Budd–Curien area-rooted endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology Manifold ContDiff

universe v w z

namespace WP.V5.Local.ConformalWitness

open AnchoredHull CuspDiskFamily WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.V5.Local.BasedCarrier WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.HyperbolicLaw
open WP.V5.MeasuredGeometry WP.V5.Brownian.BC.Geometry
open WP.Topology.StandardOrientable
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.InfiniteAreaClassLaw WP.V5.Brownian.BC.WPQStarClassCoupling
open WP.Probability.SpineClassicalProposal

local instance phaseSeedDiscrete (R : SupportedRealizations) (hLift : NativeSeedLiftExists R)
    (d : SupportedSeed) : DiscreteTopology (seedNativeLiftOfExistence R hLift d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R hLift d)

local instance phaseSeedFree (R : SupportedRealizations) (hLift : NativeSeedLiftExists R)
    (d : SupportedSeed) : IsCancelSMul (seedNativeLiftOfExistence R hLift d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R hLift d)

/-- Theorem 20.2 and Corollary 20.3 on the original laws. For every
positive finite density the same physical IRS has the original local
WP limits, planar cap geometry, conformal disk, transient Brownian
motion and nonergodic geodesic flow. The original area-rooted BC law
has a conformal plane, recurrent Brownian motion and ergodic flow on
the coherent lift supplied for its original supported seeds. -/
theorem actual_original_wp_conformal_and_geodesic_transition
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
    (hTopology : OneWaistFrickeTopology W)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hCapping : PlanarBoundaryCapping)
    (hDomains : ∀ Γ : SurfaceGroup, area Γ univ = ⊤ →
      NativeSmoothDomainExhaustion Γ (lifts Γ) UpperHalfPlane.I)
    (hKernels : ∀ Γ : SurfaceGroup, NativeFiniteDirichletGreenSource Γ (lifts Γ) UpperHalfPlane.I)
    (finiteBrownian : ∀ Γ : SurfaceGroup,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianLaw (lifts Γ).group)
    (hFiniteBrownian : ∀ Γ,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianGreenDichotomy (lifts Γ).group (finiteBrownian Γ))
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hRecognition : ConformalPlaneIsometryRecognition)
    (hHTS : ∀ Γ, NativeHopfTsujiSullivanAt Γ UpperHalfPlane.I) :
    (∀ lam : ℝ, 0 < lam → ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, OriginalFinitePhaseGeometry Γ ∧
        let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
        Nonempty (NativeFilledPoint Γ (lifts Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ∧
          NativeBrownianTransient (lifts Γ).group (finiteBrownian Γ) ∧
          ¬ nativeGeodesicFlowErgodic Γ) ∧
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary SB (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ξ ∂νB, ∀ t : Time, (Z ξ).val t = σ * BB ⟨t.val,t.property.1⟩ ξ) →
        ∃ hLift : NativeSeedLiftExists R,
          (∀ d : SupportedSeed, ∃ L : NativeBrownianLaw (seedNativeLiftOfExistence R hLift d).group,
            NativeBrownianGreenDichotomy (seedNativeLiftOfExistence R hLift d).group L) →
          (∀ᵐ d ∂supportedSeedLaw S,
            Nonempty (FilledPoint (seedNativeLiftOfExistence R hLift d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ) ∧
              nativeGeodesicFlowErgodic (seedNativeGroup R d)) ∧
          (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLiftOfExistence R hLift d).group,
            ∀ᵐ d ∂supportedSeedLaw S,
              NativeBrownianRecurrent (seedNativeLiftOfExistence R hLift d).group (L d)) := by
  constructor
  · intro lam hlam
    obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hPhase⟩ :=
      exists_original_wp_irs_with_geometry_filled_disc_and_transience A T AC SB W MI Slices hTopology
        lifts hCapping hDomains hKernels finiteBrownian hFiniteBrownian lam hlam
    refine ⟨η,hProb,hIRS,hAnnealed,hQuenched,?_⟩
    filter_upwards [hPhase] with Γ hΓ
    let l := lifts Γ
    let := CoherentLift.lift_discrete (Deck Γ) l
    let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let := CoherentLift.lift_free (Deck Γ) l
    obtain ⟨hGeo,⟨e⟩,hTransient⟩ := hΓ
    have hs := actual_poincare_summable_of_filled_disk l.group UpperHalfPlane.I
      ⟨(actual_filledLift_biholomorphism Γ l).trans e⟩
    have hNative := (actual_native_poincare_summable_iff_lift Γ l UpperHalfPlane.I).mpr hs
    exact ⟨hGeo,⟨e⟩,hTransient,fun hErgodic => (hHTS Γ).mp hErgodic hNative⟩
  · obtain ⟨σ,hσ,hDense⟩ := actual_wp_qstar_native_filled_plane_and_recurrent_of_poincare
      (G := G) (H := H) (A := A) (hc := AC.complete_domain)
      hClassification hCompactness hNPS hRecognition
    refine ⟨σ,hσ,?_⟩
    intro F R hs D S ΩB _ νB _ BB hBB Z hZ hPath
    let hLift := native_seed_lifts_exist R
    refine ⟨hLift, ?_⟩
    intro hBrownian
    obtain ⟨hPlane,hRecurrent⟩ := hDense quotientClassicalGeometry F R SB hs W D T MI Slices S
      ΩB νB BB hBB Z hZ hPath hBrownian
    refine ⟨?_,hRecurrent⟩
    filter_upwards [hPlane] with d hd
    exact ⟨hd,actual_native_geodesic_ergodic_of_filled_plane (seedNativeGroup R d)
      (seedNativeLiftOfExistence R hLift d) UpperHalfPlane.I hd (hHTS _)⟩

end WP.V5.Local.ConformalWitness
