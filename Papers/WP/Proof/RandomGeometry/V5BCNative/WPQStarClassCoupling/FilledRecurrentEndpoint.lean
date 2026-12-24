import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledWPSphereTopology
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBrownian
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.ParabolicClassCompletion

/-! The dense endpoint of section 20 on the original finite and infinite
WP sources. The analytic measurable-event obligation is tracked separately. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal Topology MatrixGroups Manifold ContDiff

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ActualFilledNormal
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1 WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance endpointLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance endpointLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

/-- The literal old-area BC limit has a plane filling and recurrent
original hyperbolic Brownian motion, using the same filled geometry
throughout the NPS comparison and the Green criterion. -/
theorem actual_wp_qstar_native_filled_plane_and_recurrent
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hAnalytic : AnalyticSet completedParabolicClassSet)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u,v,w,z} G H) (_MI : MirzakhaniIntegration G H T)
        (_Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ξ ∂νB, ∀ t : Time, (Z ξ).val t = σ * BB ⟨t.val,t.property.1⟩ ξ) →
        (∀ d : SupportedSeed, ∃ L : NativeBrownianLaw (seedNativeLift R d).group,
          NativeBrownianGreenDichotomy (seedNativeLift R d).group L) →
        (∀ᵐ d ∂supportedSeedLaw S,
          Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)) ∧
        (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
          ∀ᵐ d ∂supportedSeedLaw S, NativeBrownianRecurrent (seedNativeLift R d).group (L d)) := by
  obtain ⟨σ,hσ,hSupport⟩ := actual_wp_qstar_native_parabolic_support_of_nps_and_classification
    (G := G) (H := H) (A := A) (hc := hc) hClassification hCompactness hNPS
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale hBrownian
  have hParabolic := hSupport Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale
    (nullMeasurableSet_nonparabolic_of_analytic hAnalytic)
  exact ⟨native_filled_conformal_plane_ae_of_parabolic_class Q R S hRecognition hParabolic,
    native_filled_brownian_recurrent_ae_of_parabolic_class Q R S hRecognition hParabolic hBrownian⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
