import Papers.WP.Proof.Local.PlaneRecurrence
import Papers.WP.Proof.Local.WienerRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledRecurrentEndpointByPoincare

/-! Transfer from the actual conformal plane back to the original unfilled
surface. The geometric inputs for obtaining the plane from the mixture
are kept separate from the unconditional stochastic implication. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal Topology MatrixGroups Manifold ContDiff

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ActualFilledNormal
open WP.External WP.External.HyperbolicPacking WP.V5.Stage1 WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance returnLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance returnLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)


/-- Same supported law. The motion exists, and all solutions return. -/
theorem native_plane_returns (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hPlane : ∀ᵐ d ∂supportedSeedLaw S,
      Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) :
    (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
      ∀ᵐ d ∂supportedSeedLaw S, NativeBrownianRecurrent (seedNativeLift R d).group (L d)) ∧
    ∀ᵐ d ∂supportedSeedLaw S, ∀ B : NativeBrownianLaw (seedNativeLift R d).group,
      NativeBrownianRecurrent (seedNativeLift R d).group B := by
  refine ⟨⟨fun d => WienerClock.standardNativeBrownian (seedNativeLift R d).group, ?_⟩, ?_⟩
  · filter_upwards [hPlane] with d hd
    exact actual_brownian_recurrent_of_filled_plane_direct hd _
  · filter_upwards [hPlane] with d hd
    exact actual_brownian_recurrent_of_filled_plane_direct hd

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

/-- The old-area native filling is a conformal plane almost surely.
The comparison uses the analytic image of the original physical
finite Poincaré-mass event. The same old Brownian law is recurrent. -/
theorem joint_native_plane_recurrence_of_geometric_inputs
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u, v, w, z} G H) (_MI : MirzakhaniIntegration G H T)
        (_Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ξ ∂νB, ∀ t : Time, (Z ξ).val t = σ * BB ⟨t.val,t.property.1⟩ ξ) →
        (∀ᵐ d ∂supportedSeedLaw S,
          Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
        (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
          ∀ᵐ d ∂supportedSeedLaw S, NativeBrownianRecurrent (seedNativeLift R d).group (L d)) := by
  obtain ⟨σ,hσ,hTransfer⟩ := actual_wp_qstar_native_filled_null_of_deterministic_filled_limits
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale
  obtain ⟨J,hJ,hIn⟩ := actual_wp_filled_spheres_in_compact_measured_class hCompactness W hs
  have hSphere (n : ℕ) (hn : WP.Stable 0 n) (X : G.Moduli 0 n (fun _ => 0)) :
      let C := (W.typeData 0 n hn).sourceCusps X
      let := C.discrete
      let := C.free
      Nonempty (WP.Topology.StandardOrientable.PairModel (FilledWPSphere W hn X) ∅ 0 0) := by
    have hn' : 2 < n := by simpa [WP.Stable] using hn
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3,by omega⟩
    exact actual_wp_filled_sphere_pairModel hClassification (N := k+1) (by omega) W F (D k) X
  have hNull := hTransfer Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale J hJ hIn
    (nativeFilledTransientClassSet R) (nativeFilledTransientClassSet_nullMeasurable Q R)
    (fun k X q hk hq => le_antisymm
      ((measure_mono (nativeFilledTransientClassSet_subset_nonparabolic R hRecognition)).trans_eq
        (ae_iff.mp (actual_wp_deterministic_filled_limit_parabolic W hNPS hSphere hs k X q hk hq)))
      zero_le)
  have hPlane := native_filled_plane_ae_of_transient_class_set_null Q R S hRecognition hNull
  exact ⟨hPlane,(native_plane_returns R S hPlane).1⟩

local instance returnWitnessLiftDiscrete (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLiftOfExistence R h d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R h d)

local instance returnWitnessLiftFree (R : SupportedRealizations)
    (h : NativeSeedLiftExists R) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLiftOfExistence R h d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLiftOfExistence R h d)

/-- The conformal plane and recurrence on the same original supported
seed, with its own coherent lift produced by the proof. -/
theorem joint_native_plane_recurrence_with_lift
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u, v, w, z} G H) (_MI : MirzakhaniIntegration G H T)
        (_Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ξ ∂νB, ∀ t : Time, (Z ξ).val t = σ * BB ⟨t.val,t.property.1⟩ ξ) →
        ∃ h : NativeSeedLiftExists R,
        (∀ᵐ d ∂supportedSeedLaw S,
          Nonempty (FilledPoint (seedNativeLiftOfExistence R h d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)) ∧
        (∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLiftOfExistence R h d).group,
          ∀ᵐ d ∂supportedSeedLaw S,
            NativeBrownianRecurrent (seedNativeLiftOfExistence R h d).group (L d)) := by
  obtain ⟨σ, hσ, hRecurrent⟩ := joint_native_plane_recurrence_of_geometric_inputs
    (G := G) (H := H) (A := A) (hc := hc) hClassification hCompactness hNPS hRecognition
  refine ⟨σ, hσ, ?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale
  exact ⟨native_seed_lifts_exist R,
    hRecurrent Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
