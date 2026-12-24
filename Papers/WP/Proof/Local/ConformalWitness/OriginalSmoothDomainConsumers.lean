import Papers.WP.Proof.Local.ConformalWitness.OriginalConformalTransition
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledNativePlanarTopology
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion

/-! The original planar and conformal phase conclusions use the proved
connected smooth exhaustion of their actual infinite-area quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology Manifold ContDiff

universe v w z

open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Geometry.ConformalNormal WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Stage1.FermiCollar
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


namespace WP.V5.Local.ConformalWitness.AnchoredHull

/-- The coherent lift and the native projective quotient have the same
infinite area, so the same constructed exhaustion is available to (X.1). -/
theorem actual_native_smooth_exhaustion_for_lift
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ)
    (hSard : WP.External.Classical.ScalarPlanarSard)
    (hArea : area Γ univ = ⊤) : NativeSmoothDomainExhaustion Γ l x := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  exact actual_native_smooth_exhaustion l.group hSard x ((actual_lift_total_area Γ l).trans hArea)

/-- The original (X.1) cusp filling, with the actual connected exhaustion
proved from the separately registered planar Morse–Sard input. -/
theorem exists_original_wp_irs_with_filled_topology_of_planar_sard
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (ambient : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility ambient T)
    (SB : SourceBundle ambient AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (lam : ℝ) (hlam : 0 < lam) (hCap : PlanarBoundaryCapping)
    (hSard : WP.External.Classical.ScalarPlanarSard) :
    ∃ μ : Measure SurfaceGroup,
      IsProbabilityMeasure μ ∧ IsSurfaceIRS μ ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      ∀ᵐ Γ ∂μ, ∀ l : SL2Lift (Deck Γ),
        ¬ CompactSpace (NativeFilledPoint Γ l) ∧
        SimplyConnectedSpace (NativeFilledPoint Γ l) ∧
        letI := CoherentLift.lift_discrete (Deck Γ) l
        letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        letI := CoherentLift.lift_free (Deck Γ) l
        let π₀ := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
        let A₀ := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
        ∀ c : Classes.Primitive l.group,
          InjOn (π₀ ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
          ∃ z : ℍ, π₀ z ∉ Classes.trace l.group c ∧
            let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π₀ z)
            let J := pieceGroup l.group {c} z
            let C := pieceDomain l.group {c} z
            A₀ V ≠ ⊤ ∧ 2 ≤ Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) ∧
            (A₀ V).toReal = 2 * Real.pi *
              ((Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) : ℝ) - 1) ∧
            Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
              ClosedParameterDisk 1) ∧
            ∀ y ∉ Classes.trace l.group c,
              A₀ (connectedComponentIn (Classes.trace l.group c)ᶜ y) ≠ ⊤ →
              connectedComponentIn (Classes.trace l.group c)ᶜ y = V :=
  exists_original_wp_irs_with_filled_topology ambient T AC SB W0 MI S lam hlam hCap
    (fun Δ _ _ x hArea => actual_native_smooth_exhaustion Δ hSard x hArea)

/-- The actual finite-density WP conformal and Brownian law, with the
connected cutoff domains on that same physical quotient constructed. -/
theorem exists_original_wp_irs_with_geometry_filled_disc_and_transience_of_planar_sard
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (hTopology : OneWaistFrickeTopology W0)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hCapping : PlanarBoundaryCapping)
    (hSard : WP.External.Classical.ScalarPlanarSard)
    (hKernels : ∀ Γ : SurfaceGroup, NativeFiniteDirichletGreenSource Γ (lifts Γ) UpperHalfPlane.I)
    (B : ∀ Γ : SurfaceGroup,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianLaw (lifts Γ).group)
    (hBrownian : ∀ Γ,
      let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
      let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
      let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
      NativeBrownianGreenDichotomy (lifts Γ).group (B Γ))
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, OriginalFinitePhaseGeometry Γ ∧
        let _ := CoherentLift.lift_discrete (Deck Γ) (lifts Γ)
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_free (Deck Γ) (lifts Γ)
        Nonempty (NativeFilledPoint Γ (lifts Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ∧
          NativeBrownianTransient (lifts Γ).group (B Γ) :=
  exists_original_wp_irs_with_geometry_filled_disc_and_transience A T AC SB W0 MI S hTopology
    lifts hCapping
    (fun Γ hArea => actual_native_smooth_exhaustion_for_lift Γ (lifts Γ) UpperHalfPlane.I hSard hArea)
    hKernels B hBrownian lam hlam

end WP.V5.Local.ConformalWitness.AnchoredHull

namespace WP.V5.Local.ConformalWitness

attribute [local instance] phaseSeedDiscrete phaseSeedFree

/-- The original Theorem 20.2 and Corollary 20.3 use this same constructive
smooth exhaustion on their finite-density branch. -/
theorem actual_original_wp_conformal_and_geodesic_transition_of_planar_sard
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
    (hTopology : OneWaistFrickeTopology W)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (hCapping : PlanarBoundaryCapping)
    (hSard : WP.External.Classical.ScalarPlanarSard)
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
              NativeBrownianRecurrent (seedNativeLiftOfExistence R hLift d).group (L d)) :=
  actual_original_wp_conformal_and_geodesic_transition A T AC SB W MI Slices hTopology
    lifts hCapping
    (fun Γ hArea => actual_native_smooth_exhaustion_for_lift Γ (lifts Γ) UpperHalfPlane.I hSard hArea)
    hKernels finiteBrownian hFiniteBrownian hClassification hCompactness hNPS hRecognition hHTS

end WP.V5.Local.ConformalWitness
