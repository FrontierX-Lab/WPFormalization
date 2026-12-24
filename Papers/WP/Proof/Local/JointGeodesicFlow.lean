import Papers.WP.Proof.Local.FlowDichotomy
import Papers.WP.Proof.Local.ConformalWitness.NativeConformalReadout
import Papers.WP.Proof.Local.JointConformalPhase

/-! Corollary 20.3 for the very same random surfaces and Liouville measures
as in the conformal and Brownian dichotomy. -/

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
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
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
open WP.V5.Local.ConformalWitness InfiniteGraftBorel RootTV
attribute [local instance] transitionLiftDiscrete transitionLiftFree

local notation "R∞" => (Classical.choice supportedRealizations_nonempty : SupportedRealizations)
local notation "S∞" => canonicalSpineSource halfType

set_option maxHeartbeats 2700000 in
-- Resolve the original finite and infinite surface laws and their coherent lifts together.
/-- The area-rooted WP sphere is conformally parabolic, recurrent and flow ergodic.
At finite density the limiting WP surface has nonergodic Liouville flow. -/
theorem joint_wp_geodesic_flow :
    (∀ lam : ℝ, 0 < lam →
      ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
        AnnealedAt B₀ quotientClassicalGeometry lam
          (unframedQuotientLaw quotientClassicalGeometry η) ∧
        QuenchedAt B₀ quotientClassicalGeometry lam
          (unframedQuotientLaw quotientClassicalGeometry η) ∧
        ∀ᵐ Γ ∂η, ¬ nativeGeodesicFlowErgodic Γ) ∧
    (∀ᵐ d ∂supportedSeedLaw S∞,
      Nonempty (FilledPoint (seedNativeLift R∞ d).group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) ∧
      (∀ L : NativeBrownianLaw (seedNativeLift R∞ d).group,
        NativeBrownianRecurrent (seedNativeLift R∞ d).group L) ∧
      nativeGeodesicFlowErgodic (seedNativeGroup R∞ d)) ∧
    ∃ L : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R∞ d).group,
      ∀ᵐ d ∂supportedSeedLaw S∞, NativeBrownianRecurrent (seedNativeLift R∞ d).group (L d) := by
  obtain ⟨hfin, hend, hex, hall⟩ := joint_wp_conformal_phase
  refine ⟨?_,?_,hex⟩
  · intro lam hl
    obtain ⟨η,hη,hirs,ha,hq,hΓ⟩ := hfin lam hl
    refine ⟨η,hη,hirs,ha,hq,?_⟩
    filter_upwards [hΓ] with Γ h
    let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
    let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let := CoherentLift.lift_discrete (Deck Γ) l
    let := CoherentLift.lift_free (Deck Γ) l
    obtain ⟨e⟩ := h.2.1
    have hs := actual_poincare_summable_of_filled_disk l.group UpperHalfPlane.I
      ⟨(actual_filledLift_biholomorphism Γ l).trans e⟩
    exact Hopf.native_not_ergodic_of_summable Γ
      ((actual_native_poincare_summable_iff_lift Γ l UpperHalfPlane.I).mpr hs)
  · filter_upwards [hend,hall] with d he hr
    refine ⟨he,hr,?_⟩
    exact actual_native_geodesic_ergodic_of_filled_plane (seedNativeGroup R∞ d)
      (seedNativeLift R∞ d) UpperHalfPlane.I he
      (Hopf.native_hopf_tsuji_sullivan _ _)

end WP.V5.Brownian.BC.WPQStarClassCoupling
