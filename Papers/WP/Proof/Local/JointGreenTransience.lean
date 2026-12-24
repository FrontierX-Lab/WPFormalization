import Papers.WP.Proof.Local.JointActualDisc
import Papers.WP.Proof.Local.GreenSmoothMinimal
import Papers.WP.Proof.Local.BrownianLastVisits

/-! The actual positive-density law, the Green limit at every pole,
and escape from compact sets for every solution to the hyperbolic
martingale problem. No probabilistic dichotomy is supplied. -/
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
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology Manifold ContDiff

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


open WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.ConformalWitness.BadCapAnchor

/-- This identifies the Green and Brownian conclusions for the same
coherent original quotient. It quantifies over every full-lifetime
solution of the specified martingale problem. -/
theorem joint_green_and_path_transience (lam : ℝ) (hlam : 0 < lam) :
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
        ∀ B : NativeBrownianLaw l.group, NativeBrownianTransient l.group B := by
  obtain ⟨η,hProb,hIRS,ha,hq,h⟩ := joint_actual_filled_disc lam hlam
  refine ⟨η,hProb,hIRS,ha,hq,?_⟩
  filter_upwards [h] with Γ hΓ
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ := CoherentLift.lift_discrete (Deck Γ) l
  let _ := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨hg,⟨e⟩⟩ := hΓ
  have hDisk : Nonempty (FilledPoint l.group ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) :=
    ⟨(actual_filledLift_biholomorphism Γ l).trans e⟩
  exact ⟨hg, ⟨e⟩, smooth_minimal_green_of_filled_disc l.group
    ((actual_lift_total_area Γ l).trans hg.2.1) hDisk,
    fun B => actual_brownian_transient_of_filled_disc_direct l.group B hDisk⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
