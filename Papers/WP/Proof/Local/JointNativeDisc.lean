import Papers.WP.Proof.Local.ActualCutoffAnchors
import Papers.WP.Proof.Local.ActualPlanarCapping

/-! The actual positive-density WP limit and the cusp filling. -/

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

set_option maxHeartbeats 4200000 in
-- The anchored events, cofinite samples and coherent lifts are combined on one law.
/-- At positive density the only finite-domain analytic input for the disc
conclusion is the normalized Dirichlet Green problem. Cyclic groups do not
need even this input. All statements use the same original WP limit. -/
theorem joint_native_disc_of_dirichlet (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam
        (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ᵐ Γ ∂η, OriginalFinitePhaseGeometry Γ ∧
        let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
        (¬ IsCyclic (Deck Γ) → NativeFiniteDirichletGreenSource Γ l UpperHalfPlane.I) →
          Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) := by
  let lifts := fun Γ : SurfaceGroup => CoherentLift.classicalLift Γ.val.group Γ.property.2
  let S := (markedBoundarySource J₀).slices
  obtain ⟨η,hProb,hIRS,hAnnealed,hQuenched,hGeo⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides A₀ T₀ AC₀ B₀ W₀ μ₀ S lam hlam
  let _ := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hDensity⟩ :=
    exists_positive_wp_density_sequence jointTheory (G₀) lam hlam.le
  have hGeo' := hGeo.mono (fun Γ hΓ => And.intro hΓ.2.1 hΓ.1)
  obtain ⟨_,_,hCap⟩ := window_bad_cap_moment_and_anchor T₀ μ₀ W₀ S
    quotientClassicalGeometry η hIRS lifts gs ns hs hpos hg lam hlam hDensity hAnnealed hGeo'
  let h := capSubcriticalExponent lam / (4 * Real.pi)
  have hh : 0 < h := positive_cap_level lam hlam
  obtain ⟨_, _, _, _, ha⟩ := hCap h hh le_rfl
  refine ⟨η, hProb, hIRS, hAnnealed, hQuenched, ?_⟩
  filter_upwards [hGeo, ha] with Γ hΓ hΓA
  refine ⟨hΓ, ?_⟩
  intro l hk
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.lift_free (Deck Γ) l
  have hSides : HasFiniteWaistSide l.group := by
    intro c hSimple
    obtain ⟨U, ⟨hFin, z, hz, hU⟩, _⟩ := hΓ.2.2 l c hSimple
    exact ⟨z, hz, hU ▸ hFin⟩
  by_cases hCyc : IsCyclic (Deck Γ)
  · exact actual_native_cyclic_filled_biholomorphic_disc Γ l hCyc hSides
  have hBad := native_bad_geodesic_cap_anchor_of_PSL Γ l (quotientClassicalGeometry.geometry Γ) h
    (fun Y hY => (hΓA Y hY).2)
  have hDomains := actual_native_smooth_exhaustion_for_lift Γ l UpperHalfPlane.I
    WP.External.Classical.scalarPlanarSard_actual hΓ.2.1
  exact actual_native_filled_disc_of_planar_cap_sources Γ l UpperHalfPlane.I
    WP.Topology.PlanarCaps.actual_planar_boundary_capping h hh hCyc hΓ.2.1 hΓ.1
    hSides hBad hDomains (hk hCyc)

end WP.V5.Local.ConformalWitness.AnchoredHull
