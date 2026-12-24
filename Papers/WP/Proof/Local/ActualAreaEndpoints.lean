import Papers.WP.Proof.Local.SphereFamilyEndpoint.NativeIdentification
import Papers.WP.Proof.Spectral.ActualJointEnergyTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath

/-! Both endpoints of the realized positive-density local family. -/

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

namespace WP.V5.Local.CriticalAllWindows

open WP.V5.Local.Factorial
open MeasureTheory Set Filter WP.V5.Local.BallBorel WP.V5.Local.DoubleSurface
open scoped _root_.Topology NNReal ENNReal UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.InvariantLaw
open WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw WP.V5.MeasuredGeometry
open WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup WP.V5.Stage1.NativeQuotient

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.FiniteForestGeometry WP.V5.Brownian.BC.InfiniteAreaClassLaw
open WP.V5.Brownian.BC.QInfiniteRealization WP.Probability.Wiener
open WP.Probability.SpineClassicalProposal ProbabilityTheory

set_option maxHeartbeats 2400000 in
-- Instantiate all finite charts and the marked infinite spine on one family.
/-- The actual two-ended WP family. The infinite endpoint uses the
area-rooted complete decoration on the canonical half-type spine. -/
theorem joint_area_rooted_endpoints :
    let C := quotientClassicalGeometry
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    ∃ (eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup) (theta : Measure SurfaceGroup),
        IsSurfaceIRS theta ∧
        (∀ p, IsSurfaceIRS (eta p) ∧ AnnealedAt B₀ C p.val (unframedQuotientLaw C (eta p)) ∧
          IsUnimodularHyperbolicLaw C (unframedQuotientLaw C (eta p)) ∧ QuenchedAt B₀ C p.val
            (unframedQuotientLaw C (eta p)) ∧
          (∀ L : Measure (HyperbolicClass C), AnnealedAt B₀ C p.val L → L = unframedQuotientLaw
            C (eta p)) ∧
          ∀ b : ℝ, 0<b → b≤2 →
            (unframedQuotientLaw C (eta p)
              (shortParabolicClassEvent C (2*Real.arsinh (b/2)))).toReal =
              b*p.val/(2*Real.pi*(2+p.val))) ∧
        (∀ p0 r, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r) (ballLaw C (unframedQuotientLaw C (eta
            p0)) r))
          (𝓝 p0) (𝓝 0)) ∧
        (∀ r : ℝ≥0, Tendsto (fun p => totalVariationDistance
          (ballLaw C (unframedQuotientLaw C (eta p)) r)
          (Measure.dirac (compactBallGHP ParameterLaw.actualH2Pointed r)))
            ParameterLaw.planeParameterFilter (𝓝 0)) ∧
        IsProbabilityMeasure (infiniteClassLaw R S) ∧
        ∀ r : ℝ≥0, let native := (infiniteClassLaw R S).map (fun x => measuredBall x r)
          ballLaw C (unframedQuotientLaw C theta) r = native ∧
          Tendsto (fun p => totalVariationDistance (ballLaw C (unframedQuotientLaw C (eta p)) r)
            native)
            ParameterLaw.infinityParameterFilter (𝓝 0) := by
  intro C R S
  obtain ⟨σ, _, h⟩ :=
    exists_unique_actual_wp_local_family A₀ T₀ AC₀ B₀ W₀ μ₀ (markedBoundarySource J₀).slices
  obtain ⟨eta, theta, hi, hData, hCont, hPlane, hinf⟩ := h C
  refine ⟨eta, theta, hi, hData, hCont, hPlane, ?_⟩
  let hs (k : ℕ) : WP.Stable 0 ((k+1)+2) := by unfold WP.Stable; omega
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  exact hinf actualFiniteWPNormalizedGeometrySource R S hs
    (fun k => actualFiniteWPDictionary ((W₀).typeData 0 ((k+1)+2) (hs k)))
    (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

end WP.V5.Local.CriticalAllWindows
