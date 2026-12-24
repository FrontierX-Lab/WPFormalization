import Papers.WP.Proof.Local.FiniteDensityLaw.QuenchedW11
import Papers.WP.Proof.Local.ActualJointPrintedFamily.Zero
import Papers.WP.Proof.Local.Family.AnnealedQuenched
import Papers.WP.Proof.Local.RealWindowFactorialConcentration.Printed
import Papers.WP.Proof.Local.FiniteFactorial.ZeroOrder
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! One actual WP law for the two ball limits and all orders of the factorial estimate. -/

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

namespace WP.V5.Local.FiniteDensityLaw

open Set MeasureTheory Filter
open scoped BigOperators _root_.Topology UpperHalfPlane MatrixGroups ENNReal
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.SpatialInversion
open WP.V5.Local.ParabolicMean WP.V5.FiniteMean WP.V5.RawFibre WP.V5.Local.SamplingFamily
open WP.V5.Local.BorderedWP WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open MeasureTheory Set Filter
open scoped _root_.Topology NNReal UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion WP.V5.Local.WindowProbability
open WP.V5.RawFibre WP.V5.RootLength WP.V5.Stage1.NativeQuotient
open WP.V5.Local.RealFactorialConcentration

open WP.V5.Local.SpatialBall WP.V5.Local.DoubleSurface WP.V5.Stage1.OriginalLeadingPair
open WP.V5.Local.JointPrintedFamily

open Classical in
theorem joint_annealed_quenched_uniform_w11 :
    ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw quotientClassicalGeometry (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt B₀ quotientClassicalGeometry p.val L ∧
        IsUnimodularHyperbolicLaw quotientClassicalGeometry L ∧
        QuenchedAt B₀ quotientClassicalGeometry p.val L ∧
        (∀ L' : Measure (HyperbolicClass quotientClassicalGeometry),
          AnnealedAt B₀ quotientClassicalGeometry p.val L' → L' = L) ∧
        (∀ (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (f : WindowTuple R 0 → ℝ),
          prelimitWindowIntegral B₀ g n hs R 0 f =
            ∫ a, extendWindowTest f a ∂expectedFactorialMeasure
              ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) 0) ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
          Tendsto gs atTop atTop →
          Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 p.val) →
          ∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j),
            let error (m : ℕ) := sSup {b : ℝ | ∃ f : BorelWindowTest R j,
              (∀ a, |f.val a| ≤ 1) ∧
              b = |prelimitWindowIntegral B₀ (gs m) (ns m) (hs m) R j f.val -
                ∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
                  ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j|}
            limsup error atTop = 0 ∧ ∃ C : ℝ, 0 < C ∧
              ∀ d : ℝ, 0 < d → d ≤ R → limsup error atTop ≤ C*d^2 := by
  obtain ⟨η, hη⟩ :=
    exists_actual_quenched_uniform_factorial_limit_w11 A₀ T₀ AC₀ B₀ W₀ μ₀
      (markedBoundarySource J₀).slices
  refine ⟨η, fun p => ?_⟩
  obtain ⟨hI, hA, hM, hQ, hW⟩ := hη p
  refine ⟨hI, hA, hM, hQ, ?_, ?_, hW⟩
  · intro L' hL'
    exact annealedAt_at_most_one B₀ quotientClassicalGeometry p.val p.property.le _ _ hL' hA
  · intro g n hs R f
    let : IsProbabilityMeasure (η p) := hI.1
    rw [actual_zero_factorial_integral]
    exact actual_real_zero_prelimit B₀ g n hs R f

end WP.V5.Local.FiniteDensityLaw
