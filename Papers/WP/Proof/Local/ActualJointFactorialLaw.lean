import Papers.WP.Proof.Local.RealWindowFactorialConcentration.Printed
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalLimitGroup
import Papers.WP.Proof.Local.FiniteFactorial.ZeroOrder
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The printed fibre family for both empirical concentration and the unique group law. -/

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

open Classical in
theorem joint_limit_group_factorial
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hLam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam)) :
    let C := quotientClassicalGeometry
    let ρ (k : ℕ) := surfaceRootedWPLaw B₀ (gs k) (ns k) (hs k)
    ∃ F : FibreFamily G₀,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup ((W₀).typeData g n
              st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
        (∀ m, MemLp (empiricalStatistic B₀ (gs m) (ns m) (hs m) R j f.val)
          2 (wpProbability G₀ (gs m) (ns m))) ∧
        Tendsto (fun m => ∫ X : (G₀).Moduli (gs m) (ns m) (fun _ => 0),
          (empiricalStatistic B₀ (gs m) (ns m) (hs m) R j f.val X -
            fullPrintedLimitFunctional F lam R hR j hj f) ^ 2
          ∂wpProbability G₀ (gs m) (ns m)) atTop (𝓝 (0 : ℝ))) ∧
      ∃! η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
        (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
          ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R))
          (η.map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0)) ∧
        (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((ρ k).map (fun Γ => actualFullWindow Γ N))
          (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
        (∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw B₀ C (gs k) (ns k) (hs k) r)
          (ballLaw C (unframedQuotientLaw C η) r)) atTop (𝓝 0)) ∧
        (∀ R : ℝ, expectedFactorialMeasure (η.map (fun Γ => primitiveConfigurationExact Γ R)) 0 =
          Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
        (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
            (η.map (fun Γ => primitiveConfigurationExact Γ R)) j) =
            fullPrintedLimitFunctional F lam R hR j hj f) := by
  intro C ρ
  obtain ⟨F, hRep, hLaw⟩ :=
    original_unique_wp_limit_group A₀ T₀ B₀ W₀ μ₀ (markedBoundarySource J₀).slices
      gs ns hs hg lam hLam hd
  refine ⟨F, hRep, ?_, hLaw⟩
  intro R hR j hj f
  exact actual_real_printed_l2 B₀ W₀ (markedBoundarySource J₀).slices F hRep
    T₀ AC₀ μ₀ gs ns hs hg lam hLam hd R hR j hj f

open Classical in
theorem joint_empirical_zero (g n : ℕ) (hs : WP.Stable g n) (R : ℝ)
    (f : WindowTuple R 0 → ℝ) (Y : (G₀).Moduli g n (fun _ => 0) → ℝ) :
    let a := extendWindowTest f (fun i : Fin 0 => Fin.elim0 i)
    let Z := empiricalStatistic B₀ g n hs R 0 f
    let ν := wpProbability G₀ g n
    (∀ X, Z X = a) ∧ prelimitWindowIntegral B₀ g n hs R 0 f = a ∧
      (∫ X, (Z X - a) ^ 2 ∂ν) = 0 ∧ ProbabilityTheory.variance Z ν = 0 ∧
      ProbabilityTheory.covariance Z Y ν = 0 ∧ ProbabilityTheory.covariance Y Z ν = 0 :=
  ⟨empiricalStatistic_zero B₀ g n hs R f, actual_real_zero_prelimit B₀ g n hs R f,
    actual_real_zero_squared_error B₀ g n hs R f,
    actual_real_zero_variance_covariance B₀ g n hs R f Y⟩

end WP.V5.Local.FiniteDensityLaw
