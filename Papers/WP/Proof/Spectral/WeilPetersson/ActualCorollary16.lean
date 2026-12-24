import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualDirectCatalogue
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingResidualDirectRanks

/-! Corollary 16.2 for the residual edge law and the initial ranks on the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.Probability
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.UniformCuspidalExclusion
open WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelModes WP.V5.AmbientSpectral WP.V5.Spectral.CriticalCountProof

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "M₀" => markedBoundaryCarrier AC₀ J₀ MI₀
local notation "S₀" => actualJointSpectralGeometry

set_option maxHeartbeats 3000000 in
-- The marked core and the spectral and curve models share one dependent moduli family.
/-- All residual and cuspidal point processes on the original measured family. -/
theorem actual_corollary_16_2
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0)) :
    let hG := γ₀
    let Q := actual_joint_spectral_regularity
    LawConverges (fun g => wpProbability G₀ g (n g))
      (fun g X => (movingSourceResidualDeficitPoint hG Q g (n g) X,
        movingSourceCuspidalDeficitPoint hG Q g (n g) X))
          movingEdgePoissonLaw (fun ξ => (ξ, emptyPointMeasure)) ∧
    (∀ a > 0,
      Tendsto (fun g => ∫⁻ X, (movingSourceResidualDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a ≤ x.val} ∂wpProbability G₀ g (n g)) atTop
        (𝓝 (ENNReal.ofReal (edgeIntensityConstant / a))) ∧
      Tendsto (fun g => ∫⁻ X, (movingSourceCuspidalDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a ≤ x.val} ∂wpProbability G₀ g (n g)) atTop (𝓝 0)) ∧
    (∀ j : ℕ, Tendsto (fun g => wpProbability G₀ g (n g) {X | ¬ ∃ a > 0,
      j ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
      sourceCuspWindow W₀ hG g (n g) (1 / 4 - a * (cuspScale g (n g)) ^ 2) X = 0}) atTop
        (𝓝 0)) ∧
    ∀ ε > 0, Tendsto (fun g => wpProbability G₀ g (n g)
      {X | ε ≤ |(1 / 4 - movingSourceCuspidalGap hG Q g (n g) X) /
        (cuspScale g (n g)) ^ 2|}) atTop (𝓝 0) := by
  exact wp_moving_residual_exhaustion_of_original_catalogue_direct M₀ B₀ W₀
    (markedBoundarySource J₀) T₀ AC₀ (actualCanonicalWPCuts I₀ h₀)
    (actualCanonicalWPRestriction I₀ h₀) MI₀ FunnelLongWaist.literalFunnelFamily
    (by norm_num [WP.Stable]) γ₀ actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization)
    normalizedHuangBump
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hp hRatio

set_option maxHeartbeats 3000000 in
-- Transfer the repeated ranks and the actual cusp atlas on precisely this family.
/-- The initial positive ranks are wholly residual through the given ordered energy. -/
theorem actual_corollary_16_2_initial_ranks
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0)) (j : ℕ) :
    let hG := γ₀
    ∃ E : ∀ g, Set ((G₀).Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => wpProbability G₀ g (n g) (E g)) atTop (𝓝 1) ∧
      ∀ g X, X ∈ E g →
        ∃ (hs : WP.Stable g (n g)) (t : ActualOperator.LowEnergy),
          t.val = originalCriticalEnergy S₀ X j ∧
          (∀ k ≤ j, ∃ ell, (S₀).positiveEigenvalue X (k + 1) = some ell ∧ ell ≤ t.val) ∧
          sourceCuspWindow W₀ hG g (n g) t.val X = 0 ∧
          ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t.val →
            eigenspace (ActualOperator.laplacian (sourceLift W₀ g (n g) hs X).group
              (hG g (n g) hs X)) e.val =
            Cusps.residualEigenspace ((literalCuspData W₀ hG).atlas g (n g) hs X)
              (hG g (n g) hs X) e.val := by
  exact literal_moving_initial_ranks_are_residual_direct M₀ B₀ W₀
    (markedBoundarySource J₀) actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization)
    normalizedHuangBump T₀ AC₀
    (actualCanonicalWPCuts I₀ h₀) (actualCanonicalWPRestriction I₀ h₀) MI₀ n hc hp hRatio j

/-- In the original energy coordinate the cuspidal expectation vanishes on the
closed moving prefix for every fixed positive threshold. -/
theorem actual_corollary_16_2_cuspidal_mean
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫⁻ X, sourceCuspWindow W₀ γ₀ g (n g)
      (1 / 4 - a * (cuspScale g (n g)) ^ 2) X ∂wpProbability G₀ g (n g)) atTop (𝓝 0) := by
  refine (((actual_corollary_16_2 n hc hp hRatio).2.1 a ha).2).congr' ?_
  filter_upwards [hp] with g hg
  exact lintegral_congr
    (movingSourceCuspidalDeficitPoint_upper_tail γ₀ actual_joint_spectral_regularity g
      (n g) hg a ha)

end WP.V5.GenuineChildCut
