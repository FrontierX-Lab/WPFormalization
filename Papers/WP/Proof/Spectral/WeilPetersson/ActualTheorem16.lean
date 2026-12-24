import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingCanonical

/-! Theorem 16.1 on the actual measured WP family, including the ordered eigenfunctions. -/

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
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.FullMultiplicity WP.V5.Spectral.HeckeScalarProof WP.V5.AmbientSpectral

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
-- The measured model, cuts, spectral multiplicities and localized modes share the same index.
/-- The moving spectral edge, its closed tails, gap, ordered deficits and localized simple modes. -/
theorem actual_theorem_16_1
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    let hG := γ₀
    let Q := actual_joint_spectral_regularity
    let c (g : ℕ) := cuspScale g (n g)
    let μ (g : ℕ) := wpProbability G₀ g (n g)
    let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
    (∀ᶠ g in atTop, ∃ hp : 0 < c g, ∀ X,
        (Ξ g X).toMeasure = Measure.sum (fun j : SubquarterIndex S₀ X =>
          Measure.dirac (movingDeficitOfEnergy (c g) hp (indexEnergy S₀ X j)))) ∧
    LawConverges μ Ξ movingEdgePoissonLaw id ∧
    (∀ a : ℝ, 0 < a → Tendsto
      (fun g => ∫⁻ X, (Ξ g X).toMeasure {x : EdgeDeficit | a ≤ x.val} ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant / a)))) ∧
    (∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges μ (fun g X i => (Ξ g X).toMeasure {x : EdgeDeficit | a i ≤ x.val})
        movingEdgePoissonLaw
        (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i ≤ x.val})) ∧
    (LawConverges μ (fun g X => (1 / 4 - sourceActualGap W₀ hG g (n g) X) / (c g) ^ 2)
        (movingEdgeFrechetLaw : Measure ℝ) id ∧
      ∀ x : ℝ, 0 < x →
        (movingEdgeFrechetLaw : Measure ℝ).real (Iic x) = Real.exp (-edgeIntensityConstant / x)) ∧
    (∀ r : ℕ, LawConverges μ
      (fun g X (i : Fin r) => (1 / 4 - originalCriticalEnergy S₀ X i.val) / (c g) ^ 2)
      movingArrivalPoissonLaw
      (fun ξ (i : Fin r) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g : ℝ) ^ δ) ∧
      ∃ E : ∀ g, Set ((G₀).Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => μ g (E g)) atTop (𝓝 1) ∧
        ∀ g X, X ∈ E g → OriginalMovingOrderedLocalization (T := T₀) (AC := AC₀)
          hG S₀ X j ε (movingLocalizedAreaBound n g) := by
  exact literal_moving_edge M₀ B₀ W₀ (markedBoundarySource J₀) actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization) T₀ AC₀
    (actualCanonicalWPCuts I₀ h₀) (actualCanonicalWPRestriction I₀ h₀) MI₀ n hc hclog

end WP.V5.GenuineChildCut
