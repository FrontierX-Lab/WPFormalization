import Papers.WP.Proof.Spectral.WeilPetersson.MovingPantsOrdered
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization

/-! The localization clause of Theorem 16.1 with the actual closed pairs of pants. -/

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
-- The cut atlas and spectral operator refer to the same canonical WP point.
/-- Full geometric localization for each fixed initial list of positive ranks. -/
theorem actual_theorem_16_1_pants
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g : ℝ) ^ δ) ∧
    ∃ E : ∀ g, Set ((G₀).Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => wpProbability G₀ g (n g) (E g)) atTop (𝓝 1) ∧
      ∀ g X, X ∈ E g →
        MovingPantsOrderedLocalization (AC := AC₀) (actualCanonicalWPCuts I₀ h₀)
          γ₀ S₀ X j ε (movingLocalizedAreaBound n g) := by
  exact moving_pants_ordered_localization M₀ B₀ W₀ (markedBoundarySource J₀)
    actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization)
    normalizedHuangBump T₀ AC₀ (actualCanonicalWPCuts I₀ h₀)
    (actualCanonicalWPRestriction I₀ h₀) MI₀ n hc hclog j ε hε

end WP.V5.GenuineChildCut
