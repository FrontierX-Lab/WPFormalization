import Papers.WP.Proof.Spectral.Cusps.PantsWideWP
import Papers.WP.Proof.Spectral.Cusps.PantsCanonicalLabels
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.Spectral.Joint.RankedLowSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! The positive subquarter spectrum on the common WP family, with
both pants bounds on their full original ranges. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.ShortPantsResidual
open scoped ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "C₀" => actual_joint_wp_cut_source.2.2.2.2.1
local notation "A₀" => actual_joint_wp_cut_source.2.2.1
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

set_option maxHeartbeats 2100000 in
-- Resolve the common labelled moduli family in the cut and differential graph.
theorem actual_joint_many_pants_low_count (g n : ℕ) (hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) (j : ℕ) (ε : ℝ)
    (_hj : 1 ≤ j) (hp : 0 < ε) (hq : ε < 1 / 4) (hc : j + 1 ≤ (H₀).pantsCount X (ε / 6)) :
    (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
      (γ₀ g n hs X) {e | e.val ≤ ε} := by
  have hg : 1 ≤ g := by
    have hpos : 0 < (H₀).pantsCount X (ε / 6) := lt_of_lt_of_le (Nat.succ_pos _) hc
    obtain ⟨⟨c, _, S, hc, _⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact actual_labelled_planar_genus_pos g n hs X c S hc
  exact source_many_pants_low_count T₀ R₀ C₀ A₀ K₀ W₀ γ₀ g n hs X j ε hg hp hq hc

set_option maxHeartbeats 2100000 in
-- The labelled curve, weak operator and source lift use the same measured moduli.
/-- The ranked spectral geometry is built from the actual Laplacian counting measure. -/
def actualJointSpectralGeometry : SpectralGeometry H₀ :=
  rankedSpectralGeometry W₀ γ₀ actual_joint_spectral_regularity
    actual_joint_many_pants_low_count (source_single_pant_low_count T₀ R₀ C₀ A₀ K₀ W₀ γ₀)

theorem actualJointSpectralGeometry_value {g n : ℕ} (X : (G₀).Moduli g n (fun _ => 0)) (j : ℕ) :
    actualJointSpectralGeometry.positiveEigenvalue X j = rankedSourceValue W₀ γ₀ X j := rfl

end WP.V5.GenuineChildCut
