import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCountBorel
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Equation (V.6) on the common measured WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External MeasureTheory Set
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.PositiveBudgets

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "W₀" => actualCanonicalPositiveWPSource I₀ actual_joint_cohomological_comparison

set_option maxHeartbeats 1900000 in
-- The source bundle and its operator use the same dependent WP family.
/-- Uniform Borel, integrability and expectation bounds for the actual positive spectrum. -/
theorem actual_joint_wp_positive_local_count
    (K : Set ℝ) (hK : IsCompact K) (_hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ t : ℝ, t < 1 / 4 →
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, (n : ℝ) / (g : ℝ) ∈ K → ∀ hs : Stable g n,
      Measurable (fun X : (G₀).Moduli g n (fun _ => 0) =>
        ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}) ∧
      Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
        (ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}).toReal)
        (wpProbability G₀ g n) ∧
      (∫ X : (G₀).Moduli g n (fun _ => 0),
        (ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}).toReal
        ∂wpProbability G₀ g n) ≤ C * (g : ℝ) := by
  obtain ⟨C, hC, N, hN, h⟩ := compact_actual_positive_local_count_borel W₀
    (fun g n hs X => ActualOperator.closedDifferentialGraph_singleValued
      (sourceLift W₀ g n hs X).group) K hK
  exact ⟨C, hC, N, hN, fun t _ => h t⟩

end WP.V5.GenuineChildCut
