import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualJointDenseResidual

/-! The three conclusions of Corollary 18.4 on the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.DenseGeometry WP.RandomGeometry WP.Probability

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

set_option maxHeartbeats 3000000 in
-- The marked moduli and all three point processes have a common WP law.
/-- The original persistence window is used only for the Poisson conclusion. -/
theorem actual_corollary_18_4
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    (∀ L : ℝ, 0 < L → Tendsto (fun g => wpProbability G₀ g (n g)
      (sourceMicroscopicCuspidalEvent W₀ γ₀ g (n g) L)) atTop (𝓝 0)) ∧
    ((∀ j : ℕ, Tendsto (fun g => wpProbability G₀ g (n g)
        {X | ¬ sourceResidualInitialLevels A₀ T₀ AC₀ B₀ W₀ γ₀ g (n g) j X}) atTop (𝓝 0)) ∧
      (PersistenceWindow (actualPsiTheory
          (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)) n →
        ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
          IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
          LawConverges (fun g => wpProbability G₀ g (n g))
            (fun g => sourceResidualMicroscopicPoint W₀ γ₀
              actual_joint_spectral_regularity g (n g)) Q id)) := by
  exact ⟨(actual_joint_corollary_18_4 n hn).1,
    (actual_joint_corollary_18_4 n hn).2 actual_joint_spectral_regularity⟩

end WP.V5.GenuineChildCut
