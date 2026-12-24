import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapInitial
import Papers.WP.Proof.Spectral.WeilPetersson.ActualLowObservable

/-! Corollary 18.4 on the common measured Weil–Petersson family. -/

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

private theorem joint_cusp_scale :
    ∃ b : ℝ, 0 < b ∧ b * Real.exp 1 < 2 * Real.sinh (1/4) := by
  have h : 0 < Real.sinh (1 / 4) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨Real.sinh (1 / 4) / Real.exp 1, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  linarith

set_option maxHeartbeats 2200000 in
-- The WP measure and the actual cusp atlas are compared in one dependent family.
/-- No spectral regularity input is required for microscopic exclusion. -/
theorem actual_joint_microscopic_cuspidal_exclusion
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ) :
    Tendsto (fun g => wpProbability G₀ g (n g)
      (sourceMicroscopicCuspidalEvent W₀ γ₀ g (n g) L)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hSmall⟩ := joint_cusp_scale
  have hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by positivity) hb]
    exact (le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))).trans_lt hSmall
  obtain ⟨_, _, _, _, _, MI, _, J, _⟩ := actual_joint_wp_cut_source
  exact source_dense_microscopic_cuspidal_exclusion_of_scaled W₀ γ₀ b hdeep n hn L
    ((source_native_cusp_zero_proposition_r1 W₀ T₀ (actualCanonicalWPRestriction I₀ h₀)
      MI J compactCoreDirichletCheeger_actual hb hSmall).2 n hn)

set_option maxHeartbeats 2900000 in
-- The ambient, cut, moduli and source indices reduce through the same comparison.
/-- On the fixed WP family the first conclusion has no regularity premise.
The next two use the regularity of its actual spectral observables. -/
theorem actual_joint_corollary_18_4
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    (∀ L : ℝ, 0 < L → Tendsto (fun g => wpProbability G₀ g (n g)
      (sourceMicroscopicCuspidalEvent W₀ γ₀ g (n g) L)) atTop (𝓝 0)) ∧
    (∀ Reg : SpectralClassicalRegularity W₀ γ₀,
      (∀ j : ℕ, Tendsto (fun g => wpProbability G₀ g (n g)
        {X | ¬ sourceResidualInitialLevels A₀ T₀ AC₀ B₀ W₀ γ₀ g (n g) j X}) atTop (𝓝 0)) ∧
      (PersistenceWindow (actualPsiTheory
          (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)) n →
        ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
          IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
          LawConverges (fun g => wpProbability G₀ g (n g))
            (fun g => sourceResidualMicroscopicPoint W₀ γ₀ Reg g (n g)) Q id)) := by
  refine ⟨fun L _ => actual_joint_microscopic_cuspidal_exclusion n hn L, ?_⟩
  intro Reg
  obtain ⟨b,hb,hSmall⟩ := joint_cusp_scale
  obtain ⟨_, _, _, _, C, MI, _, J, _⟩ := actual_joint_wp_cut_source
  exact (source_corollary_18_4_actual A₀ T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) B₀ W₀ γ₀ Reg
    C MI (actualCanonicalWPRestriction I₀ h₀) J hb hSmall n hn).2

end WP.V5.GenuineChildCut
