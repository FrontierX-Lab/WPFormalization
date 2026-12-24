import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBranch

/-! Hyperbolic normalization and logarithmic area read on any centered disk branch. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

open scoped MatrixGroups UpperHalfPlane
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
open Filling Filling.Developing WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea

def upper (T : SL(2, ℝ)) (z : ℂ) : ℂ := diskLift T z

theorem upper_pull (T : SL(2, ℝ)) : PullMetric (Real.log 2) (upper T) 0 := by
  apply mobius_pull T (a := inverseCayley)
  have he : inverseCayley 0 = I := by simp [inverseCayley]
  have hd := hasDerivAt_inverseCayley 0 (by simp)
  refine ⟨by rw [he]; norm_num, hd.differentiableAt, ?_⟩
  rw [he, hd.deriv, Real.exp_log (by norm_num), normSq_eq_norm_sq]
  norm_num [norm_mul]

theorem upper_ratio (T : SL(2, ℝ)) :
    ‖deriv (upper T) 0‖ ^ 2 / (upper T 0).im ^ 2 = 4 := by
  obtain ⟨hp, _, he⟩ := upper_pull T
  rw [Real.exp_log (by norm_num), normSq_eq_norm_sq] at he
  rw [← he, mul_div_cancel_right₀ _ (pow_ne_zero 2 hp.ne')]
  norm_num

theorem upper_branch (T : SL(2, ℝ)) {a : ℂ → ℂ} (ha : a 0 = 0) (hd : deriv a 0 ≠ 0) :
    PullMetric (Real.log (2 * ‖deriv a 0‖ ^ 2)) (upper T ∘ a) 0 ∧
      branchLog (upper T ∘ a) 0 = Real.log (2 * ‖deriv a 0‖ ^ 2) := by
  obtain ⟨hp, hc, he⟩ := upper_pull T
  rw [Real.exp_log (by norm_num)] at he
  have hg : 0 < ((upper T ∘ a) 0).im := by rwa [Function.comp_apply, ha]
  have hk := differentiableAt_of_deriv_ne_zero hd
  have hh : DifferentiableAt ℂ (upper T) (a 0) := ha.symm ▸ hc
  have hv : 2 * (2 * ‖deriv a 0‖ ^ 2) * ((upper T ∘ a) 0).im ^ 2 =
      normSq (deriv (upper T ∘ a) 0) := by
    rw [Function.comp_apply, deriv_comp 0 hh hk, ha, normSq_mul, ← he, normSq_eq_norm_sq]
    ring
  have hn := norm_pos_iff.mpr hd
  refine ⟨⟨hg, hh.comp _ hk, by rwa [Real.exp_log (by positivity)]⟩, ?_⟩
  rw [branchLog, ← hv]
  congr 1
  field_simp

end WP.Analysis.PlanarRegularity.Beltrami
