import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendShell
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendDeficit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticDegree

/-! Compare the measured WP first variation and the compact curvature square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

local notation "H" => (by decide : 2 < 2 * 3 + (0 + 1))
local notation "N" => (0 : Fin 1 → ℝ)
local notation "B" => 2 * Real.pi ^ 2

variable {R : ℝ} (K : Drop.MeasuredCut (g := 3) (n := 1) H 0 (R ^ 2 / 2))

set_option maxHeartbeats 1800000 in
-- The constant and all the degrees other than two cancel in the same probe.
theorem square_gap (hr : 0 < R) (hl : R ≤ 1 / 2) (hh : R ≤ ShortExit.bound) (ε : ℝ) :
    volumeCoeff (g := 3) (n := 1) H 0 (R ^ 2 / 2) 1 - K.capSquareIntegral ε =
      weightedResidual * (B ^ 6 / 288) := by
  let a := R ^ 2 / 2
  have ha : 0 < a := by unfold a; positivity
  rw [volumeCoeff,(K.cap_square_sum ε).2,← Finset.sum_sub_distrib,← probe_primitive ha,
    Finset.mul_sum]
  change (∑ i : Fin 8, _) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, deficit_gap hl hh hr (positiveNode_bounds ha i).1
    (positiveNode_bounds ha i).2.2, mul_left_comm]

theorem shell_cut (hc : K.commonSweeps) (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) (ε : ℝ) :
    Tendsto (fun s => K.shellValue s - K.capSquareIntegral ε) (𝓝[>] 0)
      (𝓝 ((251 / 107520 - 3456 * cut geometricPsi 5 [7,6,3] 2) * (B ^ 6 / 288))) := by
  rw [← Sixteen.residual_cut,← square_gap K hr hl hh ε]
  exact (K.single_shell hc (by decide)).2.sub_const _

theorem shell_iff_cut (hc : K.commonSweeps) (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) (ε : ℝ) :
    Tendsto K.shellValue (𝓝[>] 0) (𝓝 (K.capSquareIntegral ε)) ↔
      cut geometricPsi 5 [7,6,3] 2 = 251 / 371589120 := by
  have h := K.single_shell hc (by decide)
  have e := square_gap K hr hl hh ε
  rw [Sixteen.residual_cut] at e
  have hp : 0 < B ^ 6 / 288 := by positivity
  constructor
  · intro ht
    rw [tendsto_nhds_unique h.2 ht,sub_self] at e
    have hz := (mul_eq_zero.mp e.symm).resolve_right hp.ne'
    linarith only [hz]
  intro he
  rw [he] at e
  norm_num at e
  exact (sub_eq_zero.mp e) ▸ h.2

theorem cut_four_four :
    cut geometricPsi 5 [7,6,3] 2 = 251 / 371589120 ↔ FourFour := by
  rw [← weighted_iff,Sixteen.residual_cut]
  constructor <;> intro h <;> linarith only [h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
