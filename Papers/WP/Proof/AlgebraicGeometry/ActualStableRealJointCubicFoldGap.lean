import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldBoth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFifth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapFifth

/-! Identify the limiting two-pair curvature integral with the actual geometric coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

open Drop

set_option maxHeartbeats 1600000 in
-- Identify the two explicit atlas integrands and their common factor four.
theorem fifth_annular_vanishing (ε δ : ℝ)
    {a : ℝ} (L : MeasuredCut (g := 5) (n := 3) (by decide) 1 a)
    (hL : ActualReflection (stable_succ (by decide : 2 < 2 * 5 + 3)) L.J)
    (hM : GoodPotential (stable_succ (by decide : 2 < 2 * 5 + 3)) L.N) :
    Tendsto (fifthSquareTest L δ) (𝓝[>] 0) (𝓝 0) := by
  let hr : 2 < 2 * 5 + 2 := by decide
  obtain ⟨K,hK,_,hN,_⟩ := common_sweeps (stable_succ hr) (by decide) (1 : Fin 2).succ
    L.positive L.small
  have h := K.pair_square_limit (hr := hr) (u := (0 : Fin 2)) L hK hN hL hM (by decide) ε δ
  have h' := (JointCap.fifth_cap_limit K δ ε).sub h
  have cancel {x : ℝ} (hx : Tendsto (fifthSquareTest L δ) (𝓝[>] 0) (𝓝 (x - x))) :
      Tendsto (fifthSquareTest L δ) (𝓝[>] 0) (𝓝 0) := by
    rwa [sub_self] at hx
  exact cancel h'

theorem geometric_fifth_gap : mixedGap topologicalPsiTheory 5 [1,1] 12 = 0 := by
  let hr : 2 < 2 * 5 + 3 := by decide
  have hp := turnRadius_pos
  obtain ⟨L,hL,_,hM,_⟩ := common_sweeps hr (by decide) 1
    (show 0 < (turnRadius / 2) ^ 2 / 2 by positivity) le_rfl
  have h := tendsto_nhds_unique (fifth_square_limit L hL hM 1)
    (fifth_annular_vanishing 1 1 L hL hM)
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
