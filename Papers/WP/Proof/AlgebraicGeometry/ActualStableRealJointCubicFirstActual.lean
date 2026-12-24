import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstOrder
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstExtract

/-! All single-marked mixed coefficients and the actual one-length volume. -/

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



set_option maxHeartbeats 2200000 in
-- Identify the measured and compact coefficients at the same degree and radius.
theorem geometric_axis_gap (g : ℕ) (hg : 2 ≤ g) (n k : ℕ) (hk : k ≤ WP.dimension g (n + 1)) :
    mixedGap topologicalPsiTheory g (k :: List.replicate n 0) (WP.dimension g (n + 1) - k) = 0 := by
  have h : 2 < 2 * g + (n + 1) := by omega
  let R := min (min (1 / 2 : ℝ) ShortExit.bound) (turnRadius / 2)
  have hr : 0 < R := lt_min (lt_min (by norm_num) ShortExit.bound_pos) (half_pos turnRadius_pos)
  have h₁ : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ ShortExit.bound := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : R ≤ turnRadius / 2 := min_le_right _ _
  have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
  obtain ⟨K,hK,_,hN,hc⟩ := common_sweeps (g := g) (n := n + 1) h (by omega) 0
    (show 0 < R ^ 2 / 2 by positivity) he
  have hd : k < WP.dimension g (n + 1 + 1) := by unfold WP.dimension at *; omega
  exact projected_gap h hr h₁ h₂ hd
    ((K.waist_cap_order hK hN hc 1 hd).trans (K.cap_order_sum 1 k))

theorem geometric_axis_volume (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (actualWPModuliMeasure g (n + 1) (Function.update 0 0 x) Set.univ).toReal =
      boundaryValue g (n + 1) (Function.update 0 0 x) := by
  have h : 2 < 2 * g + (n + 1) := by omega
  rw [eq_comm,← sub_eq_zero,single_axis_physical_gap topologicalPsiTheory
    (g := g) (n := n) h x hx]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [geometric_axis_gap g hg n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
