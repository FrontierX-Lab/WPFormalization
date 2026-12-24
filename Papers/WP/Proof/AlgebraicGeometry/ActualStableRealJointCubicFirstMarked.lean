import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstExtract
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistVanish
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedGap

/-! Two actual DVV tests in every genus at least five, from a single moment. -/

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
-- Match the actual collision family, the cap sum and the interpolated mass in one diagram.
theorem geometric_marked (g : ℕ) (hg : 3 ≤ g) (n : ℕ) :
    mixedGap topologicalPsiTheory g (1 :: List.replicate n 0) ((3*g-3)+n) = 0 := by
  have h : 2 < 2 * g + (n+1) := by omega
  let R := min (min (1 / 2 : ℝ) ShortExit.bound) (turnRadius / 2)
  have hr : 0 < R := lt_min (lt_min (by norm_num) ShortExit.bound_pos) (half_pos turnRadius_pos)
  have h₁ : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : R ≤ ShortExit.bound := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : R ≤ turnRadius / 2 := min_le_right _ _
  have he : R ^ 2 / 2 ≤ (turnRadius / 2) ^ 2 / 2 := by gcongr
  obtain ⟨K,hK,_,hN,hc⟩ := common_sweeps (g := g) (n := n+1) h (by omega) 0
    (show 0 < R ^ 2 / 2 by positivity) he
  have e := (K.waist_cap_square hK hN hc 1).trans (K.cap_square_sum 1).2
  have hd : WP.dimension g (n+1) - 1 = (3*g-3)+n := by unfold WP.dimension; omega
  rw [← hd]
  exact projected_gap h hr h₁ h₂ (by unfold WP.dimension; omega) e

theorem geometric_marked_gap (g : ℕ) (hg : 4 ≤ g) : Tower.gap g = 0 :=
  Tower.gap_of_marked g hg (geometric_marked g (by omega))

theorem geometric_marked_tests (g : ℕ) (hg : 5 ≤ g) :
    Tower.test g [3] ∧ Tower.test g [2,2] :=
  Tower.tests_of_marked g hg fun k hk => geometric_marked k (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
