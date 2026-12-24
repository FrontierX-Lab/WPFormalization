import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighVanish
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighJointGap

/-! Identify the two specified axes of the descendants in every genus at least three. -/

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

theorem geometric_two_axes {g n : ℕ} (hg : 3 ≤ g) {t u : Fin n}
    (htu : t ≠ u) (p q : ℕ) (hd : p + q ≤ WP.dimension g n) :
    mixedGap topologicalPsiTheory g (List.ofFn (axisDegrees (HighCap.axes htu) ![p,q]))
      (WP.dimension g n - (p + q)) = 0 := by
  let hr : 2 < 2 * g + n := by omega
  have hp := turnRadius_pos
  have ha : 0 < (turnRadius / 2) ^ 2 / 2 := by positivity
  obtain ⟨K,hK,_,hN,_⟩ := common_sweeps (stable_succ hr) (by omega) t.succ ha le_rfl
  obtain ⟨L,hL,_,hM,_⟩ := common_sweeps (stable_succ hr) (by omega) u.succ ha le_rfl
  have hd' : WP.dimension g n < WP.dimension g (n + 2) := by
    rw [Collision.dimension_succ (stable_succ hr),Collision.dimension_succ hr]
    omega
  have hz := K.high_pair_vanishing (hr := hr) L hK hN hL hM htu p q (by omega) (by omega)
  have ht := high_joint_gap hg htu L hM topologicalPsiTheory p q
  rw [ite_eq_left hd] at ht
  have he := tendsto_nhds_unique ht hz
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))
  exact (mul_eq_zero.mp he').resolve_left (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
