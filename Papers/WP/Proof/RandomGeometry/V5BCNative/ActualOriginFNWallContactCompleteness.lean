import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuffCrossingCoorientation
import Papers.WP.Proof.Local.CutTree.NativeDualTree

/-! A literal original cut path uses exactly the cuff walls separating
its two true ideal endpoints. This gives both directions of contact support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- A physically lifted original cuff occurs on the simple chamber path
if and only if its two finite, nonzero ideal endpoint poles straddle it. -/
theorem actual_origin_fn_wall_on_path_iff_axial_poles_opposite
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {v w : Vertex Γ cut} (p : (dualGraph Γ cut).Walk v w) (hp : p.IsPath)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈
      closure (klein '' CutTree.componentRegion Γ cut v))
    (hY : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal y) ∈
      closure (klein '' CutTree.componentRegion Γ cut w)) :
    L ∈ p.darts.map (actualOriginCutDartWall cut) ↔ (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) := by
  obtain ⟨a,b,hab,ha,hb,_⟩ := native_wall_has_adjacent_edge Γ cut hCut L
  obtain ⟨ε,hε,hPole⟩ := actual_origin_fn_axial_wall_sign_at_ideal_cusp Γ cut hCut L Q hQ
  rw [actual_origin_cut_walk_wall_mem_iff_edge cut hCut L hab ha hb p,
    actual_origin_cut_path_edge_iff_separates Γ cut hCut L hab ha hb p hp,
    hPole v x hx hX,hPole w y hy hY]
  rcases hε with rfl | rfl <;> simp only [one_mul,neg_one_mul,neg_pos]
  all_goals
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;> grind

end WP.V5.Brownian.BC
