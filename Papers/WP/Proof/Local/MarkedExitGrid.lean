import Papers.WP.Proof.Local.MarkedShortUniform
import Papers.WP.Proof.Local.MarkedExitWalk

/-! Subtree root and last descendant are at the same grid minimum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem grid_walk (t : FiniteTree) {i : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length) :
    grid t i = (ordinaryArityWalkAt ((ordinaryMarkedWordReadout t).map Prod.fst) i : ℝ) := by
  have he : rankTime (ordinaryMarkedWordReadout t) i =
      actualMarkedBridgeArityGridTime hi.le := by
    apply Subtype.ext
    change ((min i _ : ℕ) : ℝ) / _ = _
    rw [min_eq_left hi.le]
    rfl
  have hw := Nat.zero_lt_of_lt hi
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw : (0:ℝ) < _)
  rw [grid,he,originalOrdinaryTreeArityPath_grid _ _ hw hi.le, ← mul_assoc,
    mul_inv_cancel₀ hs.ne',one_mul]

theorem grid_block (t : FiniteTree) (u : OrdinaryExplorationTree) {b c : Word}
    (h : ordinaryMarkedWordReadout t = b ++ ordinaryMarkedWordReadout u.val.val ++ c)
    {i : ℕ} (hi : i < (ordinaryMarkedWordReadout u.val.val).length) :
    grid t b.length ≤ grid t (b.length + i) ∧
      (i + 1 = (ordinaryMarkedWordReadout u.val.val).length →
        grid t (b.length + i) = grid t b.length) := by
  have hR : ReadsOffspringWord 1 ((ordinaryMarkedWordReadout u.val.val).map Prod.fst) 0 := by
    rw [ordinaryMarkedWordReadout_map_fst, ordinaryDegreeWordReadout_eq_actual]
    exact actualOrdinaryLexicographicDegreeWord_read u
  have he := read_block (b := b.map Prod.fst) (c := c.map Prod.fst) hR i
    (by rw [List.length_map]; exact hi)
  simp only [List.length_map] at he
  have hm : b.length + i < (ordinaryMarkedWordReadout t).length := by
    rw [h,List.length_append,List.length_append]
    omega
  rw [grid_walk t ((Nat.le_add_right _ _).trans_lt hm),grid_walk t hm,h,
    List.map_append,List.map_append]
  exact ⟨by exact_mod_cast he.1, fun hh => by exact_mod_cast he.2 hh⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
