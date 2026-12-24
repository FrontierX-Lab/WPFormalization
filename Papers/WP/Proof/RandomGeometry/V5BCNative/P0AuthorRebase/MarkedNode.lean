import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedWeights

/-! Exact marked branch recursion with both possible positions of the distinguished leaf. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

theorem markedTerm_node (S : ClassicalSpineSource FixedCutProduct.halfType)
    {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) (l r : Shape)
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    markedTerm S θ (.node () l r) A = ∫⁻ z in sector θ (Real.pi / 2),
      markedTerm S z.1 l
        (fun a => treeTerm z.2 r (fun b => A (consTrajectory (true,z.swap,b) a))) +
      treeTerm z.1 l
        (fun a => markedTerm S z.2 r (fun b => A (consTrajectory (false,z,a) b))) := by
  have hc : ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ordinaryQ_pos).ne'
  let s : Shape := .node () l r
  change ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ *
    (ENNReal.ofReal ordinaryQ ^ s.numLeaves *
      ∑ i : LeafNodeIndex s, ∫⁻ x, markedCell S s A i x ∂chamber true θ s) = _
  rw [marked_split_integral hθ l r _ (measurable_markedCell S s A hA),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ hc]
  apply lintegral_congr
  intro z
  let F (i : LeafNodeIndex l ⊕ LeafNodeIndex r) :=
    ∫⁻ x, ∫⁻ y, markedCell S s A i ((WP.V5.BC.splitBranch l r).symm (z,x,y))
      ∂chamber true z.2 r ∂chamber true z.1 l
  change ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ *
    (ENNReal.ofReal ordinaryQ ^ s.numLeaves * ∑ i, F i) = _
  rw [Fintype.sum_sum_type F, mul_add, mul_add]
  exact congrArg₂ (· + ·) (marked_cell_left_weight S l r A hA z)
    (marked_cell_right_weight S l r A hA z)

theorem markedTerm_node_le (S : ClassicalSpineSource FixedCutProduct.halfType)
    {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) (l r : Shape)
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    markedTerm S θ (.node () l r) A ≤ ∫⁻ z in sector θ (Real.pi / 2),
      markedTerm S z.1 l
        (fun a => treeTerm z.2 r (fun b => A (consTrajectory (true,z.swap,b) a))) +
      treeTerm z.1 l
        (fun a => markedTerm S z.2 r (fun b => A (consTrajectory (false,z,a) b))) :=
  (markedTerm_node S hθ l r A hA).le

end WP.V5.Brownian.BC.P0AuthorRebase
