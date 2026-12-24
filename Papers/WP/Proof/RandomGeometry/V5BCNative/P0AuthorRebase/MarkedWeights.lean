import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedBranch

/-! The two weighted contributions for a fixed value of the first angle pair. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

private theorem weight_finite :
    ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ ≠ ∞ :=
  ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ordinaryQ_pos).ne'

theorem marked_cell_left_weight (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A) (z : Angle) :
    ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ *
      (ENNReal.ofReal ordinaryQ ^ (.node () l r : Shape).numLeaves *
        ∑ i : LeafNodeIndex l, ∫⁻ x, ∫⁻ y, markedCell S (.node () l r) A (Sum.inl i)
          ((WP.V5.BC.splitBranch l r).symm (z,x,y))
          ∂chamber true z.2 r ∂chamber true z.1 l) =
      markedTerm S z.1 l
        (fun a => treeTerm z.2 r (fun b => A (consTrajectory (true,z.swap,b) a))) := by
  unfold markedTerm treeTerm
  simp_rw [marked_cell_left S l r A hA z]
  simp_rw [lintegral_const_mul' (ENNReal.ofReal ordinaryQ ^ r.numLeaves) _
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  rw [← Finset.mul_sum, BinaryTree.numLeaves, pow_add, mul_assoc]

private theorem marked_cell_right_sum (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A) (z : Angle) :
    (∑ j : LeafNodeIndex r, ∫⁻ x, ∫⁻ f, ∫⁻ y, markedCell S r
        (fun v => A (consTrajectory (false,z,graft l x f) v)) j y
        ∂chamber true z.2 r ∂inputLaw l ∂chamber true z.1 l) =
      ∫⁻ x, ∫⁻ f, ∑ j : LeafNodeIndex r, ∫⁻ y, markedCell S r
        (fun v => A (consTrajectory (false,z,graft l x f) v)) j y
        ∂chamber true z.2 r ∂inputLaw l ∂chamber true z.1 l := by
  let B := fun (j : LeafNodeIndex r) (x : Coordinates l) (f : forestInput l) =>
    ∫⁻ y, markedCell S r (fun v => A (consTrajectory (false,z,graft l x f) v)) j y
      ∂chamber true z.2 r
  have hm (j : LeafNodeIndex r) : Measurable (uncurry (B j)) := by
    unfold B markedCell
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hA.comp (measurable_consTrajectory.comp
      ((measurable_const.prodMk (measurable_const.prodMk
        ((measurable_graft l).comp measurable_fst.fst.fst))).prodMk
          ((measurable_assemble r j).comp (measurable_fst.fst.snd.prodMk
            (measurable_fst.snd.prodMk (measurable_subtype_coe.comp measurable_snd))))))
  refine (lintegral_finsetSum Finset.univ (fun j _ =>
    (hm j).lintegral_prod_right (ν := inputLaw l))).symm.trans ?_
  apply lintegral_congr
  intro x
  exact (lintegral_finsetSum Finset.univ (fun j _ => (hm j).comp
    (measurable_const.prodMk measurable_id))).symm

theorem marked_cell_right_weight (S : ClassicalSpineSource FixedCutProduct.halfType)
    (l r : Shape) (A : Trajectory → ℝ≥0∞) (hA : Measurable A) (z : Angle) :
    ENNReal.ofReal (H (Real.pi / 2)) / ENNReal.ofReal ordinaryQ *
      (ENNReal.ofReal ordinaryQ ^ (.node () l r : Shape).numLeaves *
        ∑ j : LeafNodeIndex r, ∫⁻ x, ∫⁻ y, markedCell S (.node () l r) A (Sum.inr j)
          ((WP.V5.BC.splitBranch l r).symm (z,x,y))
          ∂chamber true z.2 r ∂chamber true z.1 l) =
      treeTerm z.1 l (fun a =>
        markedTerm S z.2 r (fun b => A (consTrajectory (false,z,a) b))) := by
  unfold treeTerm markedTerm
  simp_rw [marked_cell_right S l r A hA z]
  rw [marked_cell_right_sum S l r A hA z]
  simp_rw [lintegral_const_mul' _ _ weight_finite,
    lintegral_const_mul' (ENNReal.ofReal ordinaryQ ^ r.numLeaves) _
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  rw [BinaryTree.numLeaves, pow_add, mul_assoc, mul_left_comm]
  rfl

end WP.V5.Brownian.BC.P0AuthorRebase
