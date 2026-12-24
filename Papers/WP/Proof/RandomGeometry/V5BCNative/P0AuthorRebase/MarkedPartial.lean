import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreePartial
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedNode
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedNil
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.InfiniteSplit

/-! Domination with one marked infinite subtree in either orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem marked_partial (S : ClassicalSpineSource FixedCutProduct.halfType) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    TestBound n (markedTerm S θ) (infiniteLaw θ) := by
  induction n generalizing θ with
  | zero =>
    intro A _
    simp [trees]
  | succ n ih =>
    intro A hA
    have he : infiniteLaw (Real.pi / 2) =
        ENNReal.ofReal (H (Real.pi / 2)) •
        RootCone.sourceTrajectoryLaw FixedCutProduct.halfType S :=
      infiniteLaw_eq _ S
    rw [sum_trees,markedTerm_nil S hθ A hA,← he]
    refine le_trans (add_le_add le_rfl ?_) (infinite_split hθ A hA)
    refine sector_bound_sum n (fun l r => markedTerm S θ (.node () l r) A)
      (fun l r z => markedTerm S z.1 l
          (fun a => treeTerm z.2 r (fun b => A (consTrajectory (true,z.swap,b) a))) +
        treeTerm z.1 l
          (fun a => markedTerm S z.2 r (fun b => A (consTrajectory (false,z,a) b))))
      _ (fun l r => (markedTerm_node S hθ l r A hA).le) ?_
    intro z hz
    have : SFinite (finiteLaw z.2) := by unfold finiteLaw; infer_instance
    obtain ⟨ha,hb⟩ := sector_coords hz
    rw [Finset.sum_add_distrib, add_comm]
    exact add_le_add
      (branch_bound (tree_partial n ha) (ih hb) (tree_control z.1)
        (fun a b => A (consTrajectory (false,z,a) b))
        (hA.comp (measurable_consTrajectory.comp
          ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
            measurable_snd))))
      (branch_bound (ih ha) (tree_partial n hb) (marked_control S z.1)
        (fun a b => A (consTrajectory (true,z.swap,b) a))
        (hA.comp (measurable_consTrajectory.comp
          ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk
            measurable_fst))))

theorem marked_bound (S : ClassicalSpineSource FixedCutProduct.halfType)
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    (∑' s : Shape, markedTerm S 0 s A) ≤ ∫⁻ v, A v ∂infiniteLaw 0 :=
  all_trees_bound _ _ (fun n =>
    marked_partial S n (θ := 0) ⟨le_rfl,by linarith [Real.pi_pos]⟩ A hA)

end WP.V5.Brownian.BC.P0AuthorRebase
