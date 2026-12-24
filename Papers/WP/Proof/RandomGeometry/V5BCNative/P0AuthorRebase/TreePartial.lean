import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteSplit

/-! Actual tree terms are dominated at every finite depth by the critical law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem tree_partial (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    TestBound n (treeTerm θ) (finiteLaw θ) := by
  induction n generalizing θ with
  | zero =>
    intro A _
    simp [trees]
  | succ n ih =>
    intro A hA
    rw [sum_trees,treeTerm_nil hθ A hA]
    refine le_trans (add_le_add le_rfl ?_) (finite_split hθ A hA)
    refine sector_bound_sum n (fun l r => treeTerm θ (.node () l r) A)
      (fun l r z => treeTerm z.1 l (fun a => treeTerm z.2 r (fun b => A (joinTrees z a b))))
      _ (fun l r => (treeTerm_node hθ l r A hA).le) ?_
    intro z hz
    have : SFinite (finiteLaw z.2) := by unfold finiteLaw; infer_instance
    obtain ⟨ha,hb⟩ := sector_coords hz
    exact branch_bound (ih ha) (ih hb) (tree_control z.1)
      (fun a b => A (joinTrees z a b))
      (hA.comp (measurable_joinTrees.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))

end WP.V5.Brownian.BC.P0AuthorRebase
