import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeTerm

/-! Finite red trees exhausted by full binary subtrees of bounded depth. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

def nodeIncl : (Shape × Shape) ↪ Shape :=
  ⟨fun p => .node () p.1 p.2, by
    rintro ⟨l,r⟩ ⟨l',r'⟩ he
    simp only [BinaryTree.node.injEq, true_and] at he
    exact Prod.ext he.1 he.2⟩

def trees : ℕ → Finset Shape
  | 0 => ∅
  | n+1 => Finset.cons .nil (((trees n) ×ˢ (trees n)).map nodeIncl) (by
      simp [nodeIncl])

theorem sum_trees (n : ℕ) (f : Shape → ℝ≥0∞) :
    ∑ s ∈ trees (n + 1), f s =
      f .nil + ∑ p ∈ (trees n) ×ˢ (trees n), f (.node () p.1 p.2) := by
  rw [trees, Finset.sum_cons, Finset.sum_map]
  rfl

theorem trees_member (s : Shape) (n : ℕ) (h : s.numNodes < n) : s ∈ trees n := by
  induction s generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => rw [trees]; exact Finset.mem_cons_self _ _
  | node _ l r hl hr =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [BinaryTree.numNodes] at h
      rw [trees, Finset.mem_cons]
      exact Or.inr (Finset.mem_map.mpr ⟨⟨l,r⟩,Finset.mem_product.mpr
        ⟨hl n (by omega),hr n (by omega)⟩,rfl⟩)

theorem all_trees_bound (f : Shape → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ n, ∑ s ∈ trees n, f s ≤ b) : ∑' s, f s ≤ b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro t
  apply le_trans _ (h (t.sup BinaryTree.numNodes + 1))
  apply Finset.sum_le_sum_of_subset
  intro s hs
  exact trees_member s _ (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) hs))

end WP.V5.Brownian.BC.P0AuthorRebase
