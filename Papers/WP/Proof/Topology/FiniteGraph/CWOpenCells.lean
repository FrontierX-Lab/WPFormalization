import Papers.WP.Proof.Topology.FiniteGraph.CWEdges
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma disjoint_closedCell_openCell_of_le_ne {m n : ℕ}
    (f : cell (univ : Set X) m) (e : cell (univ : Set X) n) (hmn : m ≤ n)
    (hne : (⟨m,f⟩ : Σ k,cell (univ : Set X) k) ≠ ⟨n,e⟩) :
    Disjoint (closedCell m f) (openCell n e) := by
  rw [← cellFrontier_union_openCell_eq_closedCell]
  apply disjoint_union_left.mpr
  refine ⟨?_,disjoint_openCell_of_ne hne⟩
  exact (disjoint_skeletonLT_openCell (by exact_mod_cast hmn)).mono_left
    (cellFrontier_subset_skeletonLT m f)

lemma compl_openCell_inter_closedCell (n : ℕ) (e : cell (univ : Set X) n) :
    (openCell n e)ᶜ ∩ closedCell n e = cellFrontier n e := by
  have hd : Disjoint (cellFrontier n e) (openCell n e) :=
    (disjoint_skeletonLT_openCell (n := (n:ℕ∞)) (m := n) (by rfl)).mono_left
      (cellFrontier_subset_skeletonLT n e)
  have hs : cellFrontier n e ⊆ (openCell n e)ᶜ := disjoint_left.mp hd
  rw [← cellFrontier_union_openCell_eq_closedCell,inter_union_distrib_left,
    inter_eq_right.mpr hs,compl_inter_self,union_empty]

/-- A maximal-dimensional open cell of an actual Hausdorff CW complex is open
in the ambient space when that complex is all of the space. -/
theorem isOpen_maximal_openCell (n : ℕ) (e : cell (univ : Set X) n)
    (hhigh : ∀ m : ℕ, n < m → IsEmpty (cell (univ : Set X) m)) : IsOpen (openCell n e) := by
  apply isClosed_compl_iff.mp
  apply (CWComplex.closed univ _ (subset_univ _)).mpr
  intro m f
  have hmn : m ≤ n := by
    by_contra h
    exact (hhigh m (by omega)).false f
  by_cases hm : m = n
  · subst m
    by_cases hf : f = e
    · subst f
      rw [compl_openCell_inter_closedCell]
      exact isClosed_cellFrontier
    · have hd := disjoint_closedCell_openCell_of_le_ne f e le_rfl (by simpa using hf)
      have hs : closedCell n f ⊆ (openCell n e)ᶜ := disjoint_left.mp hd
      rw [inter_eq_right.mpr hs]
      exact isClosed_closedCell
  · have hd := disjoint_closedCell_openCell_of_le_ne f e hmn (by
      intro he
      exact hm (congrArg Sigma.fst he))
    have hs : closedCell m f ⊆ (openCell n e)ᶜ := disjoint_left.mp hd
    rw [inter_eq_right.mpr hs]
    exact isClosed_closedCell

lemma target_eq_openCell (n : ℕ) (e : cell (univ : Set X) n) :
    (map n e).target = openCell n e := by
  rw [← (map n e).image_source_eq_target,source_eq]
  rfl

/-- The actual characteristic map yields the expected local coordinate chart
on a maximal cell, including its genuine inverse. -/
def maximalCellChart (n : ℕ) (e : cell (univ : Set X) n)
    (hhigh : ∀ m : ℕ, n < m → IsEmpty (cell (univ : Set X) m)) :
    OpenPartialHomeomorph (Fin n → ℝ) X where
  toPartialEquiv := map n e
  open_source := by rw [source_eq]; exact isOpen_ball
  open_target := by rw [target_eq_openCell]; exact isOpen_maximal_openCell n e hhigh
  continuousOn_toFun := by
    rw [source_eq]
    exact (RelCWComplex.continuousOn n e).mono ball_subset_closedBall
  continuousOn_invFun := RelCWComplex.continuousOn_symm n e

end WP.Topology.FiniteGraphPI1
