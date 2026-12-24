import Papers.WP.Proof.Topology.FiniteGraph.CWEdges
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

lemma isPathConnected_closedCell (n : ℕ) (e : cell (univ : Set X) n) :
    IsPathConnected (closedCell n e) := by
  exact ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
    ⟨0,by simp⟩).image' (RelCWComplex.continuousOn n e)

/-- A union of actual path components is closed by the CW weak topology.
The only local fact needed is path connectedness of each closed cell. -/
lemma isClosed_of_cellwise_dichotomy [T2Space X] (S : Set X)
    (hS : ∀ n (e : cell (univ : Set X) n), closedCell n e ⊆ S ∨ closedCell n e ⊆ Sᶜ) :
    IsClosed S := by
  apply (CWComplex.closed univ S (subset_univ _)).mpr
  intro n e
  rcases hS n e with h | h
  · rw [inter_eq_right.mpr h]
    exact isClosed_closedCell
  · have he : S ∩ closedCell n e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxS,hxC⟩
      exact h hxC hxS
    rw [he]
    exact isClosed_empty

lemma isClopen_pathComponent [T2Space X] (x : X) : IsClopen (pathComponent x) := by
  have hcell : ∀ n (e : cell (univ : Set X) n),
      closedCell n e ⊆ pathComponent x ∨ closedCell n e ⊆ (pathComponent x)ᶜ := by
    intro n e
    by_cases h : ∃ y ∈ closedCell n e, Joined x y
    · obtain ⟨y,hy,hxy⟩ := h
      left
      intro z hz
      exact hxy.trans ((isPathConnected_closedCell n e).mem_pathComponent hy hz)
    · right
      intro y hy hxy
      exact h ⟨y,hy,hxy⟩
  refine ⟨isClosed_of_cellwise_dichotomy _ hcell,?_⟩
  apply isClosed_compl_iff.mp
  apply isClosed_of_cellwise_dichotomy
  intro n e
  simpa only [compl_compl] using (hcell n e).symm

/-- Connectedness of the actual Hausdorff CW space supplies the paths; no
combinatorial connectedness or chosen path system is assumed. -/
theorem joined_of_cw_preconnected [T2Space X] [PreconnectedSpace X] (x y : X) : Joined x y := by
  have h : pathComponent x = univ := (isClopen_pathComponent x).eq_univ ⟨x,mem_pathComponent_self x⟩
  show y ∈ pathComponent x
  rw [h]
  trivial

end WP.Topology.FiniteGraphPI1
