import Papers.WP.Proof.Topology.FiniteGraph.CWSpokes
import Math.Topology.FiniteGraph.SubsetPathHomotopy
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

theorem contractible_openEdge
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (e : Edge (X := X)) :
    ContractibleSpace (openCell 1 e) := by
  let c := maximalCellChart 1 e (fun n hn => hhigh n (by omega))
  have hs : c.source = ball (0 : Fin 1 → ℝ) 1 := source_eq 1 e
  have ht : c.target = openCell 1 e := target_eq_openCell 1 e
  haveI : ContractibleSpace c.source := by
    rw [hs]
    exact (convex_ball (0 : Fin 1 → ℝ) 1).contractibleSpace ⟨0,by simp⟩
  rw [← ht]
  exact c.toHomeomorphSourceTarget.symm.contractibleSpace

lemma edge_subpath_range_subset_open (e : Edge (X := X)) (s t : unitInterval)
    (hs : s ∈ Ioo (0:unitInterval) 1) (ht : t ∈ Ioo (0:unitInterval) 1) :
    range ((edgePath e).subpath s t) ⊆ openCell 1 e := by
  rw [Path.range_subpath,← edgePath_image_Ioo]
  apply image_mono
  intro u hu
  rcases mem_uIcc.mp hu with ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩
  · exact ⟨hs.1.trans_le hlo,hhi.trans_lt ht.2⟩
  · exact ⟨ht.1.trans_le hlo,hhi.trans_lt hs.2⟩

lemma path_homotopic_edge_subpath
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (e : Edge (X := X))
    (s t : unitInterval) (hs : s ∈ Ioo (0:unitInterval) 1) (ht : t ∈ Ioo (0:unitInterval) 1)
    (γ : Path (edgePath e s) (edgePath e t)) (hγ : range γ ⊆ openCell 1 e) :
    γ.Homotopic ((edgePath e).subpath s t) := by
  letI := contractible_openEdge hhigh e
  exact SubsetPathHomotopy.homotopic_of_range_subset γ _ hγ
    (edge_subpath_range_subset_open e s t hs ht)

/-- The point's chosen half edge is the unique open edge containing that point. -/
lemma PointRoute.eq_arm_of_mem_openEdge {y : X} (r : PointRoute y)
    (e : Edge (X := X)) (hy : y ∈ openCell 1 e) :
    ∃ (b : Bool) (t : unitInterval) (ht : armMap e b t = y),
      r = .arm e b t ht ∧ 0 < t := by
  cases r with
  | vertex v hv => exact (vertexPoint_not_mem_openEdge v e (hv ▸ hy)).elim
  | arm f b t ht =>
    have hpos : 0 < t := by
      by_contra hn
      have hz : t = 0 := le_antisymm (not_lt.mp hn) t.property.1
      have hv : vertexPoint (armVertex f b) = y := by simpa only [hz,armMap_zero] using ht
      exact vertexPoint_not_mem_openEdge _ e (hv ▸ hy)
    have hf : f = e := by
      by_contra hn
      have hd : Disjoint (openCell 1 f) (openCell 1 e) :=
        disjoint_openCell_of_ne (by simpa using hn)
      exact disjoint_left.mp hd (ht ▸ armMap_mem_openCell_of_pos f b t hpos) hy
    subst f
    exact ⟨b,t,ht,rfl,hpos⟩

end WP.Topology.FiniteGraphPI1
