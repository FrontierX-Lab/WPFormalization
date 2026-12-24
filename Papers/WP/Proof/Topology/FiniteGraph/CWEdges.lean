import Mathlib.Topology.CWComplex.Classical.Graph
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Path
import Mathlib.Tactic

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Vertex := cell (univ : Set X) 0
abbrev Edge := cell (univ : Set X) 1

def vertexPoint (v : Vertex (X := X)) : X := map 0 v ![]

def edgeParameter (t : unitInterval) : Fin 1 → ℝ := fun _ => 2 * t.val - 1

lemma edgeParameter_mem_closedBall (t : unitInterval) :
    edgeParameter t ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall,dist_zero_right]
  change ‖fun _ : Fin 1 => 2 * t.val - 1‖ ≤ 1
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  change |2*t.val-1| ≤ 1
  exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

lemma continuous_edgeParameter : Continuous edgeParameter := by unfold edgeParameter; fun_prop

lemma range_edgeParameter : Set.range edgeParameter = closedBall (0 : Fin 1 → ℝ) 1 := by
  apply subset_antisymm
  · rintro z ⟨t,rfl⟩
    exact edgeParameter_mem_closedBall t
  · intro z hz
    have hz0 : |z 0| ≤ 1 := by
      have := norm_le_pi_norm z (0 : Fin 1)
      have hz' : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
      simpa only [Real.norm_eq_abs] using this.trans hz'
    have hb := abs_le.mp hz0
    refine ⟨⟨(z 0 + 1)/2,⟨by linarith,by linarith⟩⟩,?_⟩
    funext i
    fin_cases i
    dsimp [edgeParameter]
    ring

/-- The actual characteristic map of a one-cell traversed from -1 to +1.
The endpoints may coincide; no regular-cell or simple-graph assumption is made. -/
def edgePath (e : Edge (X := X)) : Path (map 1 e (-1)) (map 1 e 1) where
  toFun t := map 1 e (edgeParameter t)
  continuous_toFun := (RelCWComplex.continuousOn 1 e).comp_continuous
    continuous_edgeParameter edgeParameter_mem_closedBall
  source' := by
    change map 1 e (edgeParameter 0) = _
    congr 1
    funext i
    norm_num [edgeParameter]
  target' := by
    change map 1 e (edgeParameter 1) = _
    congr 1
    funext i
    norm_num [edgeParameter]

lemma edgePath_range (e : Edge (X := X)) : Set.range (edgePath e) = closedCell 1 e := by
  change Set.range (fun t => map 1 e (edgeParameter t)) = _
  rw [Set.range_comp',range_edgeParameter]
  rfl

lemma edge_endpoints_are_vertices (e : Edge (X := X)) :
    (∃ v : Vertex (X := X), vertexPoint v = map 1 e (-1)) ∧
    (∃ v : Vertex (X := X), vertexPoint v = map 1 e 1) := by
  obtain ⟨a,b,hab⟩ := CWComplex.exists_cellFrontier_one_eq e
  have hleft : map 1 e (-1) ∈ closedCell 0 a ∪ closedCell 0 b := by
    rw [← hab,cellFrontier_one_eq]
    exact mem_image_of_mem _ (by simp)
  have hright : map 1 e 1 ∈ closedCell 0 a ∪ closedCell 0 b := by
    rw [← hab,cellFrontier_one_eq]
    exact mem_image_of_mem _ (by simp)
  simp only [closedCell_zero_eq_singleton,mem_union,mem_singleton_iff] at hleft hright
  constructor
  · rcases hleft with h | h
    · exact ⟨a,h.symm⟩
    · exact ⟨b,h.symm⟩
  · rcases hright with h | h
    · exact ⟨a,h.symm⟩
    · exact ⟨b,h.symm⟩

end WP.Topology.FiniteGraphPI1
