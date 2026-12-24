import Papers.WP.Proof.Topology.FiniteGraph.CWHalfEdges

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma vertexPoint_injective : Function.Injective (vertexPoint (X := X)) :=
  RelCWComplex.injective_map_zero univ

lemma vertexPoint_not_mem_openEdge (v : Vertex (X := X)) (e : Edge (X := X)) :
    vertexPoint v ∉ openCell 1 e := by
  have hv : vertexPoint v ∈ openCell 0 v := by
    rw [openCell_zero_eq_singleton]
    rfl
  have hd : Disjoint (openCell 0 v) (openCell 1 e) := disjoint_openCell_of_ne (by
    intro he
    have h01 : (0:ℕ) = 1 := congrArg Sigma.fst he
    omega)
  exact fun he => disjoint_left.mp hd hv he

lemma midpoint_mem_openEdge (e : Edge (X := X)) : edgePath e midpoint ∈ openCell 1 e := by
  rw [← edgePath_image_Ioo]
  apply mem_image_of_mem
  change (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 1
  norm_num

lemma midpoint_injective : Function.Injective (fun e : Edge (X := X) => edgePath e midpoint) := by
  intro e f he
  change edgePath e midpoint = edgePath f midpoint at he
  by_contra hef
  have hd : Disjoint (openCell 1 e) (openCell 1 f) := disjoint_openCell_of_ne (by simpa using hef)
  exact disjoint_left.mp hd (midpoint_mem_openEdge e) (he.symm ▸ midpoint_mem_openEdge f)

lemma armMap_eq_vertexPoint (e : Edge (X := X)) (side : Bool) (t : unitInterval)
    (v : Vertex (X := X)) :
    armMap e side t = vertexPoint v ↔ t = 0 ∧ armVertex e side = v := by
  constructor
  · intro he
    have ht : t = 0 := by
      by_contra ht
      have htp : 0 < t := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      exact vertexPoint_not_mem_openEdge v e (he ▸ armMap_mem_openCell_of_pos e side t htp)
    refine ⟨ht,?_⟩
    rw [ht,armMap_zero] at he
    exact vertexPoint_injective he
  · rintro ⟨rfl,hv⟩
    rw [armMap_zero,hv]

lemma armImages_union (e : Edge (X := X)) : armImage e false ∪ armImage e true = closedCell 1 e := by
  apply subset_antisymm
  · rintro z (hz | hz) <;> obtain ⟨t,rfl⟩ := hz
    · rw [← edgePath_range]
      exact ⟨armParameter false t,rfl⟩
    · rw [← edgePath_range]
      exact ⟨armParameter true t,rfl⟩
  · intro z hz
    rw [← edgePath_range] at hz
    obtain ⟨t,rfl⟩ := hz
    by_cases ht : t.val ≤ 1/2
    · left
      let s : unitInterval := ⟨2*t.val,⟨by linarith [t.property.1],by linarith⟩⟩
      refine ⟨s,?_⟩
      change edgePath e (armParameter false s) = edgePath e t
      congr 1
      apply Subtype.ext
      dsimp [armParameter,s]
      ring
    · right
      let s : unitInterval := ⟨2-2*t.val,⟨by linarith [t.property.2],by linarith⟩⟩
      refine ⟨s,?_⟩
      change edgePath e (armParameter true s) = edgePath e t
      congr 1
      apply Subtype.ext
      dsimp [armParameter,s]
      ring

/-- Every point of the original one-dimensional CW space is an actual vertex
or lies on one of its characteristic half edges. -/
theorem exists_vertex_or_halfEdge
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X) :
    (∃ v : Vertex (X := X), vertexPoint v = x) ∨
      ∃ (e : Edge (X := X)) (side : Bool) (t : unitInterval), armMap e side t = x := by
  have hx : x ∈ ⋃ (n : ℕ) (e : cell (univ : Set X) n), closedCell n e := by
    rw [CWComplex.union]
    trivial
  obtain ⟨n,e,he⟩ := by simpa only [mem_iUnion] using hx
  rcases n with _ | _ | n
  · left
    rw [closedCell_zero_eq_singleton] at he
    exact ⟨e,he.symm⟩
  · right
    rw [← armImages_union] at he
    rcases he with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨e,false,t,ht⟩
    · exact ⟨e,true,t,ht⟩
  · exact ((hhigh (n+2) (by omega)).false e).elim

end WP.Topology.FiniteGraphPI1
