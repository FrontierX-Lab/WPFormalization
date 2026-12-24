import Papers.WP.Proof.Topology.FiniteGraph.CWArmIntersections

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

def otherVertices (v : Vertex (X := X)) : Set X := vertexPoint '' {w | w ≠ v}
def midpoints : Set X := Set.range (fun e : Edge (X := X) => edgePath e midpoint)
def nonincidentArms (v : Vertex (X := X)) : Set X :=
  ⋃ a : {a : Arm (X := X) // armVertex a.1 a.2 ≠ v}, armImage a.val.1 a.val.2

def vertexStar (v : Vertex (X := X)) : Set X :=
  (otherVertices v ∪ midpoints ∪ nonincidentArms v)ᶜ

lemma vertexPoint_mem_star (v : Vertex (X := X)) : vertexPoint v ∈ vertexStar v := by
  rintro ((hother | hmid) | harm)
  · obtain ⟨w,hw,he⟩ := hother
    exact hw (vertexPoint_injective he)
  · obtain ⟨e,he⟩ := hmid
    exact vertexPoint_not_mem_openEdge v e (he ▸ midpoint_mem_openEdge e)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp harm
    obtain ⟨t,ht⟩ := ha
    exact a.property ((armMap_eq_vertexPoint a.val.1 a.val.2 t v).mp ht).2

lemma vertexPoint_mem_star_iff (v w : Vertex (X := X)) :
    vertexPoint w ∈ vertexStar v ↔ w = v := by
  constructor
  · intro hw
    by_contra h
    exact hw (Or.inl (Or.inl ⟨w,h,rfl⟩))
  · rintro rfl
    exact vertexPoint_mem_star _

lemma openArm_subset_star (a : Arm (X := X)) : openArm a ⊆ vertexStar (armVertex a.1 a.2) := by
  intro x hx
  rintro ((hother | hmid) | harm)
  · obtain ⟨v,hv,he⟩ := hother
    exact disjoint_left.mp (openArm_disjoint_vertices a) hx ⟨v,he⟩
  · exact disjoint_left.mp (openArm_disjoint_midpoints a) hx hmid
  · obtain ⟨b,hb⟩ := mem_iUnion.mp harm
    rw [armImage_eq_parts b.val] at hb
    rcases hb with (hb | hb) | hb
    · exact disjoint_left.mp (openArm_disjoint_vertices a) hx ⟨armVertex b.val.1 b.val.2,hb.symm⟩
    · have hne : a ≠ b.val := by
        intro he
        exact b.property (congrArg (fun a : Arm (X := X) => armVertex a.1 a.2) he.symm)
      exact disjoint_left.mp (openArms_pairwiseDisjoint (mem_univ a) (mem_univ b.val) hne) hx hb
    · exact disjoint_left.mp (openArm_disjoint_midpoints a) hx ⟨b.val.1,hb.symm⟩

/-- The open vertex star is exactly the common vertex and all incident open
half edges. This equality is derived on the original CW space. -/
theorem vertexStar_eq
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (v : Vertex (X := X)) :
    vertexStar v = {vertexPoint v} ∪
      ⋃ a : {a : Arm (X := X) // armVertex a.1 a.2 = v}, openArm a.val := by
  ext x
  constructor
  · intro hx
    obtain hvertex | ⟨e,b,t,ht⟩ := exists_vertex_or_halfEdge hhigh x
    · obtain ⟨w,hw⟩ := hvertex
      have hwv : w = v := (vertexPoint_mem_star_iff v w).mp (hw.symm ▸ hx)
      exact Or.inl (hw.symm.trans (congrArg vertexPoint hwv))
    · have hparts : x ∈ armImage e b := ⟨t,ht⟩
      rw [armImage_eq_parts (e,b)] at hparts
      rcases hparts with (hv | ha) | hm
      · have hwv : armVertex e b = v :=
          (vertexPoint_mem_star_iff v (armVertex e b)).mp (hv ▸ hx)
        exact Or.inl (hv.trans (congrArg vertexPoint hwv))
      · have hab : armVertex e b = v := by
          by_contra hne
          apply hx
          right
          exact mem_iUnion.mpr ⟨⟨(e,b),hne⟩,⟨t,ht⟩⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨(e,b),hab⟩,ha⟩)
      · exact (hx (Or.inl (Or.inr ⟨e,hm.symm⟩))).elim
  · rintro (hx | hx)
    · exact hx.symm ▸ vertexPoint_mem_star v
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      have h := openArm_subset_star a.val ha
      simpa only [a.property] using h

variable [CWComplex.Finite (univ : Set X)]

/-- The deletion defining each star is a finite union of compact half edges,
other vertices and edge midpoints; hence the star is genuinely open in X. -/
theorem isOpen_vertexStar (v : Vertex (X := X)) : IsOpen (vertexStar v) := by
  letI : _root_.Finite (Vertex (X := X)) := CWComplex.FiniteType.finite_cell 0
  letI : _root_.Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  change IsOpen (otherVertices v ∪ midpoints ∪ nonincidentArms v)ᶜ
  rw [isOpen_compl_iff]
  apply IsClosed.union
  · apply IsClosed.union
    · exact ((Set.toFinite {w : Vertex (X := X) | w ≠ v}).image vertexPoint).isClosed
    · exact (Set.finite_range (fun e : Edge (X := X) => edgePath e midpoint)).isClosed
  · exact isClosed_iUnion_of_finite (fun a => (armImage_isCompact a.val.1 a.val.2).isClosed)

end WP.Topology.FiniteGraphPI1
