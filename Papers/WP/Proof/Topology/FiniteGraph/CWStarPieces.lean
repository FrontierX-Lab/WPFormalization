import Papers.WP.Proof.Topology.FiniteGraph.CWVertexStars

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma armMap_mem_own_star_iff (a : Arm (X := X)) (t : unitInterval) :
    armMap a.1 a.2 t ∈ vertexStar (armVertex a.1 a.2) ↔ t < 1 := by
  constructor
  · intro ht
    apply lt_of_le_of_ne (show t ≤ 1 from t.property.2)
    intro he
    rw [he,armMap_one] at ht
    exact ht (Or.inl (Or.inr ⟨a.1,rfl⟩))
  · intro ht
    by_cases ht0 : t = 0
    · rw [ht0,armMap_zero]
      exact vertexPoint_mem_star _
    · exact openArm_subset_star a ⟨t,⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),ht⟩,rfl⟩

lemma armImages_inter_in_star {a b : Arm (X := X)} {v : Vertex (X := X)}
    (ha : armVertex a.1 a.2 = v) (hb : armVertex b.1 b.2 = v) (hne : a ≠ b)
    {x : X} (hx : x ∈ vertexStar v) (hxa : x ∈ armImage a.1 a.2)
    (hxb : x ∈ armImage b.1 b.2) : x = vertexPoint v := by
  rw [armImage_eq_parts] at hxa hxb
  rcases hxa with (hxa | hxa) | hxa
  · exact hxa.trans (congrArg vertexPoint ha)
  · rcases hxb with (hxb | hxb) | hxb
    · exact hxb.trans (congrArg vertexPoint hb)
    · exact (disjoint_left.mp (openArms_pairwiseDisjoint (mem_univ a) (mem_univ b) hne) hxa hxb).elim
    · exact (hx (Or.inl (Or.inr ⟨b.1,hxb.symm⟩))).elim
  · exact (hx (Or.inl (Or.inr ⟨a.1,hxa.symm⟩))).elim

abbrev IncidentArm (v : Vertex (X := X)) := {a : Arm (X := X) // armVertex a.1 a.2 = v}

def starPiece (v : Vertex (X := X)) : Option (IncidentArm v) → Set (unitInterval × vertexStar v)
  | none => {p | p.2.val = vertexPoint v}
  | some a => {p | p.2.val ∈ armImage a.val.1 a.val.2}

lemma starPiece_isClosed (v : Vertex (X := X)) (i : Option (IncidentArm v)) : IsClosed (starPiece v i) := by
  cases i with
  | none =>
    exact isClosed_singleton.preimage (show Continuous (fun p : unitInterval × vertexStar v => p.2.val)
      from continuous_subtype_val.comp continuous_snd)
  | some a =>
    exact (armImage_isCompact a.val.1 a.val.2).isClosed.preimage
      (show Continuous (fun p : unitInterval × vertexStar v => p.2.val)
        from continuous_subtype_val.comp continuous_snd)

lemma starPieces_cover
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (v : Vertex (X := X)) :
    ⋃ i : Option (IncidentArm v), starPiece v i = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  have hp := (Set.ext_iff.mp (vertexStar_eq hhigh v) p.2.val).mp p.2.property
  rcases hp with hp | hp
  · exact ⟨none,hp⟩
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    exact ⟨some a,image_subset_range _ _ ha⟩

lemma starPieces_intersection {v : Vertex (X := X)} {i j : Option (IncidentArm v)}
    (hne : i ≠ j) {p : unitInterval × vertexStar v}
    (hi : p ∈ starPiece v i) (hj : p ∈ starPiece v j) : p.2.val = vertexPoint v := by
  cases i with
  | none => exact hi
  | some a =>
    cases j with
    | none => exact hj
    | some b =>
      apply armImages_inter_in_star a.property b.property _ p.2.property hi hj
      intro he
      exact hne (congrArg some (Subtype.ext he))

end WP.Topology.FiniteGraphPI1
