import Papers.WP.Proof.Topology.FiniteGraph.CWHalfEdgeCover

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma armParameter_mem_Ioo_of_pos (side : Bool) (t : unitInterval) (ht : 0 < t) :
    armParameter side t ∈ Ioo (0:unitInterval) 1 := by
  have ht' : 0 < t.val := ht
  cases side
  · change 0 < t.val/2 ∧ t.val/2 < 1
    constructor <;> linarith [t.property.2]
  · change 0 < 1-t.val/2 ∧ 1-t.val/2 < 1
    constructor <;> linarith [t.property.2]

lemma armParameter_separates {b c : Bool} {s t : unitInterval} (hs : s < 1) (ht : t < 1)
    (he : armParameter b s = armParameter c t) : b = c ∧ s = t := by
  have hs' : s.val < 1 := hs
  have ht' : t.val < 1 := ht
  have he' := congrArg (fun u : unitInterval => u.val) he
  cases b <;> cases c
  · exact ⟨rfl,armParameter_injective false he⟩
  · dsimp [armParameter] at he'
    exfalso
    linarith
  · dsimp [armParameter] at he'
    exfalso
    linarith
  · exact ⟨rfl,armParameter_injective true he⟩

lemma armMap_eq_of_interior {e f : Edge (X := X)} {b c : Bool} {s t : unitInterval}
    (hs : s ∈ Ioo (0:unitInterval) 1) (ht : t ∈ Ioo (0:unitInterval) 1)
    (he : armMap e b s = armMap f c t) : e = f ∧ b = c ∧ s = t := by
  have hef : e = f := by
    by_contra hef
    have hd : Disjoint (openCell 1 e) (openCell 1 f) := disjoint_openCell_of_ne (by simpa using hef)
    exact disjoint_left.mp hd (armMap_mem_openCell_of_pos e b s hs.1)
      (he.symm ▸ armMap_mem_openCell_of_pos f c t ht.1)
  subst f
  have hp := edgePath_injOn_Ioo e (armParameter_mem_Ioo_of_pos b s hs.1)
    (armParameter_mem_Ioo_of_pos c t ht.1) he
  obtain ⟨hbc,hst⟩ := armParameter_separates hs.2 ht.2 hp
  exact ⟨rfl,hbc,hst⟩

abbrev Arm := Edge (X := X) × Bool

def openArm (a : Arm (X := X)) : Set X := armMap a.1 a.2 '' Ioo (0:unitInterval) 1

lemma openArms_pairwiseDisjoint : (univ : Set (Arm (X := X))).PairwiseDisjoint openArm := by
  intro a ha b hb hab
  apply disjoint_left.mpr
  rintro z ⟨s,hs,hsa⟩ ⟨t,ht,htb⟩
  obtain ⟨hef,hbc,_⟩ := armMap_eq_of_interior hs ht (hsa.trans htb.symm)
  exact hab (Prod.ext hef hbc)

lemma openArm_disjoint_vertices (a : Arm (X := X)) :
    Disjoint (openArm a) (Set.range (vertexPoint (X := X))) := by
  apply disjoint_left.mpr
  rintro z ⟨t,ht,rfl⟩ ⟨v,hv⟩
  have hz := armMap_mem_openCell_of_pos a.1 a.2 t ht.1
  exact vertexPoint_not_mem_openEdge v a.1 (hv.symm ▸ hz)

lemma openArm_disjoint_midpoints (a : Arm (X := X)) :
    Disjoint (openArm a) (Set.range (fun e : Edge (X := X) => edgePath e midpoint)) := by
  apply disjoint_left.mpr
  rintro z ⟨t,ht,rfl⟩ ⟨e,he⟩
  have hae : a.1 = e := by
    by_contra hne
    have hd : Disjoint (openCell 1 a.1) (openCell 1 e) := disjoint_openCell_of_ne (by simpa using hne)
    exact disjoint_left.mp hd (armMap_mem_openCell_of_pos a.1 a.2 t ht.1)
      (he ▸ midpoint_mem_openEdge e)
  have hpoint : armMap a.1 a.2 t = armMap a.1 a.2 1 := by
    rw [armMap_one]
    exact he.symm.trans (congrArg (fun e : Edge (X := X) => edgePath e midpoint) hae).symm
  have ht1 := armMap_injective a.1 a.2 hpoint
  exact (ne_of_lt ht.2) ht1

lemma armImage_eq_parts (a : Arm (X := X)) : armImage a.1 a.2 =
    {vertexPoint (armVertex a.1 a.2)} ∪ openArm a ∪ {edgePath a.1 midpoint} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    by_cases ht0 : t = 0
    · left
      left
      simp only [ht0,armMap_zero,mem_singleton_iff]
    · by_cases ht1 : t = 1
      · right
        simp only [ht1,armMap_one,mem_singleton_iff]
      · exact Or.inl (Or.inr ⟨t,⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
          lt_of_le_of_ne t.property.2 ht1⟩,rfl⟩)
  · rintro ((hz | hz) | hz)
    · exact ⟨0,(armMap_zero a.1 a.2).trans hz.symm⟩
    · exact image_subset_range _ _ hz
    · exact ⟨1,(armMap_one a.1 a.2).trans hz.symm⟩

end WP.Topology.FiniteGraphPI1
