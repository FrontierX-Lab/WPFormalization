import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedPhysicalPairing

/-! The exact original incoming pair and every retained or inserted
pair are transported by the original finite swing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

abbrev ForestHalfIndex (d : FiniteForestSeed) :=
  NodeIndex (forestUpTree d).1 ⊕ NodeIndex (forestDownTree d).1

def forestHalfVertexEquiv (d : FiniteForestSeed) :
    ForestHalfIndex d ≃ GraftVertex (finiteGraftedData d) :=
  (forestRootTagEquiv d).trans (forestGraftTagEquiv d)

def forestPatchHalfIndex (d : FiniteForestSeed) : VertexIndex d.1.shape → ForestHalfIndex d
  | .inl _ => .inl (nodeRootIndex (forestUpTree d).1)
  | .inr z => .inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm
        (graftSkeletonNode d.1.shape (fun i => (forestDownTrees d i).1) z))

def forestSlotHalfIndex (d : FiniteForestSeed) (i : LeafIndex d.1.shape) :
    NodeIndex (forestSlotTree d i).1 → ForestHalfIndex d :=
  match i with
  | .inl () => fun v => .inl v
  | .inr i => fun v => .inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm
      (.inr ⟨i,v⟩))

theorem forestHalfVertexEquiv_patch (d : FiniteForestSeed) (v : VertexIndex d.1.shape) :
    forestHalfVertexEquiv d (forestPatchHalfIndex d v) = forestLiftPatchVertex d v := by
  cases v with
  | inl u =>
    cases u
    change forestGraftTagVertex d (.inr ⟨.inl (),_⟩) =
      forestGraftTagVertex d (forestPatchTag d (embedLeaf d.1.shape (.inl ())))
    rw [forestPatchTag_leaf]
    rfl
  | inr z =>
    let t (i : LeafNodeIndex d.1.shape) := (forestDownTrees d i).1
    obtain ⟨q,rfl⟩ := (nodePartition d.1.shape).symm.surjective z
    cases q with
    | inl c =>
      rw [nodePartition_cubic]
      change forestGraftTagVertex d
        ((forestRootTagEquiv d) (.inr ((graftNodeIndexEquiv d.1.shape t).symm
          (graftSkeletonNode d.1.shape t (embedCubicNode d.1.shape c))))) =
        forestGraftTagVertex d (forestPatchTag d (embedCubic d.1.shape c))
      rw [graftSkeletonNode_cubic,forestPatchTag_cubic]
      have he := forestRootTagEquiv_cubic d c
      exact congrArg (forestGraftTagVertex d) he
    | inr i =>
      rw [nodePartition_leaf]
      change forestGraftTagVertex d
        ((forestRootTagEquiv d) (.inr ((graftNodeIndexEquiv d.1.shape t).symm
          (graftSkeletonNode d.1.shape t (embedLeafNode d.1.shape i))))) =
        forestGraftTagVertex d (forestPatchTag d (embedLeaf d.1.shape (.inr i)))
      rw [graftSkeletonNode_leaf,forestPatchTag_leaf]
      have he := forestRootTagEquiv_child d i (nodeRootIndex (t i))
      exact congrArg (forestGraftTagVertex d) he

theorem forestHalfVertexEquiv_slot (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (v : NodeIndex (forestSlotTree d i).1) :
    forestHalfVertexEquiv d (forestSlotHalfIndex d i v) =
      forestGraftTagVertex d (.inr ⟨i,v⟩) := by
  cases i with
  | inl u => cases u; rfl
  | inr i =>
    change forestGraftTagVertex d (forestRootTagEquiv d
      (.inr ((graftNodeIndexEquiv d.1.shape (fun i => (forestDownTrees d i).1)).symm
        (.inr ⟨i,v⟩)))) = _
    rw [forestRootTagEquiv_child]

private theorem forestPatchHalfIndex_pair (d : FiniteForestSeed)
    (v w : VertexIndex d.1.shape) (j k : Fin 3) (h : indexedPaired d.1.shape v j w k) :
    gluedPaired (forestUpTree d).1 (forestDownTree d).1 (forestPatchHalfIndex d v) j
      (forestPatchHalfIndex d w) k := by
  let s := d.1.shape
  let t (i : LeafNodeIndex s) := (forestDownTrees d i).1
  let E := graftNodeIndexEquiv s t
  cases v with
  | inl u =>
    cases w with
    | inl z => exact (indexedPaired_incoming_incoming _ _ _ _ _ h).elim
    | inr w =>
      obtain ⟨rfl,rfl,rfl⟩ := (indexedPaired_incoming _ _ _ _ _).mp h
      change nodeRootIndex (forestUpTree d).1 = nodeRootIndex (forestUpTree d).1 ∧
        E.symm (graftSkeletonNode s t (nodeRootIndex s)) = nodeRootIndex (forestDownTree d).1 ∧ _
      exact ⟨rfl,graftSkeletonNode_root s t,rfl,rfl⟩
  | inr v =>
    cases w with
    | inl u =>
      obtain ⟨rfl,rfl,rfl⟩ := (indexedPaired_incoming _ _ _ _ _).mp h.symm
      change E.symm (graftSkeletonNode s t (nodeRootIndex s)) = nodeRootIndex (forestDownTree d).1 ∧ _
      exact ⟨graftSkeletonNode_root s t,rfl,rfl,rfl⟩
    | inr w =>
      change nodePaired (forestDownTree d).1 (E.symm (graftSkeletonNode s t v)) j
        (E.symm (graftSkeletonNode s t w)) k
      rcases (indexedPaired_nodes _ _ _ _ _).mp h with hd | hd
      · exact Or.inl (graft_of_skeleton_directed s t _ _ _ _ hd)
      · exact Or.inr (graft_of_skeleton_directed s t _ _ _ _ hd)

private theorem forestSlotHalfIndex_pair (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (v w : NodeIndex (forestSlotTree d i).1) (j k : Fin 3)
    (h : nodePaired (forestSlotTree d i).1 v j w k) :
    gluedPaired (forestUpTree d).1 (forestDownTree d).1 (forestSlotHalfIndex d i v) j
      (forestSlotHalfIndex d i w) k := by
  cases i with
  | inl u => cases u; exact h
  | inr i =>
    rcases h with h | h
    · exact Or.inl (graft_of_branch_directed d.1.shape _ i _ _ _ _ h)
    · exact Or.inr (graft_of_branch_directed d.1.shape _ i _ _ _ _ h)

private theorem explicitForestPaired_symm (d : FiniteForestSeed)
    (v w : GraftVertex (finiteGraftedData d)) (j k : Fin 3)
    (h : explicitForestPaired d v j w k) : explicitForestPaired d w k v j := by
  rcases h with ⟨a,b,hv,hw,hp⟩ | ⟨i,a,b,hv,hw,hp⟩
  · exact Or.inl ⟨b,a,hw,hv,hp.symm⟩
  · exact Or.inr ⟨i,b,a,hw,hv,hp.symm⟩

private theorem explicitForestPaired_of_lower_directed (d : FiniteForestSeed)
    (v w : NodeIndex (forestDownTree d).1) (j k : Fin 3)
    (h : nodeDirected (forestDownTree d).1 v j w k) :
    explicitForestPaired d (forestHalfVertexEquiv d (.inr v)) j (forestHalfVertexEquiv d (.inr w)) k := by
  let s := d.1.shape
  let t (i : LeafNodeIndex s) := (forestDownTrees d i).1
  let E := graftNodeIndexEquiv s t
  obtain ⟨v,rfl⟩ := E.symm.surjective v
  obtain ⟨w,rfl⟩ := E.symm.surjective w
  rcases (graftNodeIndexEquiv_directed s t v w j k).mp h with
      ⟨c,z,rfl,rfl,hd⟩ | ⟨i,a,b,rfl,rfl,hd⟩
  · have hcv : .inr (E.symm (.inl c)) = forestPatchHalfIndex d (.inr (embedCubicNode s c)) := by
      change _ = Sum.inr (E.symm (graftSkeletonNode s t (embedCubicNode s c)))
      rw [graftSkeletonNode_cubic]
    rw [hcv]
    exact Or.inl ⟨.inr (embedCubicNode s c),.inr z,
      forestHalfVertexEquiv_patch d (.inr (embedCubicNode s c)),
      forestHalfVertexEquiv_patch d (.inr z),Or.inl ((indexedDirected_nodes _ _ _ _ _).mpr hd)⟩
  · exact Or.inr ⟨.inr i,a,b,forestHalfVertexEquiv_slot d (.inr i) a,
      forestHalfVertexEquiv_slot d (.inr i) b,Or.inl hd⟩

theorem gluedPaired_iff_explicitForestPaired (d : FiniteForestSeed)
    (v w : ForestHalfIndex d) (j k : Fin 3) :
    gluedPaired (forestUpTree d).1 (forestDownTree d).1 v j w k ↔
      explicitForestPaired d (forestHalfVertexEquiv d v) j (forestHalfVertexEquiv d w) k := by
  constructor
  · intro h
    cases v with
    | inl v =>
      cases w with
      | inl w =>
        exact Or.inr ⟨.inl (),v,w,forestHalfVertexEquiv_slot d (.inl ()) _,
          forestHalfVertexEquiv_slot d (.inl ()) _,h⟩
      | inr w =>
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        have he : forestPatchHalfIndex d (.inr (nodeRootIndex d.1.shape)) =
            .inr (nodeRootIndex (forestDownTree d).1) := by
          change Sum.inr ((graftNodeIndexEquiv _ _).symm (graftSkeletonNode _ _ (nodeRootIndex _))) = _
          rw [graftSkeletonNode_root]
          rfl
        refine Or.inl ⟨.inl (),.inr (nodeRootIndex d.1.shape),forestHalfVertexEquiv_patch d (.inl ()),?_,?_⟩
        · rw [← he,forestHalfVertexEquiv_patch]
        · exact (indexedPaired_incoming _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
    | inr v =>
      cases w with
      | inl w =>
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        have he : forestPatchHalfIndex d (.inr (nodeRootIndex d.1.shape)) =
            .inr (nodeRootIndex (forestDownTree d).1) := by
          change Sum.inr ((graftNodeIndexEquiv _ _).symm (graftSkeletonNode _ _ (nodeRootIndex _))) = _
          rw [graftSkeletonNode_root]
          rfl
        refine Or.inl ⟨.inr (nodeRootIndex d.1.shape),.inl (),?_,forestHalfVertexEquiv_patch d (.inl ()),?_⟩
        · rw [← he,forestHalfVertexEquiv_patch]
        · exact ((indexedPaired_incoming _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩).symm
      | inr w =>
        rcases h with h | h
        · exact explicitForestPaired_of_lower_directed d v w j k h
        · exact explicitForestPaired_symm d _ _ _ _ (explicitForestPaired_of_lower_directed d w v k j h)
  · rintro (⟨a,b,hv,hw,h⟩ | ⟨i,a,b,hv,hw,h⟩)
    · rw [←forestHalfVertexEquiv_patch] at hv hw
      rw [(forestHalfVertexEquiv d).injective hv,(forestHalfVertexEquiv d).injective hw]
      exact forestPatchHalfIndex_pair d a b j k h
    · rw [←forestHalfVertexEquiv_slot] at hv hw
      rw [(forestHalfVertexEquiv d).injective hv,(forestHalfVertexEquiv d).injective hw]
      exact forestSlotHalfIndex_pair d i a b j k h

end WP.V5.Brownian.BC.FiniteForestCoding
