import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedIndices
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.UniquePair
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.LeafEdges

/-! A literal original directed edge of the graft is an original patch
edge (ending at the first inserted node when appropriate) or an edge of
a single original branch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot ComponentPorts
open WP.V5.Brownian.BC.Geometry

/-- The original patch node is kept at its very address: a leaf becomes
the incoming node of the branch assigned to that particular slot. -/
def graftSkeletonNode (s : Shape) (t : LeafNodeIndex s → Shape) (v : NodeIndex s) :
    CubicIndex s ⊕ (Σ i : LeafNodeIndex s, NodeIndex (t i)) :=
  match nodePartition s v with
  | .inl c => .inl c
  | .inr i => .inr ⟨i,nodeRootIndex (t i)⟩

@[simp] theorem graftSkeletonNode_cubic (s : Shape) (t : LeafNodeIndex s → Shape)
    (i : CubicIndex s) :
    graftSkeletonNode s t (embedCubicNode s i) = .inl i := by
  unfold graftSkeletonNode
  rw [← nodePartition_cubic s i, (nodePartition s).apply_symm_apply]

@[simp] theorem graftSkeletonNode_leaf (s : Shape) (t : LeafNodeIndex s → Shape)
    (i : LeafNodeIndex s) :
    graftSkeletonNode s t (embedLeafNode s i) = .inr ⟨i,nodeRootIndex (t i)⟩ := by
  unfold graftSkeletonNode
  rw [← nodePartition_leaf s i, (nodePartition s).apply_symm_apply]

theorem graftSkeletonNode_address (s : Shape) (t : LeafNodeIndex s → Shape) (v : NodeIndex s) :
    nodeAddress (graftLeafShapes s t) ((graftNodeIndexEquiv s t).symm (graftSkeletonNode s t v)) =
      nodeAddress s v := by
  rw [graftNodeIndexEquiv_address, (graftNodeIndexEquiv s t).apply_symm_apply]
  obtain ⟨j,rfl⟩ := (nodePartition s).symm.surjective v
  rcases j with c | i
  · rw [nodePartition_cubic,graftSkeletonNode_cubic]
  · rw [nodePartition_leaf,graftSkeletonNode_leaf]
    simp only [nodeRoot_address,List.append_nil]

@[simp] theorem graftSkeletonNode_root (s : Shape) (t : LeafNodeIndex s → Shape) :
    (graftNodeIndexEquiv s t).symm (graftSkeletonNode s t (nodeRootIndex s)) =
      nodeRootIndex (graftLeafShapes s t) := by
  apply (nodeAddress_eq_nil_iff _ _).mp
  rw [graftSkeletonNode_address,nodeRoot_address]

private theorem cubic_directed_child (s : Shape) (v : CubicIndex s) (b : Bool) :
    ∃ w : NodeIndex s, nodeDirected s (embedCubicNode s v) (if b then 2 else 1) w 0 := by
  induction s with
  | nil => exact Empty.elim v
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · cases b
      · exact ⟨.inr (.inl (nodeRootIndex l)),(nodeDirected_root_left _ _ _ _ _ _).mpr
          ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨.inr (.inr (nodeRootIndex r)),(nodeDirected_root_right _ _ _ _ _ _).mpr
          ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨w,hw⟩ := hl v
      exact ⟨.inr (.inl w),(nodeDirected_left_left _ _ _ _ _ _).mpr hw⟩
    · obtain ⟨w,hw⟩ := hr v
      exact ⟨.inr (.inr w),(nodeDirected_right_right _ _ _ _ _ _).mpr hw⟩

theorem graft_of_skeleton_directed (s : Shape) (t : LeafNodeIndex s → Shape)
    (v w : NodeIndex s) (j k : Fin 3) (h : nodeDirected s v j w k) :
    nodeDirected (graftLeafShapes s t) ((graftNodeIndexEquiv s t).symm (graftSkeletonNode s t v)) j
      ((graftNodeIndexEquiv s t).symm (graftSkeletonNode s t w)) k := by
  obtain ⟨hk,b,hAddr,hj⟩ := h
  refine ⟨hk,b,?_,hj⟩
  simpa only [graftSkeletonNode_address] using hAddr

theorem graft_of_branch_directed (s : Shape) (t : LeafNodeIndex s → Shape)
    (i : LeafNodeIndex s) (v w : NodeIndex (t i)) (j k : Fin 3) (h : nodeDirected (t i) v j w k) :
    nodeDirected (graftLeafShapes s t) ((graftNodeIndexEquiv s t).symm (.inr ⟨i,v⟩)) j
      ((graftNodeIndexEquiv s t).symm (.inr ⟨i,w⟩)) k := by
  obtain ⟨hk,b,hAddr,hj⟩ := h
  refine ⟨hk,b,?_,hj⟩
  rw [graftNodeIndexEquiv_address, graftNodeIndexEquiv_address,
    (graftNodeIndexEquiv s t).apply_symm_apply, (graftNodeIndexEquiv s t).apply_symm_apply]
  change nodeAddress s (embedLeafNode s i) ++ nodeAddress (t i) w =
    (nodeAddress s (embedLeafNode s i) ++ nodeAddress (t i) v) ++ [b]
  rw [hAddr,List.append_assoc]

/-- Classification of every actual directed edge, above the implicit
incoming leaf. This also rules out edges between distinct children. -/
theorem graftNodeIndexEquiv_directed (s : Shape) (t : LeafNodeIndex s → Shape)
    (v w : CubicIndex s ⊕ (Σ i : LeafNodeIndex s, NodeIndex (t i))) (j k : Fin 3) :
    nodeDirected (graftLeafShapes s t) ((graftNodeIndexEquiv s t).symm v) j
      ((graftNodeIndexEquiv s t).symm w) k ↔
      (∃ (c : CubicIndex s) (z : NodeIndex s), v = .inl c ∧ w = graftSkeletonNode s t z ∧
        nodeDirected s (embedCubicNode s c) j z k) ∨
      (∃ (i : LeafNodeIndex s) (a b : NodeIndex (t i)), v = .inr ⟨i,a⟩ ∧ w = .inr ⟨i,b⟩ ∧
        nodeDirected (t i) a j b k) := by
  constructor
  · intro he
    have hParts := he
    obtain ⟨hk,b,_,hj⟩ := hParts
    subst k
    subst j
    rcases v with c | ⟨i,v⟩
    · obtain ⟨z,hz⟩ := cubic_directed_child s c b
      have hNew := graft_of_skeleton_directed s t _ _ _ _ hz
      rw [graftSkeletonNode_cubic] at hNew
      obtain ⟨hEq,_⟩ := nodeDirected_target_unique _ _ _ _ _ _ _ he hNew
      exact Or.inl ⟨c,z,rfl,(graftNodeIndexEquiv s t).symm.injective hEq,hz⟩
    · obtain ⟨u,rfl⟩ := (nodePartition (t i)).symm.surjective v
      rcases u with c | q
      · rw [nodePartition_cubic] at he ⊢
        obtain ⟨z,hz⟩ := cubic_directed_child (t i) c b
        have hNew := graft_of_branch_directed s t i _ _ _ _ hz
        obtain ⟨hEq,_⟩ := nodeDirected_target_unique _ _ _ _ _ _ _ he hNew
        exact Or.inr ⟨i,_,z,rfl,(graftNodeIndexEquiv s t).symm.injective hEq,hz⟩
      · rw [nodePartition_leaf] at he
        obtain ⟨q',hq'⟩ := graftNodeIndexEquiv_inserted_leaf s t i q
        rw [← hq', (graftNodeIndexEquiv s t).symm_apply_apply] at he
        exact (nodeDirected_from_leaf _ _ _ _ _ he).elim
  · rintro (⟨c,z,rfl,rfl,h⟩ | ⟨i,a,b,rfl,rfl,h⟩)
    · simpa only [graftSkeletonNode_cubic] using graft_of_skeleton_directed s t _ _ _ _ h
    · exact graft_of_branch_directed s t i a b j k h

end WP.V5.Brownian.BC.FiniteForestCoding
