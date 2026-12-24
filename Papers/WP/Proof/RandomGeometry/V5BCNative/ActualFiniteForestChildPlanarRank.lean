import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestChildRootRanks

/-! Local planar rank is attached to the original nonroot red vertex and
is unchanged by a cyclic change of the surrounding patch chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal NativeTVApplication
open WP.V5.Brownian.BC.Geometry FiniteForestGeometry

private def actualPlanarLeaf (t : FiniteTree) (i : LeafNodeIndex t.1) :
    ActualNonrootRedLeaf t :=
  ⟨realNodeVertexEquiv t (embedLeafNode t.1 i), by
    change IsLeaf (.inl t) (vertexIndexEquiv t (.inr (embedLeafNode t.1 i)))
    have h : vertexPartitionEquiv t.1 (.inr (.inr i)) =
        Sum.inr (embedLeafNode t.1 i) := vertexPartition_leaf t.1 (.inr i)
    rw [← h]
    exact actual_vertexAngles_leaf t (.inr i)⟩

/-- A local planar index identifies the actual red vertex reached at
that position in the retained original child. -/
def actualChildPlanarLeafEquiv (t : FiniteTree) :
    LeafNodeIndex t.1 ≃ ActualNonrootRedLeaf t :=
  Equiv.ofBijective (actualPlanarLeaf t) (by
    constructor
    · intro a b h
      have hv := (realNodeVertexEquiv t).injective (congrArg Subtype.val h)
      apply Sum.inr.inj
      apply (nodePartition t.1).symm.injective
      simpa only [nodePartition_leaf] using hv
    · intro v
      obtain ⟨i, hi⟩ := finite_leaf_index t v.val.val v.property
      rw [← vertexPartition_leaf] at hi
      rcases i with i | i
      · exact (v.val.property (congrArg Subtype.val hi).symm).elim
      · refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
        change vertexIndexEquiv t (.inr (embedLeafNode t.1 i)) = v.val.val
        exact (congrArg (vertexIndexEquiv t) (vertexPartition_leaf t.1 (.inr i))).symm.trans hi)

/-- The local rank preserves the original physical child vertex. -/
theorem actualChildPlanarLeafEquiv_vertex (t : FiniteTree) (i : LeafNodeIndex t.1) :
    (actualChildPlanarLeafEquiv t i).val = realNodeVertexEquiv t (embedLeafNode t.1 i) :=
  rfl

private theorem castEmbedChildLeaf {A B : FiniteTree} (h : A = B) (i : LeafNodeIndex A.1) :
    cast (congrArg (fun t : FiniteTree => NodeIndex t.1) h) (embedLeafNode A.1 i) =
      embedLeafNode B.1 (cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h) i) := by
  subst B
  rfl

set_option maxHeartbeats 900000 in
-- The rank equality is elaborated in the dependent incoming-slot leaf fibre.
set_option maxRecDepth 2500 in
/-- When the chosen actual child occupies the incoming patch slot, its
local planar leaf rank is the global physical rank used for rerooting. -/
theorem forestIncomingChildPlanarRank (d : FiniteForestSeed) (hBlack : ¬ RootPortRed d.1)
    (i : LeafNodeIndex (forestUpTree d).1) :
    let p : BlackPort d.1 := ⟨.inl (),hBlack⟩
    let h : forestUpTree d = d.2.2 p := forestSlotTree_black d (.inl ()) hBlack
    let j := cast (congrArg (fun t : FiniteTree => LeafNodeIndex t.1) h) i
    (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) j)).val.val =
      (leafNodeOrder (forestUpTree d).1 i).val := by
  intro p h j
  let U := forestUpTree d
  let D := forestDownTree d
  let T := fullForestTree d
  let l := swingBoundaryEquiv U.1 D.1 (.inl i)
  let k := leafOrder T.1 l
  let v := actualChildPlanarLeafEquiv (d.2.2 p) j
  let k' := (forestChildPhysicalRankEquiv d p v).val
  have hAt : (forestPhysicalLeafAtRank d k).val =
      forestHalfVertexEquiv d (.inl (embedLeafNode U.1 i)) := by
    let V := vertexIndexEquiv T
    let e := swingNodeEquiv U.1 D.1
    change forestHalfVertexEquiv d
      (e.symm (V.symm (V (vertexPartitionEquiv T.1 (.inr ((leafOrder T.1).symm k)))))) = _
    rw [V.symm_apply_apply, show (leafOrder T.1).symm k = l from
      (leafOrder T.1).symm_apply_apply l]
    have hIndex := swingNode_leaf U.1 D.1 (.inl i)
    change e (.inl (embedLeafNode U.1 i)) = vertexPartitionEquiv T.1 (.inr l) at hIndex
    rw [← hIndex, e.symm_apply_apply]
  have hChild : (forestPhysicalLeafAtRank d k).val = .inr ⟨p,v.val⟩ := by
    let a := embedLeafNode U.1 i
    have hTag := forestHalfVertexEquiv_slot d (.inl ()) a
    have hVertex := forestGraftTagVertex_black d (.inl ()) hBlack a
    have hIndex := castEmbedChildLeaf h i
    let attach (u : NodeIndex (d.2.2 p).1) : GraftVertex (finiteGraftedData d) :=
      .inr ⟨p,realNodeVertexEquiv (d.2.2 p) u⟩
    exact hAt.trans (hTag.trans (hVertex.trans (congrArg attach hIndex)))
  have hk : k' = k := by
    apply (forestPhysicalLeafEquiv d).injective
    exact Subtype.ext ((forestChildPhysicalRankEquiv_vertex d p v).trans hChild.symm)
  change k'.val = _
  rw [hk]
  exact swingBoundary_rank U.1 D.1 (.inl i)

end WP.V5.Brownian.BC.FiniteForestCoding
