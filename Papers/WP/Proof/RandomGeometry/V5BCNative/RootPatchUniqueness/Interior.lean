import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPatchUniqueness.Observations
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.IndexedEdges
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0RootProposal.Representation

/-! Actual root-patch support requires no choice of a surviving child or
forest law. Only the SAME whole component, addresses, angles and gauge occur. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPatchUniqueness
open Common VertexRoot CyclicReroot P0RootProposal
open WP.V5.Brownian.BC.Geometry

def finitePatchCode (d : RootBlobSeed) : Code := .inl ⟨d.1.shape,d.2⟩
def finitePatchInterior (d : RootBlobSeed) (i : InteriorIndex d.1) : Vertex (finitePatchCode d) :=
  interiorGeometricVertex d.1 d.2 i

/-- Literal component support, with no child data or desired law premise. -/
def ActualRootPatch (w : Spine 0) (d : RootBlobSeed) : Prop :=
  RootPortRed d.1 ∧
  (∀ v : Vertex (.inr w),
    blobProjection (.inr w) v=blobProjection _ (rootVertex _) ↔
      ∃ i : InteriorIndex d.1,v.val=(finitePatchInterior d i).val) ∧
  (∀ i : InteriorIndex d.1,∃ v : Vertex (.inr w),
    v.val=(finitePatchInterior d i).val ∧
    vertexAngles (.inr w) v=vertexAngles (finitePatchCode d) (finitePatchInterior d i) ∧
    incomingLabel (.inr w) v=incomingLabel (finitePatchCode d) (finitePatchInterior d i))

def rootBlobSeed (d : RootInfiniteSeed) : RootBlobSeed := ⟨d.1,d.2.1⟩

theorem rootRepresents_actualRootPatch (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) : ActualRootPatch w (rootBlobSeed d) :=
  ⟨hd.1,hd.2.2.1,hd.2.2.2.1⟩

theorem patchInterior_cubic_address (d : RootBlobSeed) (i : CubicIndex d.1.shape) :
    (finitePatchInterior d (Sum.inl i)).val=some (nodeAddress d.1.shape (embedCubicNode d.1.shape i)) := by
  change (vertexIndexEquiv ⟨d.1.shape,d.2⟩
    (vertexPartitionEquiv d.1.shape (Sum.inl i))).val=_
  rw [vertexPartition_cubic,actual_vertexIndex_val]
  rfl

theorem patchInterior_cubic_angles (d : RootBlobSeed) (i : CubicIndex d.1.shape) :
    vertexAngles (finitePatchCode d) (finitePatchInterior d (Sum.inl i))=
      some (cubicAngles d.1.shape d.2 i) :=
  actual_vertexAngles_cubic ⟨d.1.shape,d.2⟩ i

theorem patchInterior_red_address (d : RootBlobSeed) (hd : RootPortRed d.1) (i : RedPiece d.1) :
    (finitePatchInterior d (Sum.inr i)).val=none := by
  change (vertexIndexEquiv ⟨d.1.shape,d.2⟩
    (vertexPartitionEquiv d.1.shape (Sum.inr (redPieceLeaf d.1 i)))).val=none
  rw [actual_vertexIndex_val]
  unfold redPieceLeaf
  rw [hd]
  rfl

theorem represented_cubic (w : Spine 0) (d : RootBlobSeed) (hd : ActualRootPatch w d)
    (i : CubicIndex d.1.shape) :
    ∃ v : Vertex (.inr w),
      v.val=some (nodeAddress d.1.shape (embedCubicNode d.1.shape i)) ∧
      blobProjection (.inr w) v=blobProjection _ (rootVertex _) ∧
      vertexAngles (.inr w) v=some (cubicAngles d.1.shape d.2 i) := by
  obtain ⟨v,hv,ha,_⟩ := hd.2.2 (Sum.inl i)
  exact ⟨v,hv.trans (patchInterior_cubic_address d i),
    (hd.2.1 v).mpr ⟨Sum.inl i,hv⟩,ha.trans (patchInterior_cubic_angles d i)⟩

end WP.V5.Brownian.BC.RootPatchUniqueness
