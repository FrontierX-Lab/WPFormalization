import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.BlackMate
import Papers.WP.Proof.RandomGeometry.V5BCNative.RecordRootSupport.ChildObservation

/-! OWN connection of every native black port to a genuine paired
interior side. The original finite leaf-mate proof supplies existence;
no side-pairing decoder or desired source-law field is introduced. -/
noncomputable section
namespace WP.V5.Brownian.BC.NativePortPayload
open Common VertexRoot CyclicReroot ComponentPorts P0RootProposal RootPatchUniqueness
open WP.V5.Brownian.BC.Geometry

/-- Includes the one-edge K=1 red singleton and every black port. -/
theorem native_blackPort_interior_edge (d : RootInfiniteSeed)
    (hd : BlobPatchCell d.1 d.2.1) (j : BlackPort d.1) :
    ∃ i : InteriorIndex d.1, ∃ a : Fin 3,
      Paired (patchCode d) (patchInterior d i) a (patchStub d j) 0 := by
  obtain ⟨i,hi⟩ := black_leafMate_interior d.1 hd.2.1 j
  let F : FiniteTree := ⟨d.1.shape,d.2.1⟩
  have hI : patchInterior d i=vertexIndexEquiv F (leafMate d.1.shape j.val).1 := by
    change vertexIndexEquiv F (interiorEmbedding d.1 i)=_
    rw [hi]
  have hB : patchStub d j=actualLeafVertex F j.val := by
    unfold patchStub actualLeafVertex
    rw [vertexPartition_leaf]
  refine ⟨i,(leafMate d.1.shape j.val).2,?_⟩
  rw [hI,hB]
  exact actual_leafMate_paired F j.val

/-- The native port's actual original stub and its original parent lie at
an actual root-component boundary, using the SAME existing support relation. -/
theorem represented_blackPort_actual_boundary (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (j : BlackPort d.1) :
    ∃ u b : Vertex (.inr w),∃ a : Fin 3,
      blobProjection (.inr w) u=blobProjection (.inr w) (rootVertex _) ∧
      b.val=(patchStub d j).val ∧ CutPair (.inr w) u a b 0 := by
  obtain ⟨i,a,hpair⟩ := native_blackPort_interior_edge d hd.2.1 j
  obtain ⟨b,hb,_,hboundary⟩ := hd.2.2.2.2.1 j
  obtain ⟨u,hu,hcut⟩ := hboundary i a 0 hpair
  refine ⟨u,b,a,?_,hb,hcut⟩
  exact (hd.2.2.1 u).mpr ⟨i,hu⟩

/-- A native black stub is genuinely outside the whole represented root
component, not just an unlabelled boundary placeholder. -/
theorem represented_blackPort_outside (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (j : BlackPort d.1) (b : Vertex (.inr w))
    (hb : b.val=(patchStub d j).val) :
    blobProjection (.inr w) b≠blobProjection (.inr w) (rootVertex _) := by
  intro hin
  obtain ⟨i,hi⟩ := (hd.2.2.1 b).mp hin
  let F : FiniteTree := ⟨d.1.shape,d.2.1⟩
  have he : patchInterior d i=patchStub d j := Subtype.ext (hi.symm.trans hb)
  change vertexIndexEquiv F (interiorEmbedding d.1 i)=
    vertexIndexEquiv F (vertexPartitionEquiv d.1.shape (Sum.inr j.val)) at he
  have hi' : IsInterior d.1 (vertexPartitionEquiv d.1.shape (Sum.inr j.val)) :=
    ⟨i,(vertexIndexEquiv F).injective he⟩
  exact j.property ((isInterior_leaf_iff d.1 j.val).mp hi')

lemma patchStub_address_injective (d : RootInfiniteSeed) :
    Function.Injective (fun j : BlackPort d.1 => (patchStub d j).val) := by
  intro j k hk
  have hv : patchStub d j=patchStub d k := Subtype.ext hk
  change vertexIndexEquiv ⟨d.1.shape,d.2.1⟩
      (vertexPartitionEquiv d.1.shape (Sum.inr j.val))=
    vertexIndexEquiv ⟨d.1.shape,d.2.1⟩
      (vertexPartitionEquiv d.1.shape (Sum.inr k.val)) at hv
  exact Subtype.ext (Sum.inr.inj ((vertexPartitionEquiv d.1.shape).injective
    ((vertexIndexEquiv ⟨d.1.shape,d.2.1⟩).injective hv)))

end WP.V5.Brownian.BC.NativePortPayload
