import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftWhole

/-! The original six conditions for an assembled author root, including the singleton cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot

theorem assemble_component (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2))
    (hx : BlobPatchCell (redPatch s) x) (w : Spine 0)
    (hc : RootCoordinates w (graftSeed s x i f v))
    (hb : RootBoundary w (graftSeed s x i f v)) :
    WholeRoot w (graftSeed s x i f v) := by
  let d := graftSeed s x i f v
  let root := rootVertex (.inr w)
  let P (j : CubicIndex s) := ∀ u : Vertex (.inr w), u.val = (patchInterior d (.inl j)).val →
    blobProjection (.inr w) u = blobProjection _ root
  have hP : ∀ j, P j := by
    apply cubicDirected_induction s
    · intro j hj u hu
      have hp : Paired (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ (.inl ())) 0
          (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl j))) 0 := by
        apply (actual_Paired_indexed ⟨s,x⟩ _ 0 _ 0).mpr
        rw [vertexPartition_cubic]
        exact (indexedPaired_incoming s () _ 0 0).mpr
          ⟨rfl,rfl,(nodeAddress_eq_nil_iff s _).mp hj⟩
      exact (patch_adjacent w d hx hc (.inr ()) (.inl j) 0 0 hp
        (u := root) (v := u) rfl hu).symm
    · intro j k a he hj u hu
      obtain ⟨z,hz,_,_⟩ := hc (.inl j)
      have hp : Paired (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl j))) a
          (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl k))) 0 := by
        apply (actual_Paired_indexed ⟨s,x⟩ _ a _ 0).mpr
        rw [vertexPartition_cubic,vertexPartition_cubic,indexedPaired_nodes]
        exact Or.inl he
      exact (patch_adjacent w d hx hc (.inl j) (.inl k) a 0 hp
        (u := z) (v := u) hz hu).symm.trans (hj z hz)
  intro u
  constructor
  · intro he
    exact (patch_invariant w d rfl hb ((blobProjection_eq_iff _ _ _).mp he)).mpr
      ⟨.inr (),rfl⟩
  · rintro ⟨j|j,hj⟩
    · exact hP j u hj
    · cases j
      exact congrArg (blobProjection (.inr w)) (show u = root from Subtype.ext hj)

theorem assemble_represents (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2))
    (hx : BlobPatchCell (redPatch s) x)
    (hf : ∀ j, StrictAdmissible (Real.pi / 2) (f j).1 (f j).2)
    (w : Spine 0) (hw : w.val = assemble s x i f v.val) :
    RootRepresents w (graftSeed s x i f v) := by
  have hc := assemble_coordinates s x i f v w hw
  have hq := assemble_children s x i f v w hw
  have hb := assembled_boundary w (graftSeed s x i f v) rfl hx hc hq
    (fun j => hf (RootForestAddresses.blackNodeEquiv s j.val))
  exact ⟨rfl,hx,assemble_component s x i f v hx w hc hb,hc,hb,hq⟩

end WP.V5.Brownian.BC.P0AuthorRebase
