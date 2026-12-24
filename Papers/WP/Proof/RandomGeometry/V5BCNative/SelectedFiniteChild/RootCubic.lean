import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.LeafSum

/-! Every original root-patch cubic survives in the SAME matched finite Code.
The whole root-component equivalence supplies its actual finite vertex. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common VertexRoot CyclicReroot RootPatchUniqueness P0RootProposal FirstCut NativeLiveRoot
open WP.V5.Brownian.BC.Geometry

lemma finite_vertex_observation (F : FiniteTree) (v : Vertex (.inl F)) (a : List Bool)
    (hv : v.val=some a) :
    vertexAngles (.inl F) v=cubicObservation (decode F.1 F.2) a := by
  unfold vertexAngles
  rw [hv]
  change (trace (.inl F) a).bind (fun q => nodeAngles (.inl F) q.1)=_
  rw [nodeAngles_projectTraceTree,projectTraceTree_trace]
  rfl

theorem actual_live_root_cubics (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    ∀ c : CubicIndex d.1.shape,
      cubicObservation (decode q.1 q.2.1) (nodeAddress d.1.shape (embedCubicNode d.1.shape c))=
        some (cubicAngles d.1.shape d.2.1 c) := by
  obtain ⟨_,_,_,_,_,E,hE⟩ := actual_live_whole_root_component h q w hp i hi hh
  intro c
  obtain ⟨v,hv,hroot,hA⟩ := represented_cubic w (rootBlobSeed d)
    (rootRepresents_actualRootPatch w d hd) c
  let z : BlobVertices (.inr w) (blobProjection _ (rootVertex _)) := ⟨v,hroot⟩
  let u := E.symm z
  have he := hE u
  have hev : (E u).val=v := congrArg Subtype.val (E.apply_symm_apply z)
  have haddr : u.val.val=some (nodeAddress d.1.shape (embedCubicNode d.1.shape c)) :=
    he.1.symm.trans ((congrArg Subtype.val hev).trans hv)
  calc
    _=vertexAngles (.inl ⟨q.1,q.2.1⟩) u.val :=
      (finite_vertex_observation _ _ _ haddr).symm
    _=vertexAngles (.inr w) (E u).val := he.2.1
    _=vertexAngles (.inr w) v := congrArg (vertexAngles (.inr w)) hev
    _=_ := hA

end WP.V5.Brownian.BC.SelectedFiniteChild
