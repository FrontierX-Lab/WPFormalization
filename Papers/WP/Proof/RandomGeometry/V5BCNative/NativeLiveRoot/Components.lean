import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeLiveRoot.Patch

/-! Same original live finite Code, whole actual root component, angular
prior seed, stored addresses and inherited labels. No law is assumed here. -/
noncomputable section
namespace WP.V5.Brownian.BC.NativeLiveRoot
open Common FirstCut HeadBlob VertexRoot CutLiteralSupport P0RootProposal RootPatchUniqueness RecordRootSupport
open WP.V5.Brownian.BC.Geometry

/-- The actual finite root patch agrees with the prior seed on the SAME
represented infinite Code, rather than on an unrelated abstract model. -/
theorem actual_live_rootPatch_prior (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    finiteRootPatch ⟨q.1,q.2.1⟩=rootBlobSeed d :=
  (actual_live_rootPatch h q w hp i hi hh).trans
    (first_record_patch_eq_prior w i hi d hd).1

/-- WHOLE finite/infinite root component equivalence, not merely a connected
subset: every original address, vertex angle and inherited label agrees.
The genuine terminal tree still has exact strictly positive N-M leaves. -/
theorem actual_live_whole_root_component (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h) :
    ∃ T : AngleTree,decode q.1 q.2.1=graftPrefix h (takePrefix h w.val) T ∧
      T.numLeaves=q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧ 0<T.numLeaves ∧
      prefixMass h (takePrefix h w.val)<q.1.numLeaves ∧
      ∃ E : BlobVertices (.inl ⟨q.1,q.2.1⟩) (blobProjection _ (rootVertex _)) ≃
          BlobVertices (.inr w) (blobProjection _ (rootVertex _)),
        ∀ v,(E v).val.val=v.val.val ∧
          vertexAngles (.inl ⟨q.1,q.2.1⟩) v.val=vertexAngles (.inr w) (E v).val ∧
          incomingLabel (.inl ⟨q.1,q.2.1⟩) v.val=incomingLabel (.inr w) (E v).val := by
  obtain ⟨T,hT,hs,hpos,hM⟩ := actual_live_prefix_reconstruction h q (takePrefix h w.val) hp
  have hevent := (earliestCutEvent_iff_literal_first w i).mpr hi
  have hc := (spineCutPair_iff w i).mpr hevent.2
  let F : FiniteTree := ⟨q.1,q.2.1⟩
  let x : OutsideVertices (.inl F) (spinePath w (i+1)) := ⟨rootVertex _,by
    rintro ⟨p,hp,_⟩
    cases hp⟩
  let E : BlobVertices (.inl F) (blobProjection _ (rootVertex _)) ≃
      BlobVertices (.inr w) (blobProjection _ (rootVertex _)) :=
    wholeBlobEquiv w F h T hT i hh hc x
  refine ⟨T,hT,hs,hpos,hM,E,?_⟩
  intro v
  exact ⟨wholeBlobEquiv_address w F h T hT i hh hc x v,
    wholeBlobEquiv_data w F h T hT i hh hc x v⟩

end WP.V5.Brownian.BC.NativeLiveRoot
