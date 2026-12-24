import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.Incidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.Live
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeLiveRoot.Components

/-! OWN native ALL finite-other-child recording on the SAME original
matched finite/infinite codes. The selected infinite child is not replaced. -/
noncomputable section
namespace WP.V5.Brownian.BC.NativePortPayload
open Common VertexRoot P0RootProposal RootPatchUniqueness FirstCut BoundaryPayload NativeLiveRoot
open WP.V5.Brownian.BC.Geometry

/-- Every native non-selected black port is a real original boundary and
its WHOLE finite child, all coordinates and inherited label are retained.
The remaining terminal tree has exact native N-prefixMass>0 leaves. -/
theorem actual_live_all_other_children (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    ∃ U : AngleTree,decode q.1 q.2.1=graftPrefix h (takePrefix h w.val) U ∧
      U.numLeaves=q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧ 0<U.numLeaves ∧
      prefixMass h (takePrefix h w.val)<q.1.numLeaves ∧
      finiteRootPatch ⟨q.1,q.2.1⟩=rootBlobSeed d ∧
      ∀ (j : BlackPort d.1) (hj : j≠d.2.2.1),∃ (path : List Bool) (L : ℝ) (t : AngleTree),
        (patchStub d j).val=some path ∧ L=incomingLabel (patchCode d) (patchStub d j) ∧
        ComponentPruning.packAngleTree t=d.2.2.2.1 ⟨j,hj⟩ ∧
        trace (.inr w) path=some (.finite t,L) ∧
        trace (.inl ⟨q.1,q.2.1⟩) path=some (.finite t,L) := by
  obtain ⟨U,hU,hN,hpos,hM⟩ := actual_live_prefix_reconstruction h q (takePrefix h w.val) hp
  have hevent := (CutLiteralSupport.earliestCutEvent_iff_literal_first w i).mpr hi
  have hc := (spineCutPair_iff w i).mpr hevent.2
  refine ⟨U,hU,hN,hpos,hM,actual_live_rootPatch_prior h q w hp i hi hh d hd,?_⟩
  intro j hj
  obtain ⟨path,L,hpath,hL,hchild⟩ := hd.2.2.2.2.2 j
  simp only [dite_eq_right hj] at hchild
  obtain ⟨t,ht,hpack⟩ := hchild
  obtain ⟨u,b,a,hu,hb,hcut⟩ := represented_blackPort_actual_boundary w d hd j
  have hbpath : b.val=some path := hb.trans hpath
  exact ⟨path,L,t,hpath,hL,hpack,ht,
    whole_root_finite_boundary_payload w ⟨q.1,q.2.1⟩ h U hU i hh hc
      u b a 0 hu hcut.1 path hbpath t L ht⟩

end WP.V5.Brownian.BC.NativePortPayload
