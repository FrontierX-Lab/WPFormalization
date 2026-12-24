import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.BlackLeaves

/-! Actual complete native root forest, with the SAME selected finite body
and every finite-other child. Its size is total n=N+1 minus root-forest mass. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common VertexRoot CyclicReroot RootPatchUniqueness P0RootProposal FirstCut NativePortPayload
open WP.V5.Brownian.BC.Geometry

/-- Conditional only on the literal live prefix and the actual independently
established root-support relation. No child distribution or limit law is a
premise. The root-forest mass and prefix mass remain different quantities. -/
theorem actual_live_whole_root_leaf_partition (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    ∃ V : AngleTree,0<V.numLeaves ∧
      (∀ j : BlackPort d.1,∃ path : List Bool,
        (patchStub d j).val=some path ∧
        treeAfter (decode q.1 q.2.1) path=some (finiteReplacement d V j)) ∧
      q.1.numLeaves=∑ j : BlackPort d.1,(finiteReplacement d V j).numLeaves ∧
      V.numLeaves=q.1.numLeaves+1-finiteRootMass d ∧
      finiteRootMass d<q.1.numLeaves+1 := by
  obtain ⟨U,c,t,x,j,hU,hUn,hUp,hdepth,hq,hmark,hsel,hV,hbody,hN,hpos,hsuffix⟩ :=
    actual_selected_finite_child h q w hp i hi hh d hd
  let V := decode t (WP.V5.BC.splitContext c t x).2
  have hVpos : 0<V.numLeaves := by
    change (decode t (WP.V5.BC.splitContext c t x).2).numLeaves>0
    rw [native_decode_legacy,WP.V5.BC.decode_numLeaves]
    exact hpos
  obtain ⟨_,_,_,_,_,_,hothers⟩ := actual_live_all_other_children h q w hp i hi hh d hd
  have htrees : ∀ j : BlackPort d.1,∃ path : List Bool,
      (patchStub d j).val=some path ∧
      treeAfter (decode q.1 q.2.1) path=some (finiteReplacement d V j) := by
    intro k
    by_cases hk : k=d.2.2.1
    · subst k
      refine ⟨spinePath w (if P0UncutRoot.incomingCut w then 0 else i+1),hsel,?_⟩
      rw [finiteReplacement,dite_eq_left rfl]
      exact hV
    · obtain ⟨path,L,T,hpath,_,hpack,_,ht⟩ := hothers k hk
      refine ⟨path,hpath,?_⟩
      have ht' := congrArg projectTraceTree ht
      rw [projectTraceTree_trace] at ht'
      change treeAfter (decode q.1 q.2.1) path=some T at ht'
      rw [finiteReplacement,dite_eq_right hk,←hpack,ComponentPruning.decode_pack]
      exact ht'
  have hr : RootPortRed d.1 := hd.1
  have hc := actual_live_root_cubics h q w hp i hi hh d hd
  have hfront : ∀ a : LeafNodeIndex d.1.shape,
      treeAfter (decode q.1 q.2.1) (nodeAddress d.1.shape (embedLeafNode d.1.shape a))=
        some (finiteReplacement d V (redBlackPort d.1 hr a)) := by
    intro a
    obtain ⟨path,hpath,ht⟩ := htrees (redBlackPort d.1 hr a)
    have he : path=nodeAddress d.1.shape (embedLeafNode d.1.shape a) :=
      Option.some.inj (hpath.symm.trans (redBlackPort_address d hr a))
    exact he ▸ ht
  have hsum := frontier_subtrees_leafsum d.1.shape (decode q.1 q.2.1)
    (fun a => finiteReplacement d V (redBlackPort d.1 hr a)) (fun c => ⟨_,hc c⟩) hfront
  rw [native_decode_legacy,WP.V5.BC.decode_numLeaves] at hsum
  have hreindex := (redBlackLeafEquiv d.1 hr).sum_comp
    (fun k => (finiteReplacement d V k).numLeaves)
  have hsumBlack : q.1.numLeaves=∑ k : BlackPort d.1,(finiteReplacement d V k).numLeaves :=
    hsum.trans hreindex
  have hred : redBit d.1=1 := by unfold redBit;rw [hr];rfl
  have hsplit := finiteReplacement_leafsum d V
  refine ⟨V,hVpos,htrees,hsumBlack,?_,?_⟩ <;> unfold finiteRootMass <;> rw [hred] <;> omega

end WP.V5.Brownian.BC.SelectedFiniteChild
