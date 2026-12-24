import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.RetainedMark

/-! OWN finite selected child, whole original retained mark, real remaining
terminal and exact native size. No conditional law is made a premise. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common Common.Followup FirstCut HeadBlob VertexRoot CyclicReroot PrefixConsistency
open P0RootProposal P0UncutRoot NativePortPayload
open WP.V5.Brownian.BC.Geometry

lemma actual_graft_spine_subtree (w : Spine 0) (F : FiniteTree) (h : ℕ) (T : AngleTree)
    (hF : decode F.1 F.2=graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k≤h) :
    treeAfter (decode F.1 F.2) (spinePath w k)=
      some (graftPrefix (h-k) (stepWindow w k (h-k)) T) := by
  have hs : stepWindow w 0 h=takePrefix h w.val := by
    funext j
    simp only [stepWindow,takePrefix,Nat.zero_add]
  have he := graftPrefix_spine_subtree w 0 h k hk T
  rw [hs,directionWindow_zero_start,Nat.zero_add] at he
  rw [hF]
  exact he

/-- The finite selected body is the SAME retained marked tree produced by
original markedPrefix, with its entire observed child window and terminal.
No finite body is equated to the infinite suffix. -/
theorem actual_selected_finite_child (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) :
    let s := if incomingCut w then 0 else i+1
    ∃ (U : AngleTree) (c : WP.V5.BC.PrefixContext Unit) (t : Shape)
      (x : Coordinates (c.plug t)) (j : Fin t.numLeaves),
      decode q.1 q.2.1=graftPrefix h (takePrefix h w.val) U ∧
      U.numLeaves=q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧ 0<U.numLeaves ∧
      c.depth=s ∧ q=⟨c.plug t,(x,c.embedTip t j)⟩ ∧
      WP.V5.BC.markedPrefix s q.1 q.2.2=some (c,⟨t,j⟩) ∧
      (patchStub d d.2.2.1).val=some (spinePath w s) ∧
      treeAfter (decode q.1 q.2.1) (spinePath w s)=some (decode t (WP.V5.BC.splitContext c t x).2) ∧
      decode t (WP.V5.BC.splitContext c t x).2=
        graftPrefix (h-s) (stepWindow w s (h-s)) U ∧
      t.numLeaves=q.1.numLeaves-prefixMass s (takePrefix s w.val) ∧ 0<t.numLeaves ∧
      ∀ n : ℕ,d.2.2.2.2.val n=w.val (s+n) := by
  let s : ℕ := if incomingCut w then 0 else i+1
  have hs : s≤h := by unfold s;split <;> omega
  have hpS := actual_matching_prefix_take h q w hp s hs
  obtain ⟨c,t,x,j,hdepth,hq,hmark,hdecode,hN,hpos⟩ :=
    actual_live_retained_mark s q (takePrefix s w.val) hpS
  obtain ⟨U,hU,hUn,hUp,_⟩ := actual_live_prefix_reconstruction h q (takePrefix h w.val) hp
  have hshort := actual_graft_spine_subtree w ⟨q.1,q.2.1⟩ s
    (decode t (WP.V5.BC.splitContext c t x).2) hdecode s le_rfl
  have hshort0 : treeAfter (decode q.1 q.2.1) (spinePath w s)=
      some (decode t (WP.V5.BC.splitContext c t x).2) := by
    convert hshort using 1
    have hbase : ∀ (k : ℕ) (_hk : k=0) (p : PrefixData k),
        graftPrefix k p (decode t (WP.V5.BC.splitContext c t x).2)=
          decode t (WP.V5.BC.splitContext c t x).2 := by
      intro k hk p
      subst k
      exact graftPrefix_zero p _
    exact congrArg some (hbase (s-s) (Nat.sub_self s) (stepWindow w s (s-s))).symm
  have hlong := actual_graft_spine_subtree w ⟨q.1,q.2.1⟩ h U hU s hs
  have hbody := Option.some.inj (hshort0.symm.trans hlong)
  have hsurv := represented_surviving_child_index w d hd i hi
  exact ⟨U,c,t,x,j,hU,hUn,hUp,hdepth,hq,hmark,hsurv.1,hshort0,hbody,hN,hpos,hsurv.2.1⟩

end WP.V5.Brownian.BC.SelectedFiniteChild
