import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.Restore

/-! The SAME retained child/tip in the proved root-prefix coupling gives
an exact finite-star identity and an exact full real terminal subtree.
Cemetery and nonpositive residuals are never turned into a finite model. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open Common Common.Followup VertexRoot FirstCut StarFactor RootPrefixGluing SelectedChildJoint
open SelectedChildTipExtension ResidualChildPrefixKernel WholePrefixCoupling StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

lemma actual_tagged_prefix_live (h : ℕ) (z : MarkedCemetery) (w : Spine (Real.pi/2))
    (hp : taggedPrefix h z=sourcePrefix halfType h w) :
    ∃ q : MarkedFiniteTree,z=Sum.inr q ∧ actualPrefixCode h q=Sum.inr (takePrefix h w.val) := by
  cases z with
  | inl u => cases hp
  | inr q => exact ⟨q,rfl,hp⟩

/-- A complete literal interpretation of the actual good root/full-prefix
sample. n is ORIGINAL total red leaves; the child size is native n-M. -/
theorem actual_good_prefix_representation (n h : ℕ) (p : CodeJoined) (C : CompleteDecoration)
    (hC : p.2.1=Sum.inr C) (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hgood : p∉originalMismatch n h) :
    ∃ q : MarkedFiniteTree,p.1.2=Sum.inr q ∧
      jointCode n p.1.1.2=Sum.inr (C,forgetTip q) ∧
      finiteSeed (attachSource C p.2.2) (forgetTip q)=p.1.1.2 ∧
      (forgetTip q).1.numLeaves=n-completeSideMass C ∧ n/2<n-completeSideMass C ∧
      ∃ T : AngleTree,
        decode (forgetTip q).1 (forgetTip q).2=
          graftPrefix h (takePrefix h (halfSpineGeometry p.2.2).val) T ∧
        T.numLeaves=(forgetTip q).1.numLeaves-prefixMass h (takePrefix h p.2.2.val) ∧
        0<T.numLeaves ∧ prefixMass h (takePrefix h p.2.2.val)<(forgetTip q).1.numLeaves := by
  classical
  change ¬(completeCode n p.1.1.2≠p.2.1 ∨ taggedPrefix h p.1.2≠sourcePrefix halfType h p.2.2) at hgood
  have hroot : completeCode n p.1.1.2=p.2.1 := by
    by_contra he
    exact hgood (Or.inl he)
  have hpref : taggedPrefix h p.1.2=sourcePrefix halfType h p.2.2 := by
    by_contra he
    exact hgood (Or.inr he)
  obtain ⟨q,htip,hp⟩ := actual_tagged_prefix_live h p.1.2 p.2.2 hpref
  have hct : selectedChildTag (jointCode n p.1.1.2)=Sum.inr (forgetTip q) := by
    calc
      _ = unmarkedTag p.1.2 := hchild.symm
      _ = unmarkedTag (Sum.inr q) := congrArg unmarkedTag htip
      _ = _ := rfl
  have hj := actual_joint_from_root_child n p.1.1.2 C (forgetTip q) (hroot.trans hC) hct
  have hr := actual_joint_restore n p.1.1.2 C (forgetTip q) p.2.2 hj
  have hm := actual_recorded_child_size n p.1.1.2 hs C (forgetTip q) hj
  obtain ⟨T,hT,hMass,hpos,hlt⟩ := actual_live_prefix_reconstruction h q _ hp
  exact ⟨q,htip,hj,hr,hm.1,hm.2,T,hT,hMass,hpos,hlt⟩

end WP.V5.Brownian.BC.RootPrefixGeometry
