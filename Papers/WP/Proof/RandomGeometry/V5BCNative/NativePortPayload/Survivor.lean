import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.PrefixComponent
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.SpineTrace

/-! OWN selected-port dictionary. A cut incoming-root singleton has its
whole original child at0; otherwise the child is exactly at tau+1. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.NativePortPayload
open Common FirstCut HeadBlob RootLeaf P0UncutRoot VertexRoot P0RootProposal
open WP.V5.Brownian.BC.Geometry

/-- Exact original address, WHOLE suffix and inherited lambda label at the
selected native port. The tau detector still reads tau+2. -/
theorem represented_surviving_child_index (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) :
    let s := if incomingCut w then 0 else i+1
    (patchStub d d.2.2.1).val=some (spinePath w s) ∧
      (∀ n : ℕ,d.2.2.2.2.val n=w.val (s+n)) ∧
      incomingLabel (patchCode d) (patchStub d d.2.2.1)=spineRelativeLabel w s := by
  obtain ⟨path,L,hpath,hL,hchild⟩ := hd.2.2.2.2.2 d.2.2.1
  simp only at hchild
  obtain ⟨m,ht,hs⟩ := hchild
  have hinv := actual_trace_spine_path w path m L ht
  obtain ⟨u,b,a,hu,hb,hcut⟩ := represented_blackPort_actual_boundary w d hd d.2.2.1
  have hbsp : b=spineVertex w m := Subtype.ext (hb.trans (hpath.trans (congrArg some hinv.1)))
  have hm : m=(if incomingCut w then 0 else i+1) := by
    by_cases hcRoot : incomingCut w
    · have huroot : u=rootVertex _ := (root_blob_singleton (.inr w) hcRoot u).mp hu
      subst u
      rw [hbsp] at hcut
      have he := (paired_root_ports (.inr w) (spineVertex w m) a 0 hcut.1).2.1
      have hm0 : m=0 := spineVertex_injective w he
      simpa only [ite_eq_left hcRoot] using hm0
    · have hout := represented_blackPort_outside w d hd d.2.2.1 b hb
      have hafter : i < m := by
        by_contra hn
        have hbroot := spine_before_first_in_root w i hi hcRoot m (by omega)
        exact hout (by rw [hbsp];exact hbroot)
      have hevent := (CutLiteralSupport.earliestCutEvent_iff_literal_first w i).mpr hi
      have hci := (spineCutPair_iff w i).mpr hevent.2
      have hr : ¬Below (.inr w) (spinePath w (i+1)) (rootVertex _) := by
        rintro ⟨p,hp,_⟩
        cases hp
      have huout := actual_infinite_blob_outside w i hci ⟨rootVertex _,hr⟩ u hu
      have hbbelow : Below (.inr w) (spinePath w (i+1)) b :=
        ⟨spinePath w m,congrArg Subtype.val hbsp,spinePath_prefix w (by omega)⟩
      have he := paired_crossing (.inr w) (spinePath w i) (!(w.val i).1)
        (spineVertex w i) (spineVertex w (i+1)) rfl
        (by rw [spineVertex_address,spinePath_succ]) u b a 0 hcut.1
        (by simpa only [spinePath_succ] using huout)
        (by simpa only [spinePath_succ] using hbbelow)
      have hmeq : m=i+1 := spineVertex_injective w (hbsp.symm.trans he.2.1)
      simpa only [ite_eq_right hcRoot] using hmeq
  change (patchStub d d.2.2.1).val=some (spinePath w (if incomingCut w then 0 else i+1)) ∧ _
  rw [←hm]
  exact ⟨hpath.trans (congrArg some hinv.1),hs,hL.symm.trans hinv.2⟩

/-- The native survivor is identified uniquely by the actual recorded
address. No arbitrary chosen port or spare infinite-child field is added. -/
theorem represented_surviving_port_unique (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) :
    ∃! j : BlackPort d.1,(patchStub d j).val=
      some (spinePath w (if incomingCut w then 0 else i+1)) := by
  have hs := represented_surviving_child_index w d hd i hi
  refine ⟨d.2.2.1,hs.1,?_⟩
  intro j hj
  exact patchStub_address_injective d (hj.trans hs.1.symm)

end WP.V5.Brownian.BC.NativePortPayload
