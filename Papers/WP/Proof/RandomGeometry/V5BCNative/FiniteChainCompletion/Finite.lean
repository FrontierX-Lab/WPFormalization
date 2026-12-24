import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCutGeometry.Distance

/-! A literal finite completion of an arbitrary length of the SAME trajectory.
All saved finite side trees are retained and the terminal tree is nil. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteChainCompletion
open Common VertexRoot FirstCut HeadBlob ComponentPruning CyclicReroot
open WP.V5.Brownian.BC.Geometry

def windowTree (w : Spine 0) (i h : ℕ) : FiniteTree :=
  packAngleTree (graftPrefix h (stepWindow w i h) .nil)

def completion (w : Spine 0) (h : ℕ) : FiniteTree := windowTree w 0 h

lemma pack_node_strict (θ : ℝ) (ab : ℝ×ℝ) (l r : AngleTree)
    (hθ : 0≤θ ∧ θ<Real.pi) (ha : 0<ab.1) (hb : 0<ab.2)
    (hθab : θ<ab.1+ab.2) (hab : ab.1+ab.2<Real.pi)
    (hl : StrictAdmissible ab.1 (packAngleTree l).1 (packAngleTree l).2)
    (hr : StrictAdmissible ab.2 (packAngleTree r).1 (packAngleTree r).2) :
    StrictAdmissible θ (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2 := by
  change StrictAdmissible θ (.node () (packAngleTree l).1 (packAngleTree r).1)
    ((WP.V5.BC.splitBranch (packAngleTree l).1 (packAngleTree r).1).symm
      (ab,(packAngleTree l).2,(packAngleTree r).2))
  simp only [StrictAdmissible,packed_first,packed_left,packed_right]
  exact ⟨hθ.1,hθ.2,ha,hb,hθab,hab,hl,hr⟩

lemma actual_incoming_range (w : Spine 0) (i : ℕ) :
    0 ≤ incomingType 0 w.val i ∧ incomingType 0 w.val i < Real.pi := by
  cases i with
  | zero => exact ⟨le_rfl,Real.pi_pos⟩
  | succ i =>
    have hw := w.property i
    change 0≤continuationType (w.val i) ∧ continuationType (w.val i)<Real.pi
    exact ⟨hw.2.1.le,by linarith [hw.1,hw.2.2.2.1]⟩

theorem actual_window_strict (w : Spine 0) (i h : ℕ) :
    StrictAdmissible (incomingType 0 w.val i) (windowTree w i h).1 (windowTree w i h).2 := by
  induction h generalizing i with
  | zero => exact actual_incoming_range w i
  | succ h ih =>
    have hw := w.property i
    have hside : StrictAdmissible (finiteType (w.val i))
        (packAngleTree (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)).1
        (packAngleTree (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)).2 := by
      rw [pack_decode]
      exact hw.2.2.2.2
    have htail : StrictAdmissible (continuationType (w.val i))
        (windowTree w (i+1) h).1 (windowTree w (i+1) h).2 := ih (i+1)
    change StrictAdmissible (incomingType 0 w.val i)
      (packAngleTree (graftPrefix (h+1) (stepWindow w i (h+1)) .nil)).1
      (packAngleTree (graftPrefix (h+1) (stepWindow w i (h+1)) .nil)).2
    have hstep : stepWindow w i (h+1) 0=w.val i := by simp [stepWindow]
    cases hb : (w.val i).1
    · have he : graftPrefix (h+1) (stepWindow w i (h+1)) .nil=
          .node (finiteType (w.val i),continuationType (w.val i))
            (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
            (graftPrefix h (stepWindow w (i+1) h) .nil) := by
        rw [graftPrefix_succ,stepWindow_tail,hstep]
        simp [spineAngles,hb]
      rw [he]
      exact pack_node_strict (incomingType 0 w.val i) _ _ _
          (actual_incoming_range w i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hside htail
    · have he : graftPrefix (h+1) (stepWindow w i (h+1)) .nil=
          .node (continuationType (w.val i),finiteType (w.val i))
            (graftPrefix h (stepWindow w (i+1) h) .nil)
            (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2) := by
        rw [graftPrefix_succ,stepWindow_tail,hstep]
        simp [spineAngles,hb]
      rw [he]
      have hsum : incomingType 0 w.val i<continuationType (w.val i)+finiteType (w.val i) := by linarith [hw.2.2.1]
      have hpi : continuationType (w.val i)+finiteType (w.val i)<Real.pi := by linarith [hw.2.2.2.1]
      exact pack_node_strict (incomingType 0 w.val i) _ _ _
          (actual_incoming_range w i) hw.2.1 hw.1 hsum hpi htail hside

theorem actual_completion_strict (w : Spine 0) (h : ℕ) :
    StrictAdmissible 0 (completion w h).1 (completion w h).2 := actual_window_strict w 0 h

lemma actual_completion_decode (w : Spine 0) (h : ℕ) :
    decode (completion w h).1 (completion w h).2=graftPrefix h (takePrefix h w.val) .nil := by
  have he : stepWindow w 0 h=takePrefix h w.val := by funext j;simp only [stepWindow,takePrefix,Nat.zero_add]
  simpa only [completion,windowTree,he] using decode_pack (graftPrefix h (stepWindow w 0 h) .nil)

end WP.V5.Brownian.BC.FiniteChainCompletion
