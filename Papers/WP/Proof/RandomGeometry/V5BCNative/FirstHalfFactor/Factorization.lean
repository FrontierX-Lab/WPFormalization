import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortFinite.Graft
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortIndex.Full

/-! The retained head frame uses only the prefix THROUGH the cut parent.
The whole cut child is arbitrary subject to its actual nonobtuse incoming
half. This does not claim a one-step stopping time or a conditional law. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.FirstHalfFactor
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability TerminalPort
open TerminalPortFinite FirstCut

def NoEarlierCut (i : ℕ) (p : PrefixData (i+1)) : Prop :=
  ∀ (j : ℕ) (hj : j < i), ¬(continuationType (p ⟨j,by omega⟩)≤Real.pi/2 ∧
    Real.pi/2≤finiteType (p ⟨j+1,by omega⟩)+continuationType (p ⟨j+1,by omega⟩))

theorem graft_incoming (h : ℕ) (p : PrefixData (h+1)) (T : AngleTree) :
    incomingNonobtuse (graftPrefix (h+1) p T) ↔
      Real.pi/2≤finiteType (p 0)+continuationType (p 0) := by
  rw [←actualContext_plug_eq_graftPrefix]
  exact actualContext_incoming h p T

/-- The full head frame and every OTHER saved child are functions of the
original prefix before entering the surviving child. That child's root step
is not accidentally retained as independent root decoration. -/
theorem first_cut_parent_factor (i : ℕ) (p : PrefixData (i+1))
    (hc : continuationType (p (Fin.last i))≤Real.pi/2) (hn : NoEarlierCut i p) :
    ∃ b : BlackContext, ∀ T : AngleTree, incomingNonobtuse T →
      crop (graftPrefix (i+1) p T)=b.fill T := by
  induction i with
  | zero =>
    cases hb : (p 0).1
    · let fixed := if cutAt (finiteType (p 0)) (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        then CroppedTree.blackLeaf (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        else crop (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
      refine ⟨.right (finiteType (p 0),continuationType (p 0)) fixed .hole,?_⟩
      intro T hT
      rw [graftPrefix_succ]
      simp only [hb,Bool.false_eq_true,ite_false,graftPrefix_zero,spineAngles]
      change CroppedTree.cubic _ fixed (if cutAt (continuationType (p 0)) T then .blackLeaf T else crop T)=_
      rw [ite_eq_left (show cutAt (continuationType (p 0)) T from ⟨hc,hT⟩)]
      rfl
    · let fixed := if cutAt (finiteType (p 0)) (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        then CroppedTree.blackLeaf (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        else crop (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
      refine ⟨.left (continuationType (p 0),finiteType (p 0)) fixed .hole,?_⟩
      intro T hT
      rw [graftPrefix_succ]
      simp only [hb,ite_true,graftPrefix_zero,spineAngles]
      change CroppedTree.cubic _ (if cutAt (continuationType (p 0)) T then .blackLeaf T else crop T) fixed=_
      rw [ite_eq_left (show cutAt (continuationType (p 0)) T from ⟨hc,hT⟩)]
      rfl
  | succ i ih =>
    let tail : PrefixData (i+1) := fun j => p j.succ
    have hct : continuationType (tail (Fin.last i))≤Real.pi/2 := hc
    have hnt : NoEarlierCut i tail := by
      intro j hj
      exact hn (j+1) (by omega)
    obtain ⟨b,hb⟩ := ih tail hct hnt
    have hno (T : AngleTree) : ¬cutAt (continuationType (p 0)) (graftPrefix (i+1) tail T) := by
      intro h
      apply hn 0 (by omega)
      exact ⟨h.1,(graft_incoming i tail T).mp h.2⟩
    let fixed := if cutAt (finiteType (p 0)) (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        then CroppedTree.blackLeaf (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
        else crop (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
    cases hd : (p 0).1
    · refine ⟨.right (finiteType (p 0),continuationType (p 0)) fixed b,?_⟩
      intro T hT
      rw [graftPrefix_succ]
      simp only [hd,Bool.false_eq_true,ite_false,spineAngles]
      change CroppedTree.cubic _ fixed
        (if cutAt (continuationType (p 0)) (graftPrefix (i+1) tail T) then
          .blackLeaf (graftPrefix (i+1) tail T) else crop (graftPrefix (i+1) tail T))=_
      rw [ite_eq_right (hno T),hb T hT]
      rfl
    · refine ⟨.left (continuationType (p 0),finiteType (p 0)) fixed b,?_⟩
      intro T hT
      rw [graftPrefix_succ]
      simp only [hd,ite_true,spineAngles]
      change CroppedTree.cubic _
        (if cutAt (continuationType (p 0)) (graftPrefix (i+1) tail T) then
          .blackLeaf (graftPrefix (i+1) tail T) else crop (graftPrefix (i+1) tail T)) fixed=_
      rw [ite_eq_right (hno T),hb T hT]
      rfl

end WP.V5.Brownian.BC.FirstHalfFactor
