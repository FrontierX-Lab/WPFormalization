import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Crop
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.Nonobtuse
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.SideAngles
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The cut decision in crop is the ACTUAL lambda-nonobtuse CutPair on the
fixed original triangle incidence graph. No geometric compatibility field. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.ComponentPruning
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def positiveHead : AngleTree→Prop :=
  BinaryTree.rec True (fun ab _ _ _ _ => ab∈positiveAngleTriangle)

theorem trace_pack_nil (t : AngleTree) :
    trace (.inl (packAngleTree t)) []=some (.finite t,0) := by
  change some (TraceState.finite (decode (packAngleTree t).1 (packAngleTree t).2),0)=_
  rw [decode_pack]

theorem trace_pack_left (ab : ℝ×ℝ) (l r : AngleTree) :
    trace (.inl (packAngleTree (.node ab l r))) [false]=
      some (.finite l,leftLabelIncrement ab.1 ab.2) := by
  change (nextState (.inl (packAngleTree (.node ab l r))) false
    (.finite (decode (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2))).map
      (fun q => (q.1,0+q.2))=_
  rw [decode_pack]
  simp [nextState]

theorem trace_pack_right (ab : ℝ×ℝ) (l r : AngleTree) :
    trace (.inl (packAngleTree (.node ab l r))) [true]=
      some (.finite r,rightLabelIncrement ab.1 ab.2) := by
  change (nextState (.inl (packAngleTree (.node ab l r))) true
    (.finite (decode (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2))).map
      (fun q => (q.1,0+q.2))=_
  rw [decode_pack]
  simp [nextState]

def headVertex (t : AngleTree) : Vertex (.inl (packAngleTree t)) :=
  addressVertex _ [] (by rw [ValidAddress,trace_pack_nil]; trivial)
def leftVertex (ab : ℝ×ℝ) (l r : AngleTree) : Vertex (.inl (packAngleTree (.node ab l r))) :=
  addressVertex _ [false] (by rw [ValidAddress,trace_pack_left]; trivial)
def rightVertex (ab : ℝ×ℝ) (l r : AngleTree) : Vertex (.inl (packAngleTree (.node ab l r))) :=
  addressVertex _ [true] (by rw [ValidAddress,trace_pack_right]; trivial)

theorem headVertex_angles (t : AngleTree) :
    vertexAngles (.inl (packAngleTree t)) (headVertex t)=treeRootAngles t := by
  change ((trace (.inl (packAngleTree t)) []).bind (fun q => nodeAngles (.inl (packAngleTree t)) q.1))=_
  rw [trace_pack_nil]
  cases t <;> rfl

theorem leftVertex_angles (ab : ℝ×ℝ) (l r : AngleTree) :
    vertexAngles (.inl (packAngleTree (.node ab l r))) (leftVertex ab l r)=treeRootAngles l := by
  change ((trace (.inl (packAngleTree (.node ab l r))) [false]).bind (fun q => nodeAngles (.inl (packAngleTree (.node ab l r))) q.1))=_
  rw [trace_pack_left]
  cases l <;> rfl

theorem rightVertex_angles (ab : ℝ×ℝ) (l r : AngleTree) :
    vertexAngles (.inl (packAngleTree (.node ab l r))) (rightVertex ab l r)=treeRootAngles r := by
  change ((trace (.inl (packAngleTree (.node ab l r))) [true]).bind (fun q => nodeAngles (.inl (packAngleTree (.node ab l r))) q.1))=_
  rw [trace_pack_right]
  cases r <;> rfl

theorem head_left_paired (ab : ℝ×ℝ) (l r : AngleTree) :
    Paired (.inl (packAngleTree (.node ab l r))) (headVertex (.node ab l r)) 1 (leftVertex ab l r) 0 := by
  exact Or.inl ⟨rfl,[false],rfl,Or.inr ⟨[],false,rfl,rfl,rfl⟩⟩

theorem head_right_paired (ab : ℝ×ℝ) (l r : AngleTree) :
    Paired (.inl (packAngleTree (.node ab l r))) (headVertex (.node ab l r)) 2 (rightVertex ab l r) 0 := by
  exact Or.inl ⟨rfl,[true],rfl,Or.inr ⟨[],true,rfl,rfl,rfl⟩⟩

theorem incomingNonobtuse_at (c : Code) (v : Vertex c) (t : AngleTree)
    (hv : vertexAngles c v=treeRootAngles t) (ht : positiveHead t) :
    incomingNonobtuse t ↔ NonobtuseHalf c v 0 := by
  cases t with
  | nil => rw [NonobtuseHalf,hv]; rfl
  | node ab l r =>
    have hh := actual_NonobtuseHalf_head c v ab hv 0
    exact (headNonobtuse_incoming_iff ab ht).symm.trans hh.symm

theorem crop_left_cut_actual (ab : ℝ×ℝ) (l r : AngleTree)
    (hab : ab∈positiveAngleTriangle) (hl : positiveHead l) :
    cutAt ab.1 l ↔ CutPair (.inl (packAngleTree (.node ab l r)))
      (headVertex (.node ab l r)) 1 (leftVertex ab l r) 0 := by
  have hparent := actual_NonobtuseHalf_head _ _ ab (headVertex_angles (.node ab l r)) 1
  have hchild := incomingNonobtuse_at _ _ l (leftVertex_angles ab l r) hl
  rw [CutPair]
  simp only [head_left_paired,true_and]
  exact and_congr ((headNonobtuse_left_iff ab hab).symm.trans hparent.symm) hchild

theorem crop_right_cut_actual (ab : ℝ×ℝ) (l r : AngleTree)
    (hab : ab∈positiveAngleTriangle) (hr : positiveHead r) :
    cutAt ab.2 r ↔ CutPair (.inl (packAngleTree (.node ab l r)))
      (headVertex (.node ab l r)) 2 (rightVertex ab l r) 0 := by
  have hparent := actual_NonobtuseHalf_head _ _ ab (headVertex_angles (.node ab l r)) 2
  have hchild := incomingNonobtuse_at _ _ r (rightVertex_angles ab l r) hr
  rw [CutPair]
  simp only [head_right_paired,true_and]
  exact and_congr ((headNonobtuse_right_iff ab hab).symm.trans hparent.symm) hchild

end WP.V5.Brownian.BC.ComponentPruning
