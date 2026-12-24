import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentIncidence.OriginalRed
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The actual node-by-node angle and nonobtuse predicates on the SAME
stored angle tree, with a proved finite-address/trace dictionary. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

def nodeAnglesAt : (t : AngleTree) → NodeIndex (packAngleTree t).1 → Option (ℝ×ℝ) :=
  BinaryTree.rec (fun _ => none) (fun ab _ _ L R => Sum.elim (fun _ => some ab) (Sum.elim L R))

def nodeHalf (t : AngleTree) (i : NodeIndex (packAngleTree t).1) (j : Fin 3) : Prop :=
  match nodeAnglesAt t i with | none => True | some ab => headNonobtuse ab j

def angularHalf (t : AngleTree) : VertexIndex (packAngleTree t).1 → Fin 3 → Prop :=
  Sum.elim (fun _ _ => True) (nodeHalf t)

theorem treeAfter_nodeAnglesAt (t : AngleTree) : ∀ i,
    (treeAfter t (nodeAddress (packAngleTree t).1 i)).bind treeRootAngles=nodeAnglesAt t i := by
  induction t with
  | nil => intro i; rfl
  | node ab l r hl hr =>
    intro i
    rcases i with _ | (i | i)
    · rfl
    · exact hl i
    · exact hr i

theorem actual_nodeAnglesAt (t : AngleTree) (i : NodeIndex (packAngleTree t).1) :
    vertexAngles (.inl (packAngleTree t)) (vertexIndexEquiv (packAngleTree t) (Sum.inr i))=nodeAnglesAt t i := by
  change (trace (.inl (packAngleTree t)) (nodeAddress (packAngleTree t).1 i)).bind
    (fun q => nodeAngles (.inl (packAngleTree t)) q.1)= _
  rw [nodeAngles_projectTraceTree,projectTraceTree_trace,decode_pack]
  exact treeAfter_nodeAnglesAt t i

theorem actual_nodeHalf (t : AngleTree) (i : NodeIndex (packAngleTree t).1) (j : Fin 3) :
    NonobtuseHalf (.inl (packAngleTree t)) (vertexIndexEquiv (packAngleTree t) (Sum.inr i)) j ↔ nodeHalf t i j := by
  cases h : nodeAnglesAt t i with
  | none =>
    have ha := (actual_nodeAnglesAt t i).trans h
    simp only [NonobtuseHalf,ha,nodeHalf,h]
  | some ab =>
    simpa only [nodeHalf,h] using actual_NonobtuseHalf_head _ _ ab ((actual_nodeAnglesAt t i).trans h) j

theorem actual_angularHalf (t : AngleTree) (i : VertexIndex (packAngleTree t).1) (j : Fin 3) :
    NonobtuseHalf (.inl (packAngleTree t)) (vertexIndexEquiv (packAngleTree t) i) j ↔ angularHalf t i j := by
  cases i with
  | inl i => rfl
  | inr i => exact actual_nodeHalf t i j

theorem nodeHalf_root_iff (t : AngleTree) (ht : positiveHead t) :
    nodeHalf t (nodeRootIndex (packAngleTree t).1) 0 ↔ incomingNonobtuse t := by
  cases t with
  | nil => rfl
  | node ab l r => exact headNonobtuse_incoming_iff ab ht

theorem actual_CutPair_angular (t : AngleTree) (v w : VertexIndex (packAngleTree t).1) (j k : Fin 3) :
    CutPair (.inl (packAngleTree t)) (vertexIndexEquiv (packAngleTree t) v) j
      (vertexIndexEquiv (packAngleTree t) w) k ↔
    indexedPaired (packAngleTree t).1 v j w k ∧ angularHalf t v j ∧ angularHalf t w k := by
  rw [CutPair,actual_Paired_indexed,actual_angularHalf,actual_angularHalf]

end WP.V5.Brownian.BC.ComponentCuts
