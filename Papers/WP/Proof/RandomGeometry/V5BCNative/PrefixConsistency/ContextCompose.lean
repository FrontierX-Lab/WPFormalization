import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.ActualFinitePrefix
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace WP.V5.Brownian.BC.PrefixConsistency
open Common
universe u

/-- Literal context composition at the existing single terminal hole. All
side trees and their original ordered marks are retained. -/
def contextCompose {α : Type u} (c d : WP.V5.BC.PrefixContext α) : WP.V5.BC.PrefixContext α :=
  WP.V5.BC.PrefixContext.rec d
    (fun a s _ C => .left a s C) (fun a s _ C => .right a s C) c

theorem contextCompose_hole {α : Type u} (d : WP.V5.BC.PrefixContext α) :
    contextCompose .hole d = d := rfl

theorem contextCompose_left {α : Type u} (a : α) (s : BinaryTree α) (c d : WP.V5.BC.PrefixContext α) :
    contextCompose (.left a s c) d = .left a s (contextCompose c d) := rfl

theorem contextCompose_right {α : Type u} (a : α) (s : BinaryTree α) (c d : WP.V5.BC.PrefixContext α) :
    contextCompose (.right a s c) d = .right a s (contextCompose c d) := rfl

theorem contextCompose_plug {α : Type u} (c d : WP.V5.BC.PrefixContext α) (t : BinaryTree α) :
    (contextCompose c d).plug t = c.plug (d.plug t) := by
  induction c with
  | hole => rfl
  | left a s c ih => exact congrArg (fun t => BinaryTree.node a t s) ih
  | right a s c ih => exact congrArg (fun t => BinaryTree.node a s t) ih

theorem contextCompose_depth {α : Type u} (c d : WP.V5.BC.PrefixContext α) :
    (contextCompose c d).depth = c.depth+d.depth := by
  induction c with
  | hole => simp [contextCompose_hole,WP.V5.BC.PrefixContext.depth]
  | left a s c ih => simp only [contextCompose_left,WP.V5.BC.PrefixContext.depth,ih];omega
  | right a s c ih => simp only [contextCompose_right,WP.V5.BC.PrefixContext.depth,ih];omega

theorem contextCompose_offset {α : Type u} (c d : WP.V5.BC.PrefixContext α) :
    (contextCompose c d).offset = c.offset+d.offset := by
  induction c with
  | hole => simp [contextCompose_hole,WP.V5.BC.PrefixContext.offset]
  | left a s c ih => exact ih
  | right a s c ih => simp only [contextCompose_right,WP.V5.BC.PrefixContext.offset,ih];omega

theorem contextCompose_embedTip {α : Type u} (c d : WP.V5.BC.PrefixContext α)
    (t : BinaryTree α) (j : Fin t.numLeaves) :
    (contextCompose c d).embedTip t j =
      Fin.cast (congrArg BinaryTree.numLeaves (contextCompose_plug c d t)).symm
        (c.embedTip (d.plug t) (d.embedTip t j)) := by
  apply Fin.ext
  simp only [WP.V5.BC.PrefixContext.embedTip_val,Fin.val_cast,contextCompose_offset]
  omega

end WP.V5.Brownian.BC.PrefixConsistency
