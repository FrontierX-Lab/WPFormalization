import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Crop

/-! Literal coloured crop with only the COMPLETE saved black-subtree payloads
forgotten for comparison. Red/black leaf colours, every retained angle and
all boundary positions remain. This is not a replacement geometric tree. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalStability
open Common WP.V5.Brownian.BC.Geometry ComponentPruning

def eraseBlack : CroppedTree → CroppedTree :=
  CroppedTree.rec .redLeaf (fun _ => .blackLeaf .nil)
    (fun ab _ _ L R => .cubic ab L R)

theorem eraseBlack_idempotent (c : CroppedTree) : eraseBlack (eraseBlack c)=eraseBlack c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr => exact congrArg₂ (CroppedTree.cubic ab) hl hr

theorem skeleton_eraseBlack (c : CroppedTree) : skeleton (eraseBlack c)=skeleton c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr => exact congrArg₂ (BinaryTree.node ab) hl hr

theorem retainedRedLeaves_eraseBlack (c : CroppedTree) :
    retainedRedLeaves (eraseBlack c)=retainedRedLeaves c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr => exact congrArg₂ (·+·) hl hr

theorem retainedCubics_eraseBlack (c : CroppedTree) :
    retainedCubics (eraseBlack c)=retainedCubics c := by
  induction c with
  | redLeaf => rfl
  | blackLeaf t => rfl
  | cubic ab l r hl hr =>
    change 1+retainedCubics (eraseBlack l)+retainedCubics (eraseBlack r)=_
    rw [hl,hr]
    rfl

end WP.V5.Brownian.BC.TerminalStability
