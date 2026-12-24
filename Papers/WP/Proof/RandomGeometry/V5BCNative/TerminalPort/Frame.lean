import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalStability.Prefix

/-! A literal single-black-port context in the existing coloured crop. All
other frontier leaves retain their complete original saved descendants. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPort
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability

inductive BlackContext where
  | hole
  | left (angles : ℝ×ℝ) (sibling : CroppedTree) (rest : BlackContext)
  | right (angles : ℝ×ℝ) (sibling : CroppedTree) (rest : BlackContext)

def BlackContext.fill : BlackContext → AngleTree → CroppedTree :=
  BlackContext.rec (fun t => .blackLeaf t)
    (fun ab sibling _ I t => .cubic ab (I t) sibling)
    (fun ab sibling _ I t => .cubic ab sibling (I t))

def BlackContext.address : BlackContext → List Bool :=
  BlackContext.rec [] (fun _ _ _ a => false::a) (fun _ _ _ a => true::a)

def blackPayloadAt : CroppedTree → List Bool → Option AngleTree :=
  CroppedTree.rec (fun _ => none)
    (fun t a => match a with | [] => some t | _::_ => none)
    (fun _ _ _ L R a => match a with
      | [] => none
      | false::a => L a
      | true::a => R a)

theorem blackPayloadAt_fill (b : BlackContext) (t : AngleTree) :
    blackPayloadAt (b.fill t) b.address=some t := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact ih
  | right ab sibling rest ih => exact ih

theorem blackPayloadAt_fill_other (b : BlackContext) (u v : AngleTree)
    (a : List Bool) (ha : a≠b.address) :
    blackPayloadAt (b.fill u) a=blackPayloadAt (b.fill v) a := by
  induction b generalizing a with
  | hole =>
    cases a with
    | nil => exact False.elim (ha rfl)
    | cons x a => rfl
  | left ab sibling rest ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      cases x with
      | false => exact ih a (fun h => ha (congrArg (false::·) h))
      | true => rfl
  | right ab sibling rest ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      cases x with
      | false => rfl
      | true => exact ih a (fun h => ha (congrArg (true::·) h))

theorem eraseBlack_fill (b : BlackContext) (u v : AngleTree) :
    eraseBlack (b.fill u)=eraseBlack (b.fill v) := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact congrArg (fun q => CroppedTree.cubic ab q (eraseBlack sibling)) ih
  | right ab sibling rest ih => exact congrArg (fun q => CroppedTree.cubic ab (eraseBlack sibling) q) ih

def BlackContext.restoreContext : BlackContext → Context :=
  BlackContext.rec .hole
    (fun ab sibling _ I => .left ab (restore sibling) I)
    (fun ab sibling _ I => .right ab (restore sibling) I)

theorem restore_fill (b : BlackContext) (t : AngleTree) :
    restore (b.fill t)=b.restoreContext.plug t := by
  induction b with
  | hole => rfl
  | left ab sibling rest ih => exact congrArg (fun q => BinaryTree.node ab q (restore sibling)) ih
  | right ab sibling rest ih => exact congrArg (fun q => BinaryTree.node ab (restore sibling) q) ih

end WP.V5.Brownian.BC.TerminalPort
