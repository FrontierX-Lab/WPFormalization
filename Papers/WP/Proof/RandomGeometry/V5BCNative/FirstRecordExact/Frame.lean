import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstHalfFactor.Observed

/-! Literal cut-parent frame. All saved siblings are the original complete
finite trees; no child root step is part of this frame. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.FirstRecordExact
open Common TerminalStability TerminalPort ComponentPruning FirstHalfFactor TerminalPortFinite
open WP.V5.Brownian.BC.Geometry

def siblingCrop (s : SpineStep) : CroppedTree :=
  let t := decode (sideTree s).1 (sideTree s).2
  if cutAt (finiteType s) t then .blackLeaf t else crop t

def extendFrame (s : SpineStep) (b : BlackContext) : BlackContext :=
  if s.1 then .left (continuationType s,finiteType s) (siblingCrop s) b
  else .right (finiteType s,continuationType s) (siblingCrop s) b

/-- Explicit Nat.rec, so no execution-only recursive helper is introduced. -/
def parentFrame : (i : ℕ) → PrefixData (i+1) → BlackContext :=
  Nat.rec (fun p => extendFrame (p 0) .hole)
    (fun _ rec p => extendFrame (p 0) (rec (fun j => p j.succ)))

theorem parentFrame_zero (p : PrefixData 1) : parentFrame 0 p=extendFrame (p 0) .hole := rfl

theorem parentFrame_succ (i : ℕ) (p : PrefixData (i+2)) :
    parentFrame (i+1) p=extendFrame (p 0) (parentFrame i (fun j => p j.succ)) := rfl

theorem extendFrame_address (s : SpineStep) (b : BlackContext) :
    (extendFrame s b).address=(!s.1)::b.address := by
  cases hb : s.1 <;> simp only [extendFrame,hb,Bool.false_eq_true,ite_false,ite_true,
    BlackContext.address,Bool.not_false,Bool.not_true]

theorem parentFrame_address (i : ℕ) (p : PrefixData (i+1)) :
    (parentFrame i p).address=List.ofFn (fun j => !(p j).1) := by
  induction i with
  | zero => rw [parentFrame_zero,extendFrame_address];rfl
  | succ i ih =>
    rw [parentFrame_succ,extendFrame_address,ih]
    conv_rhs => rw [List.ofFn_succ]

/-- The observed child starts at i+1 and includes its complete stored step. -/
def residualContext (i : ℕ) (p : PrefixData (i+2)) : Context :=
  actualContext 1 (fun _ => firstChildStep i p)

theorem residualContext_ne_hole (i : ℕ) (p : PrefixData (i+2)) :
    residualContext i p≠.hole := actualContext_ne_hole 0 _

theorem residualContext_plug (i : ℕ) (p : PrefixData (i+2)) (T : AngleTree) :
    (residualContext i p).plug T=fullChild i p T :=
  actualContext_plug_eq_graftPrefix 1 _ T

end WP.V5.Brownian.BC.FirstRecordExact
