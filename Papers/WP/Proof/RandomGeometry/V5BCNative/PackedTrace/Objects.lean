import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedFiniteChild.Partition

/-! A packed version of the SAME original BC labelled trace. Finite states
retain all original angle coordinates; infinite states are actual source
indices. The explicit cemetery is not silently normalized away. -/
noncomputable section
namespace WP.V5.Brownian.BC.PackedTrace
open Common
open WP.V5.Brownian.BC.Geometry

abbrev State := FiniteTree ⊕ ℕ
abbrev Outcome := Unit ⊕ (State × ℝ)

def finiteNext (b : Bool) (F : FiniteTree) : Outcome :=
  match F with
  | ⟨.nil,_⟩ => Sum.inl ()
  | ⟨.node () l r,x⟩ =>
    let ab := firstAngles l r x
    if b then Sum.inr (Sum.inl ⟨r,rightCoordinates l r x⟩,rightLabelIncrement ab.1 ab.2)
    else Sum.inr (Sum.inl ⟨l,leftCoordinates l r x⟩,leftLabelIncrement ab.1 ab.2)

def sourceNext (b : Bool) (q : Spine 0 × ℕ) : Outcome :=
  let s := q.1.val q.2
  let ab := spineAngles s
  let inc := if b then rightLabelIncrement ab.1 ab.2 else leftLabelIncrement ab.1 ab.2
  if b == !s.1 then Sum.inr (Sum.inr (q.2+1),inc)
  else Sum.inr (Sum.inl (sideTree s),inc)

def next (c : Code) (b : Bool) : State → Outcome :=
  Sum.elim (finiteNext b) (fun k => c.elim (fun _ => Sum.inl ()) (fun w => sourceNext b (w,k)))

def initial (c : Code) : State := c.elim Sum.inl (fun _ => Sum.inr 0)

def advance (c : Code) (b : Bool) : Outcome → Outcome :=
  Sum.elim (fun _ => Sum.inl ()) (fun q =>
    (next c b q.1).elim (fun _ => Sum.inl ()) (fun r => Sum.inr (r.1,q.2+r.2)))

/-- This is exactly the original finite-word left fold, including labels
and the absorbing cemetery. No function-valued recursion helper is added. -/
def run (c : Code) (path : List Bool) : Outcome :=
  path.foldl (fun state b => advance c b state) (Sum.inr (initial c,0))

/-- Literal inverse of the already fixed finite-coordinate packing. -/
def semanticState : State → TraceState :=
  Sum.elim (fun F => TraceState.finite (decode F.1 F.2)) TraceState.spine

def semanticOutcome : Outcome → Option (TraceState × ℝ) :=
  Sum.elim (fun _ => none) (fun q => some (semanticState q.1,q.2))

end WP.V5.Brownian.BC.PackedTrace
