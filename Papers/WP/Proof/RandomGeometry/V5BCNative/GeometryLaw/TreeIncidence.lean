import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.Triangle

/-! One common literal incidence carrier for the existing finite angle trees
and the existing strict one-spine BC trajectories. false means LEFT. -/
noncomputable section
namespace WP.V5.Brownian.BC.Geometry
open Common

abbrev AngleTree := BinaryTree (ℝ × ℝ)
abbrev Code := FiniteTree ⊕ Spine 0

inductive TraceState where
  | finite (t : AngleTree)
  | spine (index : ℕ)

def initialState : Code → TraceState
  | .inl t => .finite (decode t.1 t.2)
  | .inr _ => .spine 0

def spineAngles (s : SpineStep) : ℝ × ℝ :=
  if s.1 then (continuationType s, finiteType s) else (finiteType s, continuationType s)

def nodeAngles (c : Code) : TraceState → Option (ℝ × ℝ)
  | .finite .nil => none
  | .finite (.node ab _ _) => some ab
  | .spine k => match c with
    | .inl _ => none
    | .inr w => some (spineAngles (w.val k))

def nextState (c : Code) (right : Bool) : TraceState → Option (TraceState × ℝ)
  | .finite .nil => none
  | .finite (.node ab l r) =>
    if right then some (.finite r, rightLabelIncrement ab.1 ab.2)
    else some (.finite l, leftLabelIncrement ab.1 ab.2)
  | .spine k => match c with
    | .inl _ => none
    | .inr w =>
      let s := w.val k
      let ab := spineAngles s
      let inc := if right then rightLabelIncrement ab.1 ab.2
                 else leftLabelIncrement ab.1 ab.2
      if right == !s.1 then some (.spine (k+1), inc)
      else some (.finite (decode (sideTree s).1 (sideTree s).2), inc)

/-- The list fold follows the actual stored children and accumulates their
actual sine-ratio label increments. No extension to a free infinite tree. -/
def trace (c : Code) (path : List Bool) : Option (TraceState × ℝ) :=
  path.foldl (fun state b => state.bind (fun q =>
    (nextState c b q.1).map (fun r => (r.1, q.2 + r.2))))
    (some (initialState c, 0))

def ValidAddress (c : Code) (path : List Bool) : Prop := (trace c path).isSome

/-- none is the implicit incoming root leaf. some [] is its adjacent tree
vertex. All other vertices are derived from actual valid child addresses. -/
abbrev Vertex (c : Code) := {p : Option (List Bool) //
  match p with | none => True | some path => ValidAddress c path}

def rootVertex (c : Code) : Vertex c := ⟨none, trivial⟩
def addressVertex (c : Code) (p : List Bool) (h : ValidAddress c p) : Vertex c := ⟨some p, h⟩

def vertexAngles (c : Code) (v : Vertex c) : Option (ℝ × ℝ) :=
  v.val.bind (fun p => (trace c p).bind (fun q => nodeAngles c q.1))

def incomingLabel (c : Code) (v : Vertex c) : ℝ :=
  ((v.val.bind (trace c)).map Prod.snd).getD 0

def incomingLambda (c : Code) (v : Vertex c) : ℝ :=
  Real.exp (incomingLabel c v / 2)

def vertexLambdas (c : Code) (v : Vertex c) : LambdaTriple := fun j =>
  let L := incomingLambda c v
  match vertexAngles c v with
  | none => L
  | some ab => if j = 0 then L
    else if j = 1 then L * Real.sin ab.1 / Real.sin (ab.1 + ab.2)
    else L * Real.sin ab.2 / Real.sin (ab.1 + ab.2)

def vertexCentre (c : Code) (v : Vertex c) (j : Fin 3) : ℝ :=
  match vertexAngles c v with
  | none => 0
  | some _ => sideCentre (vertexLambdas c v) j

def vertexOriginLength (c : Code) (v : Vertex c) : ℝ :=
  match vertexAngles c v with
  | none => foldedLeafOriginLength (incomingLambda c v)
  | some _ => cubicOriginLength (vertexLambdas c v)

/-- Edges are the incoming edges of actual addresses, including []. -/
abbrev Edge (c : Code) := {p : List Bool // ValidAddress c p}

/-- This completely explicit relation is used by the gluing definition:
the incoming root edge joins the two side-0's; a LEFT/RIGHT child joins its
side 0 to its parent's side 1/2. No chosen graph decoder occurs. -/
def AdjacentSides (c : Code) (v : Vertex c) (j : Fin 3)
    (w : Vertex c) (k : Fin 3) : Prop :=
  k = 0 ∧ ∃ p : List Bool, w.val = some p ∧
    ((p = [] ∧ v.val = none ∧ j = 0) ∨
     ∃ q : List Bool, ∃ b : Bool, p = q ++ [b] ∧ v.val = some q ∧
       j = (if b then 2 else 1))

def IsLeaf (c : Code) (v : Vertex c) : Prop := vertexAngles c v = none

end WP.V5.Brownian.BC.Geometry
