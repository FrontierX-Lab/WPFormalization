import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.TreeIncidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.HeadLambdas
import Mathlib.Logic.Relation

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Geometry
set_option linter.style.nameCheck false in
instance instMeasurableSpaceVertex__out (c : Code) : MeasurableSpace (Vertex c) := ⊤
set_option linter.style.nameCheck false in
instance instMeasurableSingletonClassVertex__out (c : Code) : MeasurableSingletonClass (Vertex c) := ⟨fun _ => trivial⟩
end WP.V5.Brownian.BC.Geometry
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def Paired (c : Code) (v : Vertex c) (j : Fin 3) (w : Vertex c) (k : Fin 3) : Prop :=
  AdjacentSides c v j w k ∨ AdjacentSides c w k v j

def NonobtuseHalf (c : Code) (v : Vertex c) (j : Fin 3) : Prop :=
  match vertexAngles c v with
  | none => True
  | some _ =>
    let L := vertexLambdas c v
    0 ≤ L (j+1) ^ 2 + L (j+2) ^ 2 - L j ^ 2

/-- Both opposite Euclidean angles are nonobtuse, exactly the condition
printed in BC §4.2. A leaf is the permitted trivial red blob on the other
side when its incident tree edge is cut. Equality boundaries are retained. -/
def CutPair (c : Code) (v : Vertex c) (j : Fin 3) (w : Vertex c) (k : Fin 3) : Prop :=
  Paired c v j w k ∧ NonobtuseHalf c v j ∧ NonobtuseHalf c w k

def NoncutNeighbours (c : Code) (v w : Vertex c) : Prop :=
  ∃ j k : Fin 3, Paired c v j w k ∧ ¬ (NonobtuseHalf c v j ∧ NonobtuseHalf c w k)

def blobSetoid (c : Code) : Setoid (Vertex c) := Relation.EqvGen.setoid (NoncutNeighbours c)
def Blob (c : Code) := Quotient (blobSetoid c)

instance (c : Code) : MeasurableSpace (Blob c) := ⊤
instance (c : Code) : MeasurableSingletonClass (Blob c) := ⟨fun _ => trivial⟩
instance (c : Code) [Countable (Vertex c)] : Countable (Blob c) :=
  Quotient.countable
instance (c : Code) [Finite (Vertex c)] : Finite (Blob c) := Quotient.finite _

def blobProjection (c : Code) : Vertex c → Blob c := Quotient.mk _

theorem blobProjection_surjective (c : Code) : Function.Surjective (blobProjection c) :=
  Quotient.mk_surjective

theorem measurable_blobProjection (c : Code) [Countable (Vertex c)] :
    Measurable (blobProjection c) := measurable_of_countable _

theorem blobProjection_eq_iff (c : Code) (v w : Vertex c) :
    blobProjection c v = blobProjection c w ↔ Relation.EqvGen (NoncutNeighbours c) v w :=
  Quotient.eq

abbrev BlobVertices (c : Code) (b : Blob c) := {v : Vertex c // blobProjection c v = b}
abbrev BlobLeaves (c : Code) (b : Blob c) :=
  {v : Vertex c // blobProjection c v = b ∧ IsLeaf c v}
abbrev BlobCubicVertices (c : Code) (b : Blob c) :=
  {v : Vertex c // blobProjection c v = b ∧ ¬ IsLeaf c v}

/-- The actual cut-edge ports leaving this actual component. The outside
endpoint is not retained as a red vertex of the component. -/
abbrev BoundaryPort (c : Code) (b : Blob c) :=
  {q : Vertex c × Fin 3 // blobProjection c q.1 = b ∧
    ∃ (w : Vertex c) (k : Fin 3), CutPair c q.1 q.2 w k ∧ blobProjection c w ≠ b}

def blackDegree (c : Code) (b : Blob c) : ℕ := Nat.card (BoundaryPort c b)
def redLeafCount (c : Code) (b : Blob c) : ℕ := Nat.card (BlobLeaves c b)
def blackRedDegree (c : Code) (b : Blob c) : ℕ := blackDegree c b + redLeafCount c b
def associatedVertexCount (c : Code) (b : Blob c) : ℕ := Nat.card (BlobVertices c b)

end WP.V5.Brownian.BC.VertexRoot

namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry

def treeChild (right : Bool) : AngleTree → Option AngleTree
  | .nil => none
  | .node _ l r => some (if right then r else l)

def treeAfter (t : AngleTree) (path : List Bool) : Option AngleTree :=
  path.foldl (fun state b => state.bind (treeChild b)) (some t)

def treeRootAngles : AngleTree → Option (ℝ × ℝ)
  | .nil => none
  | .node ab _ _ => some ab

def finiteStateTree : TraceState → Option AngleTree
  | .finite t => some t
  | .spine _ => none

def projectTraceTree (state : Option (TraceState × ℝ)) : Option AngleTree :=
  state.bind (fun q => finiteStateTree q.1)

theorem projectTraceTree_step (t : FiniteTree) (b : Bool) (state : Option (TraceState × ℝ)) :
    projectTraceTree (state.bind (fun q => (nextState (.inl t) b q.1).map
      (fun r => (r.1,q.2+r.2)))) = (projectTraceTree state).bind (treeChild b) := by
  cases state with
  | none => rfl
  | some q =>
    rcases q with ⟨st,label⟩
    cases st with
    | spine k => rfl
    | finite a => cases a <;> cases b <;> rfl

theorem projectTraceTree_trace (t : FiniteTree) (path : List Bool) :
    projectTraceTree (trace (.inl t) path) = treeAfter (decode t.1 t.2) path := by
  have hf : ∀ (p : List Bool) (state : Option (TraceState × ℝ)),
      projectTraceTree (p.foldl (fun state b => state.bind (fun q =>
        (nextState (.inl t) b q.1).map (fun r => (r.1,q.2+r.2)))) state) =
      p.foldl (fun state b => state.bind (treeChild b)) (projectTraceTree state) := by
    intro p
    induction p with
    | nil => intro state; rfl
    | cons b p ih =>
      intro state
      simp only [List.foldl_cons]
      rw [ih,projectTraceTree_step]
  rw [trace,hf,treeAfter]
  rfl

theorem nodeAngles_projectTraceTree (t : FiniteTree) (state : Option (TraceState × ℝ)) :
    state.bind (fun q => nodeAngles (.inl t) q.1) =
      (projectTraceTree state).bind treeRootAngles := by
  cases state with
  | none => rfl
  | some q =>
    rcases q with ⟨st,label⟩
    cases st with
    | spine k => rfl
    | finite a => cases a <;> rfl

end WP.V5.Brownian.BC.CyclicReroot
