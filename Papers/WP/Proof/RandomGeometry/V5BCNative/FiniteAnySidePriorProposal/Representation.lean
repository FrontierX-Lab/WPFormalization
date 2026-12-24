import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.GraftedComplex
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.Objects
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.TriangleRegion

/-! Literal full original-Code versus full grafted-forest dictionary.
The only permitted chart changes are cyclic rotations of each fixed ideal
triangle and one common positive lambda gauge. No free geometry decoder,
metric, probability law or convergence appears in this definition. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteAnySidePriorProposal
open Common VertexRoot FiniteUniformRootMark MeasureTheory Set
open WP.V5.Brownian.BC.Geometry CyclicReroot

/-- The actual pairing of the complete finite forest after removing every
black stub and every child's artificial incoming root. -/
def forestPaired (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (j : Fin 3) (w : GraftVertex (finiteGraftedData d)) (k : Fin 3) : Prop :=
  (∃ (i l : InteriorIndex d.1), v = Sum.inl i ∧ w = Sum.inl l ∧
    Paired (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) j
      (patchVertex (finiteGraftedData d) l) k) ∨
  (∃ (p : BlackPort d.1) (a b : RealChildVertex (.inl (d.2.2 p))),
    v = Sum.inr ⟨p,a⟩ ∧ w = Sum.inr ⟨p,b⟩ ∧
    Paired (.inl (d.2.2 p)) a.val j b.val k) ∨
  (∃ (p : BlackPort d.1) (i : InteriorIndex d.1),
    v = Sum.inl i ∧ w = Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩ ∧
    k = 0 ∧ Paired (patchCode (finiteGraftedData d))
      (patchVertex (finiteGraftedData d) i) j (blackStub (finiteGraftedData d) p) 0) ∨
  (∃ (p : BlackPort d.1) (i : InteriorIndex d.1),
    w = Sum.inl i ∧ v = Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩ ∧
    j = 0 ∧ Paired (patchCode (finiteGraftedData d))
      (patchVertex (finiteGraftedData d) i) k (blackStub (finiteGraftedData d) p) 0)

/-- Actual lambda data of the whole finite graft: each child is multiplied
by the actual patch boundary lambda. Its artificial incoming lambda was 1. -/
def forestLambda (d : FiniteForestSeed) : GraftVertex (finiteGraftedData d) → LambdaTriple :=
  Sum.elim (fun i => vertexLambdas (patchCode (finiteGraftedData d))
      (patchVertex (finiteGraftedData d) i))
    (fun q => fun j =>
      incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) q.1) *
        vertexLambdas (.inl (d.2.2 q.1)) q.2.val j)

def forestLeaf (d : FiniteForestSeed) : GraftVertex (finiteGraftedData d) → Prop :=
  Sum.elim (fun i => IsLeaf (patchCode (finiteGraftedData d))
      (patchVertex (finiteGraftedData d) i))
    (fun q => IsLeaf (.inl (d.2.2 q.1)) q.2.val)

def turnSide (r : Fin 3) (j : Fin 3) : Fin 3 := (finRotate 3).symm^[r.val] j

def finiteMarkedVertex (q : MarkedCode) : Vertex (.inl (forgetMark q)) :=
  indexEquiv (forgetMark q) q.2.2.1

def finiteMarkedPort (q : MarkedCode) : Fin 3 :=
  ⟨q.2.2.2.1.val, lt_of_lt_of_le q.2.2.2.1.isLt (by
    cases q.2.2.1 <;> norm_num [indexDegree])⟩

def forestMarkedPort (d : FiniteForestSeed) : Fin 3 :=
  ⟨d.2.1.2.2.1.val, lt_of_lt_of_le d.2.1.2.2.1.isLt (by
    cases d.2.1.2.1 <;> norm_num [interiorDegree])⟩

/-- Exact full labelled-plane-tree representation, including ALL real
vertices, ALL black children, both orientations, selected corner and stored
ideal-triangle area point. Every pairing and every side lambda is tested. -/
def FiniteMarkedForestRepresents (q : MarkedCode) (d : FiniteForestSeed) : Prop :=
  BlobPatchCell d.1 d.2.1.1 ∧ forestLeafCount d = q.1.numLeaves + 1 ∧
  ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ),
    0 < gauge ∧
    (∀ v, IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v)) ∧
    (∀ v w j k, Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k)) ∧
    (∀ v j, forestLambda d (e v) (turnSide (r v) j) =
      gauge * vertexLambdas (.inl (forgetMark q)) v j) ∧
    e (finiteMarkedVertex q) = Sum.inl d.2.1.2.1 ∧
    turnSide (r (finiteMarkedVertex q)) (finiteMarkedPort q) = forestMarkedPort d ∧
    triangleCycle^[((r (finiteMarkedVertex q)).val)] q.2.2.2.2 = d.2.1.2.2.2

end WP.V5.Brownian.BC.FiniteAnySidePriorProposal
