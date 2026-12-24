import Papers.WP.Proof.Topology.FiniteGraph.CWPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section
open Set Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

def leftVertex (e : Edge (X := X)) : Vertex (X := X) :=
  Classical.choose (edge_endpoints_are_vertices e).1

def rightVertex (e : Edge (X := X)) : Vertex (X := X) :=
  Classical.choose (edge_endpoints_are_vertices e).2

lemma vertexPoint_left (e : Edge (X := X)) : vertexPoint (leftVertex e) = map 1 e (-1) :=
  Classical.choose_spec (edge_endpoints_are_vertices e).1

lemma vertexPoint_right (e : Edge (X := X)) : vertexPoint (rightVertex e) = map 1 e 1 :=
  Classical.choose_spec (edge_endpoints_are_vertices e).2

/-- The oriented characteristic path has the actual incident vertices as endpoints. -/
def orientedEdgePath (e : Edge (X := X)) :
    Path (vertexPoint (leftVertex e)) (vertexPoint (rightVertex e)) :=
  (edgePath e).cast (vertexPoint_left e) (vertexPoint_right e)

lemma orientedEdgePath_range (e : Edge (X := X)) :
    Set.range (orientedEdgePath e) = closedCell 1 e := edgePath_range e

variable [T2Space X] [PreconnectedSpace X]

/-- Choose connecting paths by actual CW connectedness. They are proved to
exist and are not an additional interface or hypothesis supplied by callers. -/
def vertexPath (x : X) (v : Vertex (X := X)) : Path x (vertexPoint v) :=
  (joined_of_cw_preconnected x (vertexPoint v)).somePath

def basedEdgeLoop (x : X) (e : Edge (X := X)) : Path x x :=
  (vertexPath x (leftVertex e)).trans
    ((orientedEdgePath e).trans (vertexPath x (rightVertex e)).symm)

def edgeGenerator (x : X) (e : Edge (X := X)) : FundamentalGroup X x :=
  Path.Homotopic.Quotient.mk (basedEdgeLoop x e)

/-- A homomorphism into the actual topological fundamental group.
Surjectivity is the remaining path-normalization obligation. -/
def edgeWordMap (x : X) : FreeGroup (Edge (X := X)) →* FundamentalGroup X x :=
  FreeGroup.lift (edgeGenerator x)

@[simp] lemma edgeWordMap_of (x : X) (e : Edge (X := X)) :
    edgeWordMap x (FreeGroup.of e) = edgeGenerator x e := by simp [edgeWordMap]

variable [CWComplex.Finite (univ : Set X)]

def candidateGenerators (x : X) : Finset (FundamentalGroup X x) := by
  classical
  letI : _root_.Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  letI : Fintype (Edge (X := X)) := Fintype.ofFinite _
  exact Finset.univ.image (edgeGenerator x)

lemma candidateGenerators_card_le (x : X) :
    (candidateGenerators x).card ≤ Nat.card (cell (univ : Set X) 1) := by
  classical
  letI : _root_.Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  letI : Fintype (Edge (X := X)) := Fintype.ofFinite _
  unfold candidateGenerators
  exact Finset.card_image_le.trans_eq (by
    rw [Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α := Edge (X := X))).symm)

lemma coe_candidateGenerators (x : X) :
    (candidateGenerators x : Set (FundamentalGroup X x)) = Set.range (edgeGenerator x) := by
  classical
  unfold candidateGenerators
  simp

end WP.Topology.FiniteGraphPI1
