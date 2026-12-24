import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobVertexPartition
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.AreaSampling
import Papers.WP.Proof.RandomGeometry.V5BCFiniteDefinitions

/-! Literal actual finite red-vertex/corner/area-point marks, indexed by
shape independently of the continuous angle coordinates. All vertices are
sampled uniformly; cubic vertices have three corners and leaves one. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteUniformRootMark
open Common VertexRoot CyclicReroot MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

abbrev Index (s : Shape) := CubicIndex s ⊕ LeafIndex s
instance index_fintype (s : Shape) : Fintype (Index s) := by unfold Index;infer_instance
instance index_measurableSpace (s : Shape) : MeasurableSpace (Index s) := ⊤
instance index_measurableSingleton (s : Shape) : MeasurableSingletonClass (Index s) := ⟨fun _ => trivial⟩

def indexDegree {s : Shape} : Index s → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)
abbrev Mark (s : Shape) := Σ i : Index s,Fin (indexDegree i) × Triangle
abbrev MarkedCode := Σ s : Shape,Coordinates s × Mark s

def indexEquiv (t : FiniteTree) : Index t.1 ≃ Vertex (.inl t) :=
  (vertexPartitionEquiv t.1).trans (vertexIndexEquiv t)

theorem index_card (s : Shape) : Nat.card (Index s)=2*s.numLeaves := by
  rw [Nat.card_congr (vertexPartitionEquiv s),vertexIndex_card]

def uniformIndex (s : Shape) : Measure (Index s) :=
  (2*s.numLeaves : ℝ≥0∞)⁻¹ • Measure.count

def uniformIndexCorner {s : Shape} (i : Index s) : Measure (Fin (indexDegree i)) :=
  (indexDegree i : ℝ≥0∞)⁻¹ • Measure.count

def attachCornerPoint {s : Shape} (i : Index s) : Measure (Mark s) :=
  ((uniformIndexCorner i).prod triangleProbability).map (Sigma.mk i)

def markMeasure (s : Shape) : Measure (Mark s) := (uniformIndex s).bind attachCornerPoint

def attachMark (t : FiniteTree) : Measure MarkedCode :=
  (markMeasure t.1).map (fun m => ⟨t.1,(t.2,m)⟩)

def markedCodeLaw (θ : ℝ) (N : ℕ) : Measure MarkedCode :=
  (fixedSizeTreeMeasure θ N).bind attachMark

def forgetMark (q : MarkedCode) : FiniteTree := ⟨q.1,q.2.1⟩

end WP.V5.Brownian.BC.FiniteUniformRootMark
