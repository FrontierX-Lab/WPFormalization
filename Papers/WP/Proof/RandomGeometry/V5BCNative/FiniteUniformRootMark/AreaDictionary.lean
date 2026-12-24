import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.JointLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse

/-! The actual variable-shape mark samples the SAME normalized full area
on the original finite hyperbolic triangle quotient. No decoder or random
space is supplied as a field. Ordinary fixed gluing regularity stays explicit. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteUniformRootMark
open Common VertexRoot CyclicReroot MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

def indexedPoint {s : Shape} (m : Mark s) : Index s × Triangle := (m.1,m.2.2)

theorem measurable_indexedPoint (s : Shape) : Measurable (indexedPoint (s := s)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact measurable_const.prodMk measurable_snd

theorem attachCornerPoint_indexedPoint {s : Shape} (i : Index s) :
    (attachCornerPoint i).map indexedPoint=triangleProbability.map (fun z => (i,z)) := by
  let := uniformIndexCorner_probability i
  let := triangleProbability_probability
  rw [attachCornerPoint,Measure.map_map (measurable_indexedPoint s)
    (WP.V5.BC.measurable_sigma_inclusion i)]
  change ((uniformIndexCorner i).prod triangleProbability).map
    ((fun z : Triangle => (i,z)) ∘ Prod.snd)=_
  have hi : Measurable (fun z : Triangle => (i,z)) := measurable_const.prodMk measurable_id
  rw [←Measure.map_map hi measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul]

theorem markMeasure_indexedPoint (s : Shape) :
    (markMeasure s).map indexedPoint=(uniformIndex s).prod triangleProbability := by
  let := triangleProbability_probability
  ext A hA
  rw [Measure.map_apply (measurable_indexedPoint s) hA,markMeasure,
    Measure.bind_apply ((measurable_indexedPoint s) hA) (measurable_of_countable _).aemeasurable,
    Measure.prod_apply hA]
  apply lintegral_congr_ae
  filter_upwards [] with i
  have he := congrArg (fun μ : Measure (Index s × Triangle) => μ A) (attachCornerPoint_indexedPoint i)
  have hi : Measurable (fun z : Triangle => (i,z)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply (measurable_indexedPoint s) hA,
    Measure.map_apply hi hA] at he
  exact he

theorem uniformIndex_actualVertex (t : FiniteTree) :
    (uniformIndex t.1).map (indexEquiv t)=vertexUniform (.inl t) := by
  have hm : Measurable (indexEquiv t) := measurable_of_countable _
  have hd : (2*t.1.numLeaves : ℝ≥0∞)=(Nat.card (Vertex (.inl t)) : ℝ≥0∞) := by
    rw [actualFiniteVertex_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [uniformIndex,Measure.map_smul _ hm.aemeasurable,hd,vertexUniform]
  congr 1
  ext A hA
  rw [Measure.map_apply hm hA]
  have hs : (indexEquiv t).symm '' A=(indexEquiv t) ⁻¹' A := by
    ext i
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa only [mem_preimage,Equiv.apply_symm_apply] using hv
    · intro hi
      exact ⟨indexEquiv t i,hi,(indexEquiv t).symm_apply_apply i⟩
  rw [←hs]
  exact Measure.count_injective_image (indexEquiv t).symm.injective A

def actualVertexPoint (t : FiniteTree) (m : Mark t.1) : Vertex (.inl t) × Triangle :=
  (indexEquiv t m.1,m.2.2)

theorem measurable_actualVertexPoint (t : FiniteTree) : Measurable (actualVertexPoint t) :=
  ((measurable_of_countable (indexEquiv t)).prodMap measurable_id).comp (measurable_indexedPoint t.1)

theorem markMeasure_actualVertexPoint (t : FiniteTree) :
    (markMeasure t.1).map (actualVertexPoint t)=(vertexUniform (.inl t)).prod triangleProbability := by
  let := triangleProbability_probability
  change (markMeasure t.1).map ((Prod.map (indexEquiv t) id) ∘ indexedPoint)=_
  rw [←Measure.map_map ((measurable_of_countable (indexEquiv t)).prodMap measurable_id)
    (measurable_indexedPoint t.1),markMeasure_indexedPoint,
    ←Measure.map_prod_map _ _ (measurable_of_countable (indexEquiv t)) measurable_id,
    uniformIndex_actualVertex,Measure.map_id]

theorem indexDegree_actual (t : FiniteTree) (i : Index t.1) :
    degree (.inl t) (indexEquiv t i)=indexDegree i := by
  cases i with
  | inl i => rw [degree,show indexEquiv t (Sum.inl i)=vertexIndexEquiv t
      (vertexPartitionEquiv t.1 (Sum.inl i)) by rfl,actual_vertexAngles_cubic];rfl
  | inr i => rw [degree,show indexEquiv t (Sum.inr i)=vertexIndexEquiv t
      (vertexPartitionEquiv t.1 (Sum.inr i)) by rfl,actual_vertexAngles_leaf];rfl

def actualCornerPoint (t : FiniteTree) (m : Mark t.1) : VertexCorner (.inl t) × Triangle :=
  (⟨indexEquiv t m.1,Fin.cast (indexDegree_actual t m.1).symm m.2.1⟩,m.2.2)

def actualAreaPoint (t : FiniteTree) (R : RegularGluing (.inl t)) (m : Mark t.1) :
    GluedSurface (.inl t) R.metric := pieceMap (.inl t) R.metric (indexEquiv t m.1) m.2.2

/-- All original red triangles have their true area pi. The root sampling
retains the SAME quotient, ambient metric and unrenormalized area; only the
sampling probability is normalized, exactly as the source requires. -/
theorem actual_uniform_area_point (t : FiniteTree) (R : RegularGluing (.inl t)) :
    (markMeasure t.1).map (actualAreaPoint t R)=areaRootLaw (.inl t) R.metric := by
  have hm : Measurable (samplePiecePoint (.inl t) R.metric) :=
    measurable_from_prod_countable_right (fun v => (R.pieces_continuous v).measurable)
  rw [show actualAreaPoint t R=samplePiecePoint (.inl t) R.metric ∘ actualVertexPoint t by rfl,
    ←Measure.map_map hm (measurable_actualVertexPoint t),markMeasure_actualVertexPoint,
    triangleSamplingLaw_product (.inl t) R,←areaRoot_eq_triangleSampling (.inl t) R]

end WP.V5.Brownian.BC.FiniteUniformRootMark
