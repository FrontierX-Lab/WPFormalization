import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.GluedSurface

/-! A measured consequence of the actual triangle carrier. All statements
refer to the same glued area, not to an independent sampling probability. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Geometry

def triangleSamplingLaw (c : Code) (h : ChainMetricRegularity c) :
    Measure (GluedSurface c h) :=
  (Nat.card (Vertex c) : ℝ≥0∞)⁻¹ •
    Measure.sum (fun v : Vertex c => triangleProbability.map (pieceMap c h v))

def vertexUniform (c : Code) : Measure (Vertex c) :=
  (Nat.card (Vertex c) : ℝ≥0∞)⁻¹ • Measure.count

def samplePiecePoint (c : Code) (h : ChainMetricRegularity c) :
    Vertex c × Triangle → GluedSurface c h := fun q => pieceMap c h q.1 q.2

theorem triangleSamplingLaw_product (c : Code) (R : RegularGluing c)
    [Fintype (Vertex c)] :
    ((vertexUniform c).prod triangleProbability).map (samplePiecePoint c R.metric) =
      triangleSamplingLaw c R.metric := by
  have hm : Measurable (samplePiecePoint c R.metric) :=
    measurable_from_prod_countable_right (fun v => (R.pieces_continuous v).measurable)
  letI := triangleProbability_probability
  rw [vertexUniform, Measure.prod_smul_left, Measure.map_smul _ hm.aemeasurable,
    triangleSamplingLaw]
  congr 1
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), lintegral_count,
    Measure.sum_apply _ hs]
  apply tsum_congr
  intro v
  exact (Measure.map_apply (R.pieces_continuous v).measurable hs).symm

theorem gluedArea_mass (c : Code) (R : RegularGluing c) [Fintype (Vertex c)] :
    gluedArea c R.metric univ =
      (Nat.card (Vertex c) : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
  rw [gluedArea, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply (R.pieces_continuous _).measurable MeasurableSet.univ,
    preimage_univ, triangleArea_mass, tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Uniform among actual vertices, then uniform actual H² area in the
corresponding triangle, equals normalized unrenormalized quotient area.
This is an actual proof, conditional only on ordinary gluing regularity and
finiteness of the literal incidence carrier. -/
theorem areaRoot_eq_triangleSampling (c : Code) (R : RegularGluing c)
    [Fintype (Vertex c)] :
    areaRootLaw c R.metric = triangleSamplingLaw c R.metric := by
  classical
  have hi : ((Nat.card (Vertex c) : ℝ≥0∞) * ENNReal.ofReal Real.pi)⁻¹ =
      (Nat.card (Vertex c) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal Real.pi)⁻¹ :=
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl (ENNReal.natCast_ne_top _))
  rw [areaRootLaw, gluedArea_mass c R, hi, triangleSamplingLaw, ← smul_smul]
  congr 1
  ext s hs
  rw [Measure.smul_apply, gluedArea, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  simp_rw [triangleProbability,
    Measure.map_smul _ (R.pieces_continuous _).measurable.aemeasurable, Measure.smul_apply]
  exact (ENNReal.tsum_mul_left).symm

theorem areaRoot_probability (c : Code) (R : RegularGluing c)
    [Fintype (Vertex c)] : IsProbabilityMeasure (areaRootLaw c R.metric) := by
  letI : Nonempty (Vertex c) := ⟨rootVertex c⟩
  have hp : 0 < (Nat.card (Vertex c) : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
    have hc : 0 < Nat.card (Vertex c) := Nat.card_pos
    exact ENNReal.mul_pos (by exact_mod_cast (ne_of_gt hc))
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
  constructor
  rw [areaRootLaw, Measure.smul_apply, gluedArea_mass c R]
  exact ENNReal.inv_mul_cancel (ne_of_gt hp) (by finiteness)

/-- The literal geometric size table, once the elementary address-enumeration
bridge has been supplied: N nonroot leaves, N+1 total leaves, N+2 cusps,
2N triangles, physical area 2πN. No asymptotic index shift occurs. -/
theorem finite_area_of_vertex_card (t : FiniteTree) (R : RegularGluing (.inl t))
    [Fintype (Vertex (.inl t))]
    (hc : Nat.card (Vertex (.inl t)) = 2 * t.1.numLeaves) :
    gluedArea (.inl t) R.metric univ = ENNReal.ofReal (2 * Real.pi * (t.1.numLeaves : ℝ)) := by
  rw [gluedArea_mass (.inl t) R, hc]
  rw [show (2 * Real.pi * (t.1.numLeaves : ℝ)) =
    ((2 * t.1.numLeaves : ℕ) : ℝ) * Real.pi by push_cast; ring]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end WP.V5.Brownian.BC.Geometry
