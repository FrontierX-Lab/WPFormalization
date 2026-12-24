import Papers.WP.Proof.Local.BallBorel.BallArea

/-! The actual natural map of ambient closed balls is a bijective isometry.
This uses the existing specified literal quotient metric, not a replacement
ball metric. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

/-- The inclusion-induced natural map restricted to actual closed balls. -/
def ballCoverMap (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group)
    (r : ℝ) : ambientClosedBall H r → ambientClosedBall Gamma r :=
  fun x => ⟨subgroupProjection H Gamma hHG x.val,
    subgroupProjection_ball_mapsTo H Gamma hHG r x.property⟩

theorem ballCoverMap_bijective (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    Function.Bijective (ballCoverMap H Gamma hHG r) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact subgroupProjection_ball_injective C H Gamma hHG r hshort x.property y.property
      (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx, hxy⟩ := subgroupProjection_ball_surjective C H Gamma hHG r y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

def ballCoverEquiv (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    ambientClosedBall H r ≃ ambientClosedBall Gamma r :=
  Equiv.ofBijective (ballCoverMap H Gamma hHG r)
    (ballCoverMap_bijective C H Gamma hHG r hshort)

def ballCoverIsometry (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    letI := metricSpaceFromSpecification H (C.geometry H)
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    ambientClosedBall H r ≃ᵢ ambientClosedBall Gamma r := by
  letI := metricSpaceFromSpecification H (C.geometry H)
  letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  refine { toEquiv := ballCoverEquiv C H Gamma hHG r hshort, isometry_toFun := ?_ }
  apply Isometry.of_dist_eq
  intro x y
  change dist (subgroupProjection H Gamma hHG x.val)
    (subgroupProjection H Gamma hHG y.val) = dist x.val y.val
  rw [installed_dist_eq Gamma (C.geometry Gamma), installed_dist_eq H (C.geometry H)]
  exact subgroupProjection_ball_distance C H Gamma hHG r hshort x.val y.val
    x.property y.property

@[simp] theorem ballCoverIsometry_apply (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group)
    (x : ambientClosedBall H r) :
    (ballCoverIsometry C H Gamma hHG r hshort x).val =
      subgroupProjection H Gamma hHG x.val := rfl

theorem measurableSet_ambientClosedBall (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (r : ℝ) : MeasurableSet (ambientClosedBall Gamma r) := by
  let := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  apply IsClosed.measurableSet
  rw [← native_closedBall_eq Gamma (C.geometry Gamma) r]
  have hcl := @isClosed_closedBall (OrbitSurface Gamma)
    (metricSpaceFromSpecification Gamma (C.geometry Gamma)).toPseudoMetricSpace
    (root Gamma) r
  exact Eq.mp (congrArg (fun t : TopologicalSpace (OrbitSurface Gamma) =>
    @IsClosed (OrbitSurface Gamma) t (Metric.closedBall (root Gamma) r))
      (quotient_native_topology Gamma (C.geometry Gamma))) hcl

end WP.V5.Local.BallBorel
