import Papers.WP.Proof.Local.BallBorel.RestrictedArea

/-! Exact set-predicate transport from the explicit ambient ball to the
native metric ball. No metric or area is changed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

/-- Equal subsets with the same ambient metric have the literal identity
isometry, keeping every point including null geometry. -/
def setCongrIsometry {X : Type*} [PseudoMetricSpace X] {s t : Set X} (h : s = t) :
    s ≃ᵢ t where
  toEquiv := Set.equivOfEq h
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    rfl

@[simp] theorem setCongrIsometry_val {X : Type*} [PseudoMetricSpace X]
    {s t : Set X} (h : s = t) (x : s) : (setCongrIsometry h x).val = x.val := rfl

theorem setCongrIsometry_measure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {s t : Set X} (h : s = t) (mu : Measure X) :
    (mu.comap (Subtype.val : s → X)).map (setCongrIsometry h) =
      mu.comap (Subtype.val : t → X) := by
  subst t
  change (mu.comap (Subtype.val : s → X)).map id = _
  exact Measure.map_id

theorem setCongrIsometry_measurableEmbedding {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {s t : Set X} (h : s = t) :
    MeasurableEmbedding (setCongrIsometry h) := by
  subst t
  exact MeasurableEmbedding.id

/-- Native and explicit ambient ball carriers agree on the actual quotient. -/
def nativeBallIsometry (C : QuotientClassicalGeometry) (Gamma : SurfaceGroup) (r : ℝ) :
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    Metric.closedBall (root Gamma) r ≃ᵢ ambientClosedBall Gamma r := by
  letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  exact setCongrIsometry (native_closedBall_eq Gamma (C.geometry Gamma) r)

theorem nativeBallIsometry_measure (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (r : ℝ) :
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    ((area Gamma).comap (Subtype.val : Metric.closedBall (root Gamma) r → OrbitSurface Gamma)).map
      (nativeBallIsometry C Gamma r) = ambientBallArea Gamma r := by
  let := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  exact setCongrIsometry_measure (native_closedBall_eq Gamma (C.geometry Gamma) r) (area Gamma)

/-- The full actual native closed-ball isometry induced by deck inclusion. -/
def nativeBallCoverIsometry (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    letI := metricSpaceFromSpecification H (C.geometry H)
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    Metric.closedBall (root H) r ≃ᵢ Metric.closedBall (root Gamma) r := by
  letI := metricSpaceFromSpecification H (C.geometry H)
  letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  exact ((nativeBallIsometry C H r).trans (ballCoverIsometry C H Gamma hHG r hshort)).trans
    (nativeBallIsometry C Gamma r).symm

@[simp] theorem nativeBallCoverIsometry_val (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    letI := metricSpaceFromSpecification H (C.geometry H)
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    ∀ x : Metric.closedBall (root H) r,
      (nativeBallCoverIsometry C H Gamma hHG r hshort x).val =
        subgroupProjection H Gamma hHG x.val := fun _ => rfl

end WP.V5.Local.BallBorel
