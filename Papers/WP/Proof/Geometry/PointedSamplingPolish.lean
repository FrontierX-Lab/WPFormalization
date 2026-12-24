import Papers.WP.Proof.Geometry.PointedSamplingComplete
import Papers.WP.Proof.Geometry.PointedSamplingReconstruct
import Papers.WP.Proof.Geometry.Sampling.Forward

/-! The original support quotient is Polish in its ball-generated pointed GP topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

theorem gp_zero_support (X Y : PolishPointedProbability)
    (h : compactGP X.toPointedMeasured Y.toPointedMeasured = 0) :
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  apply deterministic
  intro k
  let _ : IsProbabilityMeasure (finiteSampleLaw X k) := by unfold finiteSampleLaw; infer_instance
  let _ : IsProbabilityMeasure (finiteSampleLaw Y k) := by unfold finiteSampleLaw; infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hd : Tendsto (fun _ : ℕ => compactGP X.toPointedMeasured Y.toPointedMeasured)
      atTop (𝓝 0) := h ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (gp_implies_weak (fun _ => X) Y hd k f)

theorem class_zero (x y : PointedProbabilityClass)
    (h : pointedProbabilityGPDistance x y = 0) : x = y := by
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  obtain ⟨Y,rfl⟩ := Quot.exists_rep y
  exact Quot.sound (gp_zero_support X Y ((representative_dist X Y).symm.trans h))

@[instance_reducible] def probabilityClassMetric : MetricSpace PointedProbabilityClass :=
  let hs : ∀ x, pointedProbabilityGPDistance x x = 0 :=
    fun x => (class_dist x x).trans (dist_self _)
  let hc : ∀ x y, pointedProbabilityGPDistance x y = pointedProbabilityGPDistance y x :=
    fun x y => by rw [class_dist,class_dist,dist_comm]
  let ht : ∀ x y z, pointedProbabilityGPDistance x z ≤
      pointedProbabilityGPDistance x y + pointedProbabilityGPDistance y z :=
    fun x y z => by simp only [class_dist]; exact dist_triangle _ _ _
  @MetricSpace.replaceTopology PointedProbabilityClass inferInstance
    (CompactProper.distanceMetric pointedProbabilityGPDistance hs hc ht class_zero)
    (CompactProper.distanceMetric_topology pointedProbabilityGPDistance hs hc ht class_zero)

theorem probability_class_metric_dist (x y : PointedProbabilityClass) :
    (letI := probabilityClassMetric; dist x y) = pointedProbabilityGPDistance x y := rfl

theorem pointed_probability_polish : PolishSpace PointedProbabilityClass := by
  let _ : MetricSpace PointedProbabilityClass := probabilityClassMetric
  have h : Isometry intoGP := Isometry.of_dist_eq fun x y => (class_dist x y).symm
  let _ : PolishSpace (range intoGP) := range_polish
  exact h.isometryEquivOnRange.toHomeomorph.isClosedEmbedding.polishSpace

end WP.V5.MeasuredGeometry.Sampling
