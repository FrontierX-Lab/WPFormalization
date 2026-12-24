import Papers.WP.Proof.Geometry.HyperplaneMetricContinuity
import Papers.WP.Proof.Geometry.FubiniStudyCovariant
import Papers.WP.Proof.Geometry.FubiniStudyCurvature
import Papers.WP.Proof.Geometry.FubiniStudyMeasure

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Complex MeasureTheory
open scoped ContDiff ComplexConjugate WP.Geometry.FubiniStudy

lemma pointPatch_mem_lineChart (i : Bool) (z : ℂ) :
    pointPatch i z∈(lineChart i).source := by
  rw [lineChart_source]
  exact ⟨z,rfl⟩

/-- An actual fiber-valued section over a projective coordinate patch. -/
def hyperplaneLocalSection (i : Bool) (s : ℂ → ℂ) (z : ℂ) :
    HyperplaneFiber (pointPatch i z) :=
  (hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).symm (s z)

lemma hyperplaneLocalSection_pairing (i : Bool) (s t : ℂ → ℂ) (z : ℂ) :
    hyperplanePairing (pointPatch i z) (hyperplaneLocalSection i s z)
      (hyperplaneLocalSection i t z)=framePairing z (s z) (t z) := by
  rw [hyperplanePairing_eq_chart i _ (pointPatch_mem_lineChart i z),
    hyperplaneLocalSection,hyperplaneLocalSection]
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    lineChart_pointPatch]

/-- The local covariant derivative is compatible with the concrete metric on
these actual O(1) fibers, for arbitrary differentiable local sections. -/
lemma actual_hyperplane_connection_metric (i : Bool) (s t : ℂ → ℂ) (z v : ℂ)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun w => hyperplanePairing (pointPatch i w)
      (hyperplaneLocalSection i s w) (hyperplaneLocalSection i t w)) z v =
    hyperplanePairing (pointPatch i z)
      (hyperplaneLocalSection i (fun w => localCovariantDerivative s w v) z)
      (hyperplaneLocalSection i t z)+
    hyperplanePairing (pointPatch i z) (hyperplaneLocalSection i s z)
      (hyperplaneLocalSection i (fun w => localCovariantDerivative t w v) z) := by
  simp_rw [hyperplaneLocalSection_pairing]
  exact localCovariantDerivative_metric s t z v hs ht

/-- The probability measure lives on the same actual projective line. -/
lemma same_projective_space_probability :
    IsProbabilityMeasure (projectiveFSMeasure : Measure PLine) := inferInstance

lemma same_projective_space_infinity_mass :
    (projectiveFSMeasure : Measure PLine) {OnePoint.infty}=0 := projectiveFSMeasure_infty

end WP.Geometry.FubiniStudy
