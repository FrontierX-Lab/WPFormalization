import Papers.WP.Proof.Analysis.Cohomology.ComplexDiskInversion
import Papers.WP.Proof.Analysis.Cohomology.CurvaturePairing

noncomputable section
namespace WP.Geometry.ProjectiveDiskIntegral
open ProjectiveDeRham ProjectiveStokes MeasureTheory Set Metric

/-- The original global projective integral is exactly the sum of integrals over the
finite disk of radius R and the actual reciprocal-chart disk of radius 1/R. The equator
is counted in both closed disks but has Lebesgue measure zero. -/
theorem projectiveIntegral_two_disks (w : atlasForms 2) (R : ℝ) (hR : 0<R) :
    projectiveIntegral w =
      (∫ z in closedBall (0:ℂ) R,formDensity w false z) +
        ∫ z in closedBall (0:ℂ) R⁻¹,formDensity w true z := by
  rw [projectiveIntegral_eq_finite_chart,
    ←integral_add_compl measurableSet_closedBall (formDensity_finite_integrable w)]
  rw [exterior_integral_eq_inverse_disk (formDensity w false) (formDensity w true)
    (formDensity_overlap w) R hR]

theorem projectiveIntegral_two_unit_disks (w : atlasForms 2) :
    projectiveIntegral w =
      (∫ z in closedBall (0:ℂ) 1,formDensity w false z) +
        ∫ z in closedBall (0:ℂ) 1,formDensity w true z := by
  simpa only [inv_one] using projectiveIntegral_two_disks w 1 zero_lt_one

end WP.Geometry.ProjectiveDiskIntegral
