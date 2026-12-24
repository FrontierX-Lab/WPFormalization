import Papers.WP.Proof.Analysis.Cohomology.RealCurvature

/-! Actual real integration on the genuine real-valued cup-product ring.
The complex integral is proved real; the pairing equals the ordinary real
Bochner integral of the actual finite-chart coefficient. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open ProjectiveDeRham ProjectiveWedge ProjectiveStokes MeasureTheory

local instance : Module ℝ ProjectiveEvenCohomology := Algebra.toModule

 theorem integral_real_of_real_form (w : atlasForms 2) (hw : conjugateForm 2 w = w) :
    (projectiveIntegral w).im = 0 := by
  rw [projectiveIntegral_eq_finite_chart]
  have hi : (∫ z : ℂ, (formDensity w false z).im) = (∫ z : ℂ, formDensity w false z).im :=
    integral_im (formDensity_finite_integrable w)
  rw [← hi]
  have he : (fun z : ℂ => (formDensity w false z).im) = 0 := by
    funext z
    exact (conjugateForm_fixed_iff 2 w).mp hw false z ![1, Complex.I]
  change (∫ z : ℂ, (formDensity w false z).im) = 0
  rw [he]
  exact integral_zero' ℂ ℝ

/-- Genuine integration of top-degree real classes. The Stokes descent has
already been proved for these very forms before taking real coefficients. -/
 def realEvenPairing : RealProjectiveEvenCohomology →ₗ[ℝ] ℝ where
  toFun x := (cupIntegral (realToComplexEven x)).re
  map_add' a b := by
    have h1 : realToComplexEven (a + b) = realToComplexEven a + realToComplexEven b :=
      realToComplexEven.toRingHom.map_add' a b
    have h2 : cupIntegral (realToComplexEven a + realToComplexEven b) =
        cupIntegral (realToComplexEven a) + cupIntegral (realToComplexEven b) :=
      map_add cupIntegral _ _
    rw [h1, h2]
    rfl
  map_smul' r a := by
    have h1 : realToComplexEven (r • a) = r • realToComplexEven a :=
      realToComplexEven.toLinearMap.map_smul' r a
    have h2 : cupIntegral (r • realToComplexEven a) = r • cupIntegral (realToComplexEven a) :=
      map_smul cupIntegral r _
    rw [h1, h2]
    exact Complex.smul_re r _

@[simp] theorem realEvenPairing_class (a : realProjectiveDGA.evenCycles) :
    realEvenPairing (realProjectiveDGA.evenClassMap a) =
      (projectiveIntegral a.val.val.2.2).re := rfl

 theorem realEvenPairing_actual_real_integral (a : realProjectiveDGA.evenCycles) :
    realEvenPairing (realProjectiveDGA.evenClassMap a) =
      ∫ z : ℂ, (formDensity a.val.val.2.2 false z).re := by
  rw [realEvenPairing_class, projectiveIntegral_eq_finite_chart]
  exact (integral_re (formDensity_finite_integrable a.val.val.2.2)).symm

/-- The real pairing loses no imaginary component: the original integral of
any actual real-valued class is precisely its inclusion in the complex numbers. -/
 theorem realEvenPairing_complex_agrees (x : RealProjectiveEvenCohomology) :
    (realEvenPairing x : ℂ) = cupIntegral (realToComplexEven x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ realProjectiveDGA.evenBoundaries x
  change ((projectiveIntegral a.val.val.2.2).re : ℂ) = projectiveIntegral a.val.val.2.2
  apply Complex.conj_eq_iff_re.mp
  apply Complex.conj_eq_iff_im.mpr
  apply integral_real_of_real_form
  exact congrArg (fun w : TotalForm => w.2.2) (real_total_fixed a.val)

 theorem realEvenPairing_curvature : realEvenPairing realCurvatureClass = 1 := by
  change (projectiveIntegral normalizedCurvatureForm).re = 1
  rw [normalizedCurvatureForm_actual_integral, Complex.one_re]

 theorem realCurvatureClass_ne_zero : realCurvatureClass ≠ 0 := by
  intro h
  have hh := realEvenPairing_curvature
  rw [h, map_zero] at hh
  exact zero_ne_one hh

 theorem realCurvatureClass_square : realCurvatureClass * realCurvatureClass = 0 := by
  apply realToComplexEven_injective
  rw [map_mul, realCurvatureClass_complexification, evenTwoClass_mul, map_zero]

 theorem real_unit_curvature_pairing : realEvenPairing (1 * realCurvatureClass) = 1 := by
  rw [one_mul, realEvenPairing_curvature]

end WP.Geometry.ProjectiveRealCohomology
