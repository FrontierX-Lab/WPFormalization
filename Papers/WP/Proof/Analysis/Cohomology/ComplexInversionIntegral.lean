import Mathlib

/-! Real Jacobian and Bochner change of variables for actual complex inversion.
The puncture is removed using its Lebesgue measure zero, not by assigning a
derivative to inversion at zero. -/

open MeasureTheory Set

noncomputable section

namespace WP.Geometry.ComplexInversion

def inverseDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ

theorem hasFDerivAt_inverse (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => w⁻¹) (inverseDerivative z) z :=
  (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ

theorem inverseDerivative_det (z : ℂ) :
    (inverseDerivative z).det = ‖z‖⁻¹ ^ 4 := by
  simp [inverseDerivative, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]

theorem inverseDerivative_abs_det (z : ℂ) :
    |(inverseDerivative z).det| = ‖z‖⁻¹ ^ 4 := by
  rw [inverseDerivative_det, abs_of_nonneg (by positivity)]

theorem actual_inverse_jacobian (z : ℂ) (hz : z ≠ 0) :
    (fderiv ℝ (fun w : ℂ => w⁻¹) z).det = ‖z‖⁻¹ ^ 4 := by
  rw [(hasFDerivAt_inverse z hz).fderiv, inverseDerivative_det]

theorem inverse_image_punctured :
    (fun z : ℂ => z⁻¹) '' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨z⁻¹, by simpa using hz, inv_inv z⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Complex inversion changes area by its positive real determinant `‖z‖⁻⁴`.
This remains true for arbitrary Bochner integrands, with the usual zero value
of the integral when the function is not integrable. -/
theorem integral_inverse (f : ℂ → F) :
    (∫ z : ℂ, (‖z‖⁻¹ ^ 4 : ℝ) • f (z⁻¹)) = ∫ z : ℂ, f z := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := ({0}ᶜ : Set ℂ)) (f := fun z : ℂ => z⁻¹) (f' := inverseDerivative)
    (measurableSet_singleton 0).compl
    (fun z hz => (hasFDerivAt_inverse z (by simpa using hz)).hasFDerivWithinAt)
    inv_injective.injOn f
  simpa only [inverse_image_punctured, inverseDerivative_abs_det,
    restrict_compl_singleton] using h.symm

/-- The exact integrability equivalence; compactness or avoidance of zero by
the support is unnecessary for this measure theoretic conclusion. -/
theorem integrable_inverse_iff (f : ℂ → F) :
    Integrable (fun z : ℂ => (‖z‖⁻¹ ^ 4 : ℝ) • f (z⁻¹)) ↔ Integrable f := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (s := ({0}ᶜ : Set ℂ)) (f := fun z : ℂ => z⁻¹) (f' := inverseDerivative)
    (measurableSet_singleton 0).compl
    (fun z hz => (hasFDerivAt_inverse z (by simpa using hz)).hasFDerivWithinAt)
    inv_injective.injOn f
  simpa only [inverse_image_punctured, inverseDerivative_abs_det, IntegrableOn,
    restrict_compl_singleton] using h.symm

theorem integrable_inverse (f : ℂ → F) (hf : Integrable f) :
    Integrable (fun z : ℂ => (‖z‖⁻¹ ^ 4 : ℝ) • f (z⁻¹)) :=
  (integrable_inverse_iff f).2 hf

end WP.Geometry.ComplexInversion
