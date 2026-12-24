import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineGaugeCurvature
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual differential of a complex frame cocycle gives additive
connection corrections on the same overlaps. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap

namespace WP.Geometry.Cohomology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The logarithmic correction adds when genuine nowhere-zero frame changes are composed. -/
theorem complexLineGaugeForm_mul (g h : E → ℂ) {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (hg₀ : g x ≠ 0) (hh₀ : h x ≠ 0) :
    complexLineGaugeForm (fun y => g y * h y) x =
      complexLineGaugeForm g x + complexLineGaugeForm h x := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [complexLineGaugeForm, ofSubsingleton_apply_apply, fderiv_fun_mul hg hh,
    ContinuousAlternatingMap.add_apply, _root_.smul_apply, _root_.add_apply]
  change (g x * h x)⁻¹ * (g x * fderiv ℝ h x (v 0) + h x * fderiv ℝ g x (v 0)) =
    (g x)⁻¹ * fderiv ℝ g x (v 0) + (h x)⁻¹ * fderiv ℝ h x (v 0)
  rw [mul_inv_rev, mul_add]
  calc
    _ = (h x)⁻¹ * ((g x)⁻¹ * g x) * fderiv ℝ h x (v 0) +
        (g x)⁻¹ * ((h x)⁻¹ * h x) * fderiv ℝ g x (v 0) := by ac_rfl
    _ = _ := by simp [hg₀, hh₀, add_comm]

/-- Composing a frame change with an actual chart transition pulls back its
correction by the Fréchet derivative of that transition. -/
theorem complexLineGaugeForm_mul_pullback (f : F → E) (g : F → ℂ) (h : E → ℂ) {x : F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h (f x)) (hg₀ : g x ≠ 0) (hh₀ : h (f x) ≠ 0) :
    complexLineGaugeForm (fun y => g y * h (f y)) x = complexLineGaugeForm g x +
      (complexLineGaugeForm h (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  change complexLineGaugeForm (fun y => g y * (h ∘ f) y) x = _
  rw [complexLineGaugeForm_mul g (h ∘ f) hg (hh.comp x hf) hg₀ hh₀,
    complexLineGaugeForm_pullback f h x hf hh]

end WP.Geometry.Cohomology
