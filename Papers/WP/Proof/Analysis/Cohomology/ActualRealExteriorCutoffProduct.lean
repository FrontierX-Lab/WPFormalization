import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The derivative term of a scalar cutoff in the actual real exterior
calculus, expressed with the same alternating normalization as `extDeriv`. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The cutoff contribution is the alternating push of the Fréchet derivative
of the scalar coefficient times the original form. -/
def realExteriorCutoffDerivative (χ : E → ℝ) (α : E → E [⋀^Fin n]→L[ℝ] ℝ) :
    E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  fun x => alternatizeUncurryFin ((fderiv ℝ χ x).smulRight (α x))

/-- The full local product rule for a nonconstant scalar weight on a real form. -/
theorem extDeriv_chartCutoff {χ : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hα : DifferentiableAt ℝ α x) :
    extDeriv (fun y => χ y • α y) x =
      χ x • extDeriv α x + realExteriorCutoffDerivative χ α x := by
  unfold extDeriv realExteriorCutoffDerivative
  rw [fderiv_fun_smul hχ hα]
  simp only [← alternatizeUncurryFinCLM_apply, _root_.map_add, _root_.map_smul]

end WP.Geometry.Cohomology
