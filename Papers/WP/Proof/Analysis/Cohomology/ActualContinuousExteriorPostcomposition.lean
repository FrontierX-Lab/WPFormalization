import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! A fixed linear functional on the coefficient space commutes with exterior
differentiation. This applies to the real normalization of complex curvature. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap

namespace WP.Geometry.Cohomology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- There is no correction term in exterior differentiation of a form whose
coefficients are transformed by a fixed continuous linear map. -/
theorem extDeriv_compContinuousAlternatingMap {n : ℕ} (L : F →L[ℝ] G)
    (ω : E → E [⋀^Fin n]→L[ℝ] F) {x : E} (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => L.compContinuousAlternatingMap (ω y)) x =
      L.compContinuousAlternatingMap (extDeriv ω x) := by
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin n) L
  have h : fderiv ℝ (fun y => L.compContinuousAlternatingMap (ω y)) x =
      T.comp (fderiv ℝ ω x) :=
    (T.hasFDerivAt.comp x hω.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv, h, extDeriv]
  simp [alternatizeUncurryFin_apply, T, _root_.map_sum]

end WP.Geometry.Cohomology
