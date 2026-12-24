import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineGaugeCurvature
import Papers.WP.Proof.Analysis.Cohomology.ActualContinuousExteriorPostcomposition

/-! Local representatives of the real first Chern form use the same
normalization as the projective-line curvature. They agree on every smooth
overlap on which the genuine complex line connection transforms by `g⁻¹ dg`. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.Geometry.Cohomology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real part of multiplication by `i/(2π)` on curvature coefficients. -/
def realChernCoefficient : ℂ →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) • Complex.imCLM

/-- The real two-form given by a connection in a complex line frame. -/
def realLineChernForm (A : E → E [⋀^Fin 1]→L[ℝ] ℂ) : E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x => realChernCoefficient.compContinuousAlternatingMap (extDeriv A x)

/-- The normalized real curvature is closed on every twice differentiable frame. -/
theorem extDeriv_realLineChernForm_eq_zero (A : E → E [⋀^Fin 1]→L[ℝ] ℂ) {x : E}
    (hA : ContDiffAt ℝ 2 A x) : extDeriv (realLineChernForm A) x = 0 := by
  have hd : DifferentiableAt ℝ (extDeriv A) x := by
    change DifferentiableAt ℝ (fun y =>
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A y)) x
    have hDA : ContDiffAt ℝ 1 (fderiv ℝ A) x := hA.fderiv_right (by decide)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E ℂ).differentiableAt.comp x
      hDA.differentiableAt_one
  change extDeriv (fun y => realChernCoefficient.compContinuousAlternatingMap (extDeriv A y)) x = 0
  rw [extDeriv_compContinuousAlternatingMap _ _ hd,
    extDeriv_extDeriv_apply hA (by simp)]
  ext v
  simp

/-- For an actual change of chart and frame, the real curvature on the source
is the Fréchet pullback of the real curvature on the target. -/
theorem realLineChernForm_overlap (f : F → E) (g : F → ℂ)
    (A : E → E [⋀^Fin 1]→L[ℝ] ℂ) (B : F → F [⋀^Fin 1]→L[ℝ] ℂ) {x : F}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hg₀ : g x ≠ 0)
    (hA : DifferentiableAt ℝ A (f x)) (hB : DifferentiableAt ℝ B x)
    (hAB : B =ᶠ[𝓝 x] fun y => (A (f y)).compContinuousLinearMap (fderiv ℝ f y) +
      complexLineGaugeForm g y) :
    realLineChernForm B x =
      (realLineChernForm A (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  let P : F → F [⋀^Fin 1]→L[ℝ] ℂ :=
    fun y => (A (f y)).compContinuousLinearMap (fderiv ℝ f y)
  have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by decide)
  have hP : DifferentiableAt ℝ P x :=
    (hA.comp x (hf.differentiableAt two_ne_zero)).continuousAlternatingMapCompContinuousLinearMap
      hDf.differentiableAt_one
  have hSub : complexLineGaugeForm g =ᶠ[𝓝 x] B - P := by
    filter_upwards [hAB] with y hy
    change complexLineGaugeForm g y = B y - P y
    rw [hy]
    abel
  have hG : DifferentiableAt ℝ (complexLineGaugeForm g) x :=
    (hB.sub hP).congr_of_eventuallyEq hSub
  have hCurv : extDeriv B x = (extDeriv A (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
    rw [hAB.extDeriv_eq, extDeriv_fun_add hP hG,
      extDeriv_complexLineGaugeForm_eq_zero g hg hg₀, add_zero,
      extDeriv_pullback hA hf (by simp)]
  change realChernCoefficient.compContinuousAlternatingMap (extDeriv B x) = _
  rw [hCurv]
  rfl

end WP.Geometry.Cohomology
