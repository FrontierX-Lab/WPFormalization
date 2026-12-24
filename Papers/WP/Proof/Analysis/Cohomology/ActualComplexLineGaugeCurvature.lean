import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The genuine change of a complex line connection under a nowhere zero
chart transition, with its vanishing curvature correction in every dimension. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped Topology

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The connection form added by the original nonzero complex frame change `g`. -/
def complexLineGaugeForm (g : E → ℂ) : E → E [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ofSubsingleton ℝ E ℂ (0 : Fin 1) ((g x)⁻¹ • fderiv ℝ g x)

set_option maxHeartbeats 500000 in
-- Differentiate the normalized local complex logarithm over the real scalar field.
/-- Near each original nonzero value, the true logarithmic connection correction
is the actual exterior derivative of the branch normalized to take `log 1` there. -/
theorem complexLineGaugeForm_eventually_eq_extDeriv (g : E → ℂ) {x : E} (hg : ContDiffAt ℝ 2 g x)
    (hx : g x ≠ 0) :
    let h : E → ℂ := fun y => Complex.log ((g x)⁻¹ * g y)
    complexLineGaugeForm g =ᶠ[𝓝 x]
      extDeriv (fun y => constOfIsEmpty ℝ E (Fin 0) (h y)) := by
  let a : ℂ := (g x)⁻¹
  let φ : E → ℂ := fun y => a * g y
  have hφ : ContDiffAt ℝ 2 φ x := hg.const_smul a
  have hxφ : φ x ∈ Complex.slitPlane := by
    simpa only [φ, a, inv_mul_cancel₀ hx] using Complex.one_mem_slitPlane
  have hNear : ∀ᶠ y in 𝓝 x, φ y ∈ Complex.slitPlane :=
    hφ.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hxφ)
  filter_upwards [hNear, hg.eventually (by simp)] with y hy hgy
  change complexLineGaugeForm g y =
    extDeriv (fun z => constOfIsEmpty ℝ E (Fin 0) ((Complex.log ∘ φ) z)) y
  rw [complexLineGaugeForm, extDeriv_constOfIsEmpty]
  congr 1
  have hφD : HasFDerivAt φ (a • fderiv ℝ g y) y :=
    (hgy.differentiableAt two_ne_zero).hasFDerivAt.const_smul a
  have hLog := (Complex.hasDerivAt_log hy).hasFDerivAt.restrictScalars ℝ
  have hComp := (hLog.comp y hφD).fderiv
  rw [hComp]
  apply ContinuousLinearMap.ext
  intro v
  change (g y)⁻¹ * fderiv ℝ g y v = (a * fderiv ℝ g y v) * (a * g y)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hx
  symm
  calc
    (a * fderiv ℝ g y v) * (a * g y)⁻¹ = (a * a⁻¹) * ((g y)⁻¹ * fderiv ℝ g y v) := by
      rw [mul_inv_rev]
      ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]

/-- A genuine line-frame transition contributes zero to curvature on the original chart. -/
theorem extDeriv_complexLineGaugeForm_eq_zero (g : E → ℂ) {x : E} (hg : ContDiffAt ℝ 2 g x)
    (hx : g x ≠ 0) : extDeriv (complexLineGaugeForm g) x = 0 := by
  let φ : E → ℂ := fun y => (g x)⁻¹ * g y
  let h : E → ℂ := Complex.log ∘ φ
  have hφ : ContDiffAt ℝ 2 φ x := hg.const_smul (g x)⁻¹
  have hxφ : φ x ∈ Complex.slitPlane := by
    simpa only [φ, inv_mul_cancel₀ hx] using Complex.one_mem_slitPlane
  have hLog : AnalyticAt ℝ Complex.log (φ x) := (analyticAt_clog hxφ).restrictScalars
  have hh : ContDiffAt ℝ 2 h x := hLog.contDiffAt.comp x hφ
  have hhForm : ContDiffAt ℝ 2
      (fun y => constOfIsEmpty ℝ E (Fin 0) (h y)) x :=
    let eval := constOfIsEmptyLIE (𝕜 := ℝ) (E := E) (ι := Fin 0) (F := ℂ)
    eval.toContinuousLinearMap.contDiff.contDiffAt.comp x hh
  have hEq := complexLineGaugeForm_eventually_eq_extDeriv g hg hx
  rw [hEq.extDeriv_eq]
  exact extDeriv_extDeriv_apply hhForm (by simp)

/-- The actual logarithmic connection correction commutes with chart pullback. -/
theorem complexLineGaugeForm_pullback {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → E) (g : E → ℂ) (x : F) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    complexLineGaugeForm (g ∘ f) x =
      (complexLineGaugeForm g (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [complexLineGaugeForm, compContinuousLinearMap_apply, ofSubsingleton_apply_apply,
    Function.comp_apply, fderiv_comp x hg hf]
  rfl

end WP.Geometry.Cohomology
