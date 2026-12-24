import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStableMarkedPresentation
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLinePullback
import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineSmoothGauge

/-! Projection of a smooth complex-valued one-form to its complex-linear
part. Applied to a logarithmic differential of a squared norm, the projection
contributes exactly the holomorphic gauge correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology
open Filter ContinuousAlternatingMap
open scoped ContDiff Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

namespace Hermitian

variable {d : ℕ}
local notation "E" => Model d
local notation "Form" => E [⋀^Fin 1]→L[ℝ] ℂ

def J (d : ℕ) : Model d →L[ℝ] Model d := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

def project (d : ℕ) :
    (Model d [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (Model d [⋀^Fin 1]→L[ℝ] ℂ) :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℝ _ -
    Complex.I • compContinuousLinearMapCLM (J d))

theorem project_apply (A : Form) (v : Fin 1 → E) :
    project d A v = (2 : ℂ)⁻¹ * (A v - Complex.I * A (J d ∘ v)) := rfl

theorem project_pullback {f : E → E} {x : E} (hf : DifferentiableAt ℂ f x) (A : Form) :
    project d (A.compContinuousLinearMap (fderiv ℝ f x)) =
      (project d A).compContinuousLinearMap (fderiv ℝ f x) := by
  have h (v : Fin 1 → E) : fderiv ℝ f x ∘ (J d ∘ v) = J d ∘ (fderiv ℝ f x ∘ v) := by
    rw [hf.fderiv_restrictScalars ℝ]
    funext i
    exact map_smul (fderiv ℂ f x) Complex.I (v i)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [project_apply, compContinuousLinearMap_apply, compContinuousLinearMap_apply,
    compContinuousLinearMap_apply, project_apply, h]

theorem gauge (g : E → ℂ) {x : E} (hg : DifferentiableAt ℂ g x) :
    project d (complexLineGaugeForm g x) = complexLineGaugeForm g x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [project_apply]
  simp only [complexLineGaugeForm, ofSubsingleton_apply_apply, Function.comp_apply,
    hg.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ * ((g x)⁻¹ * fderiv ℂ g x (v 0) -
    Complex.I * ((g x)⁻¹ * fderiv ℂ g x (Complex.I • v 0))) = _
  rw [map_smul, smul_eq_mul]
  change _ = (g x)⁻¹ * fderiv ℂ g x (v 0)
  linear_combination -((2 : ℂ)⁻¹ * (g x)⁻¹ * fderiv ℂ g x (v 0)) * Complex.I_sq

theorem gauge_conj (g : E → ℂ) {x : E} (hg : DifferentiableAt ℂ g x) :
    project d (complexLineGaugeForm (fun z => conj (g z)) x) = 0 := by
  let e : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h : fderiv ℝ (fun z => conj (g z)) x = e.comp ((fderiv ℂ g x).restrictScalars ℝ) :=
    (e.hasFDerivAt.comp x (hg.hasFDerivAt.restrictScalars ℝ)).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  rw [project_apply]
  simp only [complexLineGaugeForm, ofSubsingleton_apply_apply, h, Function.comp_apply]
  change (2 : ℂ)⁻¹ * ((conj (g x))⁻¹ * conj (fderiv ℂ g x (v 0)) -
    Complex.I * ((conj (g x))⁻¹ * conj (fderiv ℂ g x (Complex.I • v 0)))) = 0
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  linear_combination ((2 : ℂ)⁻¹ * (conj (g x))⁻¹ * conj (fderiv ℂ g x (v 0))) * Complex.I_sq

end Hermitian

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
