import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRealPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSymbolCurvature

/-! Recover the normalized Chern form exactly from the real logarithmic potential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

open ContinuousAlternatingMap

variable {f : Model d → ℝ}

private theorem gauge_exp (hf : DifferentiableAt ℝ f x) (v : Fin 1 → Model d) :
    complexLineGaugeForm (fun y => (Real.exp (f y) : ℂ)) x v =
      (fderiv ℝ f x (v 0) : ℂ) := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt.exp
  rw [complexLineGaugeForm, ofSubsingleton_apply_apply]
  change ((Real.exp (f x) : ℂ))⁻¹ * fderiv ℝ
    (Complex.ofRealCLM ∘ (fun y => Real.exp (f y))) x (v 0) = _
  rw [he.fderiv]
  change (Real.exp (f x) : ℂ)⁻¹ * ((Real.exp (f x) * fderiv ℝ f x (v 0) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]

theorem exp_form (hf : DifferentiableAt ℝ f x) :
    realChernCoefficient.compContinuousAlternatingMap
      (Hermitian.form (fun y => Real.exp (f y)) x) = dc (Hermitian.J d) f x := by
  apply ContinuousAlternatingMap.ext
  intro v
  change realChernCoefficient (Hermitian.form (fun y => Real.exp (f y)) x v) = _
  rw [Hermitian.form,
    Hermitian.project_apply, gauge_exp hf, gauge_exp hf, dc_apply]
  change -(2 * Real.pi)⁻¹ * Complex.im ((2 : ℂ)⁻¹ *
    ((fderiv ℝ f x (v 0) : ℂ) - Complex.I * (fderiv ℝ f x (Hermitian.J d (v 0)) : ℂ))) = _
  simp [Complex.mul_im, Complex.inv_re, Complex.inv_im]
  ring

theorem exp_curvature (hf : ContDiffAt ℝ ∞ f x) :
    realLineChernForm (Hermitian.form (fun y => Real.exp (f y))) x =
      extDeriv (dc (Hermitian.J d) f) x := by
  have h : (fun y => realChernCoefficient.compContinuousAlternatingMap
      (Hermitian.form (fun z => Real.exp (f z)) y)) =ᶠ[𝓝 x] dc (Hermitian.J d) f := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
    exact exp_form (hy.differentiableAt (by simp))
  have hs := Hermitian.smooth hf.exp (Real.exp_pos _)
  rw [← h.extDeriv_eq,
    extDeriv_compContinuousAlternatingMap realChernCoefficient _ (hs.differentiableAt (by simp))]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
