import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRealPotential

/-! The oriented diagonal coefficient of the regularized zero divisor is exactly
the radial density used in harmonic restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace Radial

def J : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

private def radial (z : ℂ) := z.re ^ 2 + z.im ^ 2

private theorem radial_eq (z : ℂ) : radial z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, radial, sq, sq]

private theorem radial_deriv (z : ℂ) :
    HasFDerivAt radial ((2 * z.re) • Complex.reCLM +
      (2 * z.im) • Complex.imCLM) z := by
  simpa [two_mul, two_smul] using!
    (Complex.reCLM.hasFDerivAt (x := z) |>.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)

include hf in
private theorem gradient (v z : ℂ) :
    fderiv ℝ (f ∘ radial) z v =
      deriv f (radial z) * (2 * z.re * v.re + 2 * z.im * v.im) := by
  have he := ((hf.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z (radial_deriv z))
  rw [he.fderiv]
  simp [mul_add]

include hf in
theorem laplacian (z : ℂ) :
    extDeriv (dc J (fun w : ℂ => f (‖w‖ ^ 2))) z ![1, Complex.I] =
      -deriv (fun t => t * deriv f t) (‖z‖ ^ 2) / π := by
  have hh : ContDiff ℝ ∞ (deriv f) := (hf.of_le (by simp)).deriv'
  have h₁ := ((hh.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z (radial_deriv z))
  have h₂ := (hasDerivAt_id' (radial z)).mul ((hh.differentiable (by simp) _).hasDerivAt)
  have hc : ContDiff ℝ ∞ (f ∘ radial) :=
    hf.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  have hx : (fun w : ℂ => f (‖w‖ ^ 2)) = f ∘ radial := by
    funext w
    rw [Function.comp_apply, radial_eq]
  rw [hx, dc_two J hc.contDiffAt]
  have hx' (w : ℂ) : fderiv ℝ (f ∘ radial) w (J Complex.I) =
      deriv f (radial w) * (-2 * w.re) := by
    rw [gradient hf, show J Complex.I = -1 from Complex.I_mul_I]
    simp
  have hy' (w : ℂ) : fderiv ℝ (f ∘ radial) w (J 1) =
      deriv f (radial w) * (2 * w.im) := by
    rw [gradient hf, show J 1 = Complex.I from mul_one _]
    simp
  simp only [hx', hy']
  have h₃ := h₁.mul (Complex.reCLM.hasFDerivAt.const_mul (-2))
  have h₄ := h₁.mul (Complex.imCLM.hasFDerivAt.const_mul 2)
  rw [show (fun w => deriv f (radial w) * (-2 * w.re)) =
      (deriv f ∘ radial) * (fun w => -2 * Complex.reCLM w) from rfl,
    show (fun w => deriv f (radial w) * (2 * w.im)) =
      (deriv f ∘ radial) * (fun w => 2 * Complex.imCLM w) from rfl,
    h₃.fderiv, h₄.fderiv, ← radial_eq,
    show (fun t => t * deriv f t) = (fun t => t) * deriv f from rfl,
    h₂.deriv]
  simp [radial]
  ring

end Radial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
