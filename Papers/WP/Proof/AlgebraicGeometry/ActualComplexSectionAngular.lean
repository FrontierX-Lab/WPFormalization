import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionIntegral

/-! The first Chern integral across a transverse zero in a smooth complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


theorem inverse_gauge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℂ} {x : E} (hs : DifferentiableAt ℝ s x) (hx : s x ≠ 0) :
    complexLineGaugeForm (fun y => (s y)⁻¹) x = -complexLineGaugeForm s x := by
  have he : (fun y => s y * (s y)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
    filter_upwards [hs.continuousAt.eventually_ne hx] with y hy using mul_inv_cancel₀ hy
  have hz : complexLineGaugeForm (fun y => s y * (s y)⁻¹) x = 0 := by
    ext v
    simp only [complexLineGaugeForm,ofSubsingleton_apply_apply,he.fderiv_eq]
    simp
  rw [complexLineGaugeForm_mul s (fun y => (s y)⁻¹) hs (hs.inv hx) hx
    (inv_ne_zero hx)] at hz
  exact neg_eq_of_add_eq_zero_right hz |>.symm

variable {R : ℝ} (hR : 0 < R) {z : ℂ}

include hR in
theorem radial_derivative (hz : R < ‖z‖) (v : ℂ) :
    fderiv ℝ (fun w : ℂ => trunc R (‖w‖ ^ 2)) z v =
      (‖z‖ ^ 2)⁻¹ * (2 * z.re * v.re + 2 * z.im * v.im) := by
  have ht : R ^ 2 / 2 < ‖z‖ ^ 2 :=
    (half_lt_self (sq_pos_of_pos hR)).trans (pow_lt_pow_left₀ hz hR.le (by decide))
  have he : trunc R =ᶠ[𝓝 (‖z‖ ^ 2)] Real.log := by
    filter_upwards [lt_mem_nhds ht] with t hu using trunc_log hR hu
  have hd : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 * z.re) • Complex.reCLM +
      (2 * z.im) • Complex.imCLM) z := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
    simpa [two_mul,two_smul] using!
      (Complex.reCLM.hasFDerivAt (x := z) |>.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)
  have hh := ((trunc_smooth hR).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z hd
  rw [show (fun w : ℂ => trunc R (‖w‖ ^ 2)) = trunc R ∘ (fun w => ‖w‖ ^ 2) from rfl,
    hh.fderiv,he.deriv_eq,Real.deriv_log]
  simp [mul_add]

include hR in
theorem angular_gauge (hz : R < ‖z‖) :
    realChernCoefficient.compContinuousAlternatingMap
      (complexLineGaugeForm (fun w : ℂ => w⁻¹) z) = -localForm R z := by
  have hz' : z ≠ 0 := norm_pos_iff.mp (hR.trans hz)
  rw [inverse_gauge (s := fun w : ℂ => w) differentiableAt_id hz']
  ext v
  change realChernCoefficient (-((z⁻¹) * fderiv ℝ (id : ℂ → ℂ) z (v 0))) =
    -((4 * π)⁻¹ * fderiv ℝ (fun w : ℂ => trunc R (‖w‖ ^ 2)) z (Complex.I * v 0))
  rw [radial_derivative hR hz, fderiv_id]
  simp only [realChernCoefficient, _root_.smul_apply, Complex.imCLM_apply,
    Complex.neg_im, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.I_mul_re,
    Complex.normSq_eq_norm_sq,ContinuousLinearMap.id_apply,smul_eq_mul,Complex.I_re,
    Complex.I_im]
  ring

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
