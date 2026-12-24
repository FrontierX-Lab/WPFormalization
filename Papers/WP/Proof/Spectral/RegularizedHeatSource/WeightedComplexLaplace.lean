import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Ordinary Laplace integrals with a complex density are holomorphic on
the right half-plane if their real-time absolute integrals converge. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Metric Topology

namespace WP.V5.Stage1.RegularizedHeat

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) (e : α → ℝ) (f : α → ℂ)

omit [MeasurableSpace α] in
private theorem weighted_exponential_norm (z : ℂ) (x : α) :
    ‖Complex.exp (-z * (e x : ℂ)) * f x‖ = Real.exp (-z.re * e x) * ‖f x‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Weighted Laplace absolute convergence at real time gives convergence
at every complex time having that same positive real part. -/
theorem weighted_complex_laplace_integrable
    (he : Measurable e) (hf : AEStronglyMeasurable f μ) {z : ℂ}
    (h : Integrable (fun x => Complex.exp (-(z.re : ℂ) * (e x : ℂ)) * f x) μ) :
    Integrable (fun x => Complex.exp (-z * (e x : ℂ)) * f x) μ := by
  have hExp : Measurable (fun x => Complex.exp (-z * (e x : ℂ))) :=
    Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp he).const_mul _)
  refine h.norm.mono' (hExp.aestronglyMeasurable.mul hf) (ae_of_all _ (fun x => ?_))
  rw [weighted_exponential_norm, weighted_exponential_norm, Complex.ofReal_re]

/-- One absolutely convergent positive-time transform suffices to read the
original density as an a.e. measurable function. -/
theorem weighted_complex_laplace_density_aestronglyMeasurable
    (he : Measurable e)
    (h : Integrable (fun x => Complex.exp (-(e x : ℂ)) * f x) μ) :
    AEStronglyMeasurable f μ := by
  have hExp : AEStronglyMeasurable (fun x => Complex.exp (e x : ℂ)) μ :=
    (Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp he)).aestronglyMeasurable
  refine (hExp.mul h.aestronglyMeasurable).congr (ae_of_all _ (fun x => ?_))
  change Complex.exp (e x : ℂ) * (Complex.exp (-(e x : ℂ)) * f x) = f x
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- An a.e. measurable complex density has a holomorphic weighted transform
throughout the positive half-plane. At each complex time, two nearby
positive real times dominate the derivative for both energy signs. -/
theorem weighted_complex_laplace_analyticOnNhd
    (he : Measurable e) (hf : AEStronglyMeasurable f μ)
    (hInt : ∀ t : ℝ, 0 < t → Integrable (fun x => Complex.exp (-(t : ℂ) * (e x : ℂ)) * f x) μ) :
    AnalyticOnNhd ℂ (fun z => ∫ x, Complex.exp (-z * (e x : ℂ)) * f x ∂μ) {z : ℂ | 0 < z.re} := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hDiff : DifferentiableOn ℂ (fun z => ∫ x, Complex.exp (-z * (e x : ℂ)) * f x ∂μ) U := by
    intro z hz
    have hzPos : 0 < z.re := hz
    let u := z.re/4
    have hu : 0 < u := by dsimp [u]; positivity
    let F (w : ℂ) (x : α) := Complex.exp (-w * (e x : ℂ)) * f x
    let D (w : ℂ) (x : α) := -(e x : ℂ) * F w x
    have hF (w : ℂ) : AEStronglyMeasurable (F w) μ :=
      (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp he).const_mul _)).aestronglyMeasurable.mul hf
    have hD (w : ℂ) : AEStronglyMeasurable (D w) μ :=
      ((Complex.continuous_ofReal.measurable.comp he).neg.aestronglyMeasurable).mul (hF w)
    let tLeft := z.re / 2
    let tRight := 3 * z.re / 2
    let b (x : α) : ℝ := u⁻¹ * (‖F (tLeft : ℂ) x‖ + ‖F (tRight : ℂ) x‖)
    have hb : Integrable b μ := ((hInt tLeft (half_pos hzPos)).norm.add
      (hInt tRight (by dsimp [tRight]; positivity)).norm).const_mul _
    have hBound : ∀ᵐ x ∂μ, ∀ w ∈ ball z u, ‖D w x‖ ≤ b x := ae_of_all _ fun x w hw => by
      have hDist : ‖w-z‖ < u := by simpa only [mem_ball, dist_eq_norm] using hw
      have hRe := (Complex.abs_re_le_norm (w-z)).trans_lt hDist
      rw [Complex.sub_re] at hRe
      have hLeft : tLeft + u ≤ w.re := by
        have := neg_le_abs (w.re-z.re)
        dsimp [u,tLeft] at *
        linarith
      have hRight : w.re + u ≤ tRight := by
        have := le_abs_self (w.re-z.re)
        dsimp [u,tRight] at *
        linarith
      let t := if 0 ≤ e x then tLeft else tRight
      have hExp₀ := Real.add_one_le_exp (u * |e x|)
      have hExp : |e x| ≤ u⁻¹ * Real.exp (u*|e x|) := by
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ hu).mpr
        linarith only [hExp₀]
      have hPower : u*|e x| + -w.re*e x ≤ -t*e x := by
        by_cases hn : 0 ≤ e x
        · simp only [t, ite_eq_left hn, abs_of_nonneg hn]
          have hh := mul_le_mul_of_nonneg_right hLeft hn
          linarith only [hh]
        · simp only [t, ite_eq_right hn, abs_of_neg (lt_of_not_ge hn)]
          have hh := mul_le_mul_of_nonpos_right hRight (le_of_lt (lt_of_not_ge hn))
          linarith only [hh]
      have hD' : ‖D w x‖ ≤ u⁻¹ * ‖F (t : ℂ) x‖ := by
        change ‖-(e x : ℂ) * F w x‖ ≤ _
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        simp only [F, weighted_exponential_norm, Complex.ofReal_re]
        calc
          _ ≤ (u⁻¹ * Real.exp (u*|e x|)) * (Real.exp (-w.re*e x) * ‖f x‖) :=
            mul_le_mul_of_nonneg_right hExp (by positivity)
          _ = u⁻¹ * (Real.exp (u*|e x| + -w.re*e x) * ‖f x‖) := by rw [Real.exp_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr hPower) (norm_nonneg _)) (inv_nonneg.mpr hu.le)
      apply hD'.trans
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hu.le)
      by_cases hn : 0 ≤ e x
      · simp only [t, ite_eq_left hn]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [t, ite_eq_right hn]
        exact le_add_of_nonneg_left (norm_nonneg _)
    have hDeriv : ∀ᵐ x ∂μ, ∀ w ∈ ball z u, HasDerivAt (fun w => F w x) (D w x) w :=
      ae_of_all _ fun x w _ => by
        have h := (((hasDerivAt_id w).neg.mul_const (e x : ℂ)).cexp.mul_const (f x))
        have hEq : D w x = Complex.exp (-(w * (e x : ℂ))) * -((e x : ℂ) * f x) := by
          unfold D F
          rw [neg_mul]
          ring
        rw [hEq]
        simpa only [F,one_mul,neg_mul,mul_assoc,mul_left_comm,Pi.neg_apply,id_eq] using h
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hu)
      (Eventually.of_forall hF) (weighted_complex_laplace_integrable μ e f he hf (hInt z.re hzPos))
      (hD z) hBound hb hDeriv).2.differentiableAt.differentiableWithinAt
  exact fun z hz => hDiff.analyticAt (hU.mem_nhds hz)

end WP.V5.Stage1.RegularizedHeat
