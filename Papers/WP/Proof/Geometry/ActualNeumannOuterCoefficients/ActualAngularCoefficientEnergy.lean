import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualCircleCoefficients

/-! The SAME original C1 periodic circle function supplies the angular
coefficient energy bound. This is obtained by actual integration by parts and
Bessel, not by assuming a low-energy family of formal coefficients. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

theorem actualCircleCoefficient_deriv (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hperiod : f 1 = f 0) (k : ℤ) :
    actualCircleCoefficient (deriv f) k =
      (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * actualCircleCoefficient f k := by
  let c : ℂ := (2 * Real.pi * (k : ℝ) : ℝ) * Complex.I
  have hmode (theta : ℝ) : HasDerivAt (circleMode (-k))
      ((-c) * circleMode (-k) theta) theta := by
    convert hasDerivAt_circleMode (-k) theta using 1
    dsimp only [c]
    push_cast
    ring
  have hi : IntervalIntegrable (fun theta => (-c) * circleMode (-k) theta) volume 0 1 :=
    (continuous_const.mul (continuous_circleMode (-k))).intervalIntegrable 0 1
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (fun theta _ => hmode theta)
    (fun theta _ => ((hf.differentiable (by norm_num)) theta).hasDerivAt)
    hi ((hf.continuous_deriv le_rfl).intervalIntegrable 0 1)
  have h0 : circleMode (-k) 0 = 1 := by simp [circleMode]
  have h1 : circleMode (-k) 1 = 1 := by
    simpa only [zero_add] using (circleMode_periodic (-k) 0).trans h0
  have heq : (fun theta => (-c) * circleMode (-k) theta * f theta) =
      fun theta => (-c) * (circleMode (-k) theta * f theta) := by
    funext theta
    ring
  rw [h0, h1, hperiod, one_mul, sub_self, heq, intervalIntegral.integral_const_mul] at h
  unfold actualCircleCoefficient
  simp_rw [circleMode_conj]
  change (∫ theta in (0 : ℝ)..1, circleMode (-k) theta * deriv f theta) =
    c * (∫ theta in (0 : ℝ)..1, circleMode (-k) theta * f theta)
  rw [h]
  ring

/-- All signed integer modes are retained, and the zero-mode derivative is
actually zero. The right side is the derivative of the original input. -/
theorem actualCircleCoefficients_angular_energy (s : Finset ℤ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hperiod : f 1 = f 0) :
    ∑ k ∈ s, (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖actualCircleCoefficient f k‖ ^ 2 ≤
      ∫ theta in (0 : ℝ)..1, ‖deriv f theta‖ ^ 2 := by
  calc
    _ = ∑ k ∈ s, ‖actualCircleCoefficient (deriv f) k‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [actualCircleCoefficient_deriv f hf hperiod k]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, mul_pow, sq_abs]
    _ ≤ _ := actualCircleCoefficients_bessel s (deriv f) (hf.continuous_deriv le_rfl)

end WP.V5.Stage1.FermiCollar
