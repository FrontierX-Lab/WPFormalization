import Papers.WP.Proof.Probability.PoissonExponentialMoments

/-! The second moment is obtained from genuine differentiability of the actual
Poisson moment-generating integral, with all required integrability already proved. -/
noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

theorem poisson_mgf_hasDerivAt (r : ℝ≥0) (t : ℝ) :
    HasDerivAt (mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r))
      ((r : ℝ) * Real.exp t * Real.exp ((r : ℝ) * (Real.exp t - 1))) t := by
  have he : mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) =
      fun s => Real.exp ((r : ℝ) * (Real.exp s - 1)) := funext (poisson_natCast_mgf r)
  rw [he]
  convert (((Real.hasDerivAt_exp t).sub_const 1).const_mul (r : ℝ)).exp using 1
  ring

theorem poisson_mgf_deriv (r : ℝ≥0) :
    deriv (mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r)) =
      fun t => (r : ℝ) * Real.exp t * Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  funext t
  exact (poisson_mgf_hasDerivAt r t).deriv

theorem poisson_mgf_second_deriv_zero (r : ℝ≥0) :
    deriv (deriv (mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r))) 0 =
      (r : ℝ)^2 + r := by
  rw [poisson_mgf_deriv]
  have h₁ := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (r : ℝ)
  have h₂ := (((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).const_mul (r : ℝ)).exp
  have h := (h₁.mul h₂).deriv
  convert h using 1
  simp
  ring

theorem poisson_natCast_second (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure r) = (r : ℝ)^2 + r := by
  have h := iteratedDeriv_mgf_zero (poisson_mem_interior_integrableExpSet r 0) 2
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h
  exact h.symm.trans (poisson_mgf_second_deriv_zero r)

end WP.Probability.PoissonIntegral
