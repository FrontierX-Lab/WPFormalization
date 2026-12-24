import Papers.WP.Proof.Analysis.QuadraticRemainder
import Papers.WP.Proof.Analysis.FactorialKernelMoments
import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.FirstKdVCoefficients
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
namespace WP.V5.FoundationsOrdinaryReuse
open Set Filter MeasureTheory
open scoped Topology

/-- The existing full Cauchy estimate applies to the exact coefficient. -/
theorem cauchy_coefficient_proved (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖WP.coeff f n‖ ≤ M/R^n := by
  exact WP.Analysis.coeff_norm_le_circle_bound f R M hR hf.differentiableOn
    (fun z hz => hM z (Metric.sphere_subset_closedBall hz)) n

/-- Arbitrary common families, including an empty index type and arbitrary M. -/
theorem cauchy_common_disk_moments_proved {ι : Type*} (f : ι → ℂ → ℂ) (R M : ℝ)
    (hR : 1 < R) (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 R))
    (hM : ∀ i, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f i z‖ ≤ M) :
    ∀ q : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i : ι,
      Summable (fun n : ℕ => (1+(n : ℝ))^q*‖WP.coeff (f i) n‖) ∧
      (∑' n : ℕ, (1+(n : ℝ))^q*‖WP.coeff (f i) n‖) ≤ C := by
  have hRp : 0 < R := by linarith
  obtain ⟨C,B,hC,hB,hbound⟩ := WP.Analysis.geometric_factorial_moment_bound
    R (|M|+1) hR (by positivity)
  intro q
  refine ⟨C*B^q*(q.factorial : ℝ),by positivity,?_⟩
  intro i
  have hc (n : ℕ) : |‖WP.coeff (f i) n‖| ≤ (|M|+1)/R^n := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (cauchy_coefficient_proved (f i) R M hRp (hf i) (hM i) n).trans
      (div_le_div_of_nonneg_right (by linarith [le_abs_self M]) (pow_nonneg hRp.le _))
  simpa only [abs_of_nonneg (norm_nonneg _),add_comm] using
    hbound (fun n => ‖WP.coeff (f i) n‖) hc q

/-- The existing constructed tau potential has exactly the stated first flow. -/
theorem formal_kw_first_kdv_proved :
    let F := WP.Analysis.DifferentialPolynomials.topologicalTauPotential
    MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 F) =
      (1/2 : ℚ) • (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0 F))^2 +
      (1/12 : ℚ) • (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0
        (MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0 F)))) := by
  simpa only [MvPowerSeries.smul_eq_C_mul,
    WP.Analysis.DifferentialPolynomials.spatialDerivative,
    Function.iterate_succ_apply',Function.iterate_zero_apply] using
    WP.Analysis.DifferentialPolynomials.topologicalTauPotential_integrated_first_kdv

end WP.V5.FoundationsOrdinaryReuse
