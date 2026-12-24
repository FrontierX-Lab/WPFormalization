import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance

/-! Actual exponential and all finite scalar moments of the original Poisson measure.
The rate may be zero. All integrability statements are proved from its actual series. -/
noncomputable section
namespace WP.Probability.PoissonIntegral
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal Nat

theorem poisson_exp_weight_hasSum (r : ℝ≥0) (t : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ) *
      Real.exp (t * (n : ℝ))) (Real.exp ((r : ℝ) * (Real.exp t - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp t)).mul_left
    (Real.exp (-(r : ℝ))) using 1
  · funext n
    rw [mul_pow, ← Real.exp_nat_mul]
    rw [mul_comm t (n : ℝ)]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

theorem poisson_exp_integrable (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * (n : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (poisson_exp_weight_hasSum r t).summable

theorem poisson_natCast_mgf (r : ℝ≥0) (t : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) t =
      Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  have h := hasSum_integral_poissonMeasure (poisson_exp_integrable r t)
  simp only [smul_eq_mul] at h
  exact h.unique (poisson_exp_weight_hasSum r t)

theorem poisson_integrableExpSet (r : ℝ≥0) :
    integrableExpSet (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = univ := by
  ext t
  simp [integrableExpSet, poisson_exp_integrable]

theorem poisson_mem_interior_integrableExpSet (r : ℝ≥0) (t : ℝ) :
    t ∈ interior (integrableExpSet (fun n : ℕ => (n : ℝ)) (poissonMeasure r)) := by
  rw [poisson_integrableExpSet, interior_univ]
  exact mem_univ t

/-- Stronger finite-exponent statement, including exponent zero. -/
theorem poisson_natCast_memLp_nnreal (r : ℝ≥0) (p : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) p (poissonMeasure r) :=
  memLp_of_mem_interior_integrableExpSet (poisson_mem_interior_integrableExpSet r 0) p

theorem poisson_natCast_memLp (r : ℝ≥0) (k : ℕ) :
    MemLp (fun n : ℕ => (n : ℝ)) k (poissonMeasure r) := by
  simpa using poisson_natCast_memLp_nnreal r (k : ℝ≥0)

theorem poisson_natCast_pow_integrable (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ)^k) (poissonMeasure r) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (poisson_mem_interior_integrableExpSet r 0) k

end WP.Probability.PoissonIntegral
