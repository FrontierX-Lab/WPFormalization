import Papers.WP.Proof.Analysis.Painleve.PainleveLocalCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace WP.Analysis.PainleveLocal
open FormalMultilinearSeries
open scoped NNReal ENNReal

/-- A reusable scalar form of differentiating a convergent power series. -/
theorem hasFPowerSeriesOnBall_deriv {c : ℕ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    {r : ℝ≥0∞} (h : HasFPowerSeriesOnBall f (ofScalars ℂ c) z₀ r) :
    HasFPowerSeriesOnBall (deriv f)
      (ofScalars ℂ (fun n => (n + 1 : ℂ) * c (n + 1))) z₀ r := by
  let L : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
  have he : L.compFormalMultilinearSeries (ofScalars ℂ c).derivSeries =
      ofScalars ℂ (fun n => (n + 1 : ℂ) * c (n + 1)) := by
    funext n
    apply ContinuousMultilinearMap.ext
    intro v
    rw [apply_eq_prod_smul_coeff, apply_eq_prod_smul_coeff]
    congr 1
    change (ofScalars ℂ c).derivSeries.coeff n 1 = _
    simp only [derivSeries_coeff_one, coeff_ofScalars, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hh := L.comp_hasFPowerSeriesOnBall h.fderiv
  rw [he] at hh
  exact hh

def radius (z₀ a b : ℂ) : ℝ≥0 :=
  ⟨(4 * scale z₀ a b)⁻¹, by have := scale_pos z₀ a b; positivity⟩

theorem radius_pos (z₀ a b : ℂ) : 0 < radius z₀ a b := by
  change 0 < (4 * scale z₀ a b)⁻¹
  have := scale_pos z₀ a b
  positivity

theorem radius_le (z₀ a b : ℂ) :
    (radius z₀ a b : ℝ≥0∞) ≤ (ofScalars ℂ (coefficient z₀ a b)).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ (scale z₀ a b)
  intro n
  rw [ofScalars_norm]
  calc
    _ ≤ (scale z₀ a b * (4 * scale z₀ a b) ^ n) *
        (radius z₀ a b : ℝ) ^ n := by
      gcongr
      exact coefficient_norm_le z₀ a b n
    _ = scale z₀ a b := by
      change scale z₀ a b * (4 * scale z₀ a b) ^ n *
        ((4 * scale z₀ a b)⁻¹) ^ n = _
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by have := scale_pos z₀ a b; positivity),
        one_pow, mul_one]

/-- An actual complex-valued function, given by the convergent Taylor series near `z₀`. -/
def solution (z₀ a b : ℂ) (z : ℂ) : ℂ :=
  (ofScalars ℂ (coefficient z₀ a b)).sum (z - z₀)

theorem solution_eq_tsum (z₀ a b z : ℂ) :
    solution z₀ a b z = ∑' n, coefficient z₀ a b n * (z - z₀) ^ n := by
  exact tsum_congr fun n => by simp [smul_eq_mul, mul_comm]

theorem solution_hasFPowerSeriesOnBall (z₀ a b : ℂ) :
    HasFPowerSeriesOnBall (solution z₀ a b) (ofScalars ℂ (coefficient z₀ a b)) z₀
      (radius z₀ a b : ℝ≥0∞) := by
  have hr : (0 : ℝ≥0∞) < radius z₀ a b := by exact_mod_cast radius_pos z₀ a b
  have h := (ofScalars ℂ (coefficient z₀ a b)).hasFPowerSeriesOnBall
    (hr.trans_le (radius_le z₀ a b))
  change HasFPowerSeriesOnBall (fun z =>
    (ofScalars ℂ (coefficient z₀ a b)).sum (z - z₀)) _ _ _
  simpa only [zero_add] using (h.mono hr (radius_le z₀ a b)).comp_sub z₀

theorem solution_analytic (z₀ a b : ℂ) :
    AnalyticOnNhd ℂ (solution z₀ a b) (Metric.ball z₀ (radius z₀ a b)) := by
  intro z hz
  apply (solution_hasFPowerSeriesOnBall z₀ a b).analyticAt_of_mem
  rw [Metric.mem_eball, edist_lt_coe]
  exact_mod_cast hz

theorem solution_value (z₀ a b : ℂ) : solution z₀ a b z₀ = a := by
  change ofScalarsSum (coefficient z₀ a b) (z₀ - z₀) = a
  rw [sub_self, ofScalarsSum_zero]
  simp

theorem solution_deriv_value (z₀ a b : ℂ) : deriv (solution z₀ a b) z₀ = b := by
  have h := (solution_hasFPowerSeriesOnBall z₀ a b).hasFPowerSeriesAt.deriv
  simpa [ofScalars_apply_eq] using h

theorem solution_deriv_series (z₀ a b : ℂ) :
    HasFPowerSeriesOnBall (deriv (solution z₀ a b))
      (ofScalars ℂ (fun n => (n + 1 : ℂ) * coefficient z₀ a b (n + 1))) z₀
      (radius z₀ a b : ℝ≥0∞) :=
  hasFPowerSeriesOnBall_deriv (solution_hasFPowerSeriesOnBall z₀ a b)

theorem solution_second_deriv_series (z₀ a b : ℂ) :
    HasFPowerSeriesOnBall (deriv (deriv (solution z₀ a b)))
      (ofScalars ℂ (fun n => ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        coefficient z₀ a b (n + 2))) z₀ (radius z₀ a b : ℝ≥0∞) := by
  convert hasFPowerSeriesOnBall_deriv (solution_deriv_series z₀ a b) using 1
  congr 1
  funext n
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

end WP.Analysis.PainleveLocal
