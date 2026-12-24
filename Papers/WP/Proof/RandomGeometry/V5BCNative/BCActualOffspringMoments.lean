import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringAperiodicity
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.OffspringExponentialMoment
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenSpine
import Mathlib.Probability.CentralLimitTheorem

/-! Centering, positive finite variance, and the normalized characteristic
limit of the literal ordinary Budd–Curien offspring increments. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Complex
open scoped ENNReal Topology Real

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.CutRootComparison

local notation "μ" => actualBCOffspringIncrement

private theorem finite_offspring_weight (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
  ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k

private theorem offspringWeight_second_summable :
    Summable (fun k : ℕ => (rawOffspringWeight k).toReal * ((k : ℝ) - 1)^2) := by
  obtain ⟨δ, hδ, hδSum⟩ := original_offspring_exponential_moment
  have hsum := (ENNReal.hasSum_toReal hδSum).summable
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hsum
  let M : ℝ := 4 / δ^2 + 2
  have hDom := hsum.mul_left M
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hDom
  intro k
  have he : 1 ≤ Real.exp (δ * (k : ℝ)) := Real.one_le_exp (by positivity)
  have hx := Real.quadratic_le_exp_of_nonneg (show 0 ≤ δ * (k : ℝ) by positivity)
  have hk : (k : ℝ)^2 ≤ (2 / δ^2) * Real.exp (δ * (k : ℝ)) := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
      (show (k : ℝ)^2 * δ^2 ≤ 2 * Real.exp (δ * (k : ℝ)) by
        nlinarith [show 0 ≤ δ * (k : ℝ) by positivity])
    rwa [div_mul_eq_mul_div]
  have hSquare : ((k : ℝ) - 1)^2 ≤ M * Real.exp (δ * (k : ℝ)) := by
    have hPos : 0 ≤ (k : ℝ) := by positivity
    calc
      ((k : ℝ) - 1)^2 ≤ 2 * (k : ℝ)^2 + 2 := by nlinarith
      _ ≤ 2 * ((2 / δ^2) * Real.exp (δ * (k : ℝ))) + 2 * Real.exp (δ * (k : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num)) (by linarith)
      _ = M * Real.exp (δ * (k : ℝ)) := by dsimp [M]; ring
  have ha : 0 ≤ (rawOffspringWeight k).toReal := ENNReal.toReal_nonneg
  convert mul_le_mul_of_nonneg_left hSquare ha using 1
  unfold M
  ring

/-- The original integer increments have finite second moment. -/
theorem actualBCOffspringIncrement_integrable_sq :
    Integrable (fun z : ℤ => (z : ℝ)^2) μ := by
  rw [actualBCOffspringIncrement_eq_weighted_atoms]
  apply integrable_sum_dirac finite_offspring_weight
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (_ : ℝ))] using offspringWeight_second_summable

/-- The original increments are centered because the actual mean ordinary
black offspring count is one. -/
theorem actualBCOffspringIncrement_mean_zero : (∫ z : ℤ, (z : ℝ) ∂μ) = 0 := by
  have hSum : (∑' k : ℕ, rawOffspringWeight k) ≠ ∞ := by
    rw [original_unmarked_offspring_total_one]
    simp
  have hMean : (∑' k : ℕ, (k : ℝ≥0∞) * rawOffspringWeight k) ≠ ∞ := by
    rw [original_ordinary_offspring_mean_one]
    simp
  have hTotal := ENNReal.hasSum_toReal hSum
  have hMoment := ENNReal.hasSum_toReal hMean
  rw [← ENNReal.tsum_toReal_eq finite_offspring_weight, original_unmarked_offspring_total_one,
    ENNReal.toReal_one] at hTotal
  rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hMean k),
    original_ordinary_offspring_mean_one, ENNReal.toReal_one] at hMoment
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hMoment
  have h := hMoment.sub hTotal
  rw [sub_self] at h
  rw [actualBCOffspringIncrement_eq_weighted_atoms, integral_sum_dirac finite_offspring_weight]
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  push_cast
  simp only [smul_eq_mul]
  ring

/-- The original square-integrable centered increments have positive variance. -/
theorem actualBCOffspringIncrement_second_moment_pos :
    0 < ∫ z : ℤ, (z : ℝ)^2 ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _)
    actualBCOffspringIncrement_integrable_sq).mpr
  have hPoint : ({(-1 : ℤ)} : Set ℤ) ⊆ Function.support (fun z : ℤ => (z : ℝ)^2) := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    norm_num [Function.support]
  apply (show 0 < μ {(-1 : ℤ)} from ?_).trans_le (measure_mono hPoint)
  simpa using (actualBCOffspringIncrement_atom 0).symm ▸ original_zero_offspring_weight_pos

/-- Normalization by the genuine increment standard deviation. -/
def actualBCOffspringSigma : ℝ := Real.sqrt (∫ z : ℤ, (z : ℝ)^2 ∂μ)

theorem actualBCOffspringSigma_pos : 0 < actualBCOffspringSigma :=
  Real.sqrt_pos.2 actualBCOffspringIncrement_second_moment_pos

/-- The lattice characteristic is continuous on the complete frequency line. -/
theorem actualBCOffspring_characteristic_continuous :
    Continuous (integerBridgeCharacteristic μ) := by
  let := actualBCOffspringIncrement_probability
  let X : ℤ → ℝ := fun z => (z : ℝ)
  have hX : Measurable X := measurable_of_countable X
  have hΦ (t : ℝ) : charFun (Measure.map X μ) t = integerBridgeCharacteristic μ t := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
      integerBridgeCharacteristic]
    apply integral_congr_ae
    filter_upwards with z
    unfold integerBridgePhase X
    congr 1
    push_cast
    ring
  exact continuous_charFun.congr hΦ

/-- Pointwise Gaussian limit of the actual lattice characteristic powers. -/
theorem actualBCOffspring_characteristic_pow_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => (integerBridgeCharacteristic μ
      ((Real.sqrt (n : ℝ))⁻¹ * (actualBCOffspringSigma⁻¹ * t))) ^ n)
      atTop (𝓝 (Complex.exp (-(t : ℂ)^2 / 2))) := by
  let := actualBCOffspringIncrement_probability
  let σ := actualBCOffspringSigma
  have hσ := actualBCOffspringSigma_pos
  let X : ℤ → ℝ := fun z => σ⁻¹ * (z : ℝ)
  have hX : Measurable X := measurable_of_countable X
  have h0 : (∫ z, X z ∂μ) = 0 := by
    rw [show X = (fun z : ℤ => σ⁻¹ * (z : ℝ)) from rfl, integral_const_mul,
      actualBCOffspringIncrement_mean_zero, mul_zero]
  have hσ2 : σ^2 = ∫ z : ℤ, (z : ℝ)^2 ∂μ :=
    Real.sq_sqrt actualBCOffspringIncrement_second_moment_pos.le
  have h1 : (∫ z, (X ^ 2) z ∂μ) = 1 := by
    simp only [Pi.pow_apply, X, mul_pow, integral_const_mul, ← hσ2]
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ hσ.ne')
  have hPhase (u : ℝ) : charFun (Measure.map X μ) u = integerBridgeCharacteristic μ (u * σ⁻¹) := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop), integerBridgeCharacteristic]
    apply integral_congr_ae
    filter_upwards with z
    unfold integerBridgePhase X
    congr 1
    push_cast
    ring
  simpa only [hPhase, mul_assoc, σ, mul_comm t actualBCOffspringSigma⁻¹] using
    ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hX.aemeasurable h0 h1 t

end WP.V5.Brownian.BC.OrdinaryOffspring
