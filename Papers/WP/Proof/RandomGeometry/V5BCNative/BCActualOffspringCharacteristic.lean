import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringFourier
import Papers.WP.Proof.Analysis.PositiveSeriesCharacteristic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Read the ordinary Budd–Curien offspring characteristic function from
its actual normalized angular coefficients. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.CutRootComparison

/-- Atomic decomposition of the actual ordinary increment law. The zero
port event has zero mass, and each original degree atom has its prescribed
ordinary root chart weight. -/
theorem actualBCOffspringIncrement_eq_weighted_atoms :
    actualBCOffspringIncrement = Measure.sum (fun k : ℕ =>
      rawOffspringWeight k • Measure.dirac ((k : ℤ) - 1)) := by
  classical
  ext E hE
  let g (K : ℕ) : ℤ := (K : ℤ) - 2
  change (cutRootDegreeMeasure.map g) E = _
  rw [Measure.map_apply (measurable_of_countable _) hE,
    ← Measure.sum_smul_dirac cutRootDegreeMeasure,
    Measure.sum_apply _ (hE.preimage (measurable_of_countable g)), Measure.sum_apply _ hE]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [cutRootDegreeMeasure_zero_atom, zero_smul, Measure.coe_zero, Pi.zero_apply, zero_add]
  apply tsum_congr
  intro k
  have hk : g (k + 1) = (k : ℤ) - 1 := by dsimp [g]; omega
  rw [cutRootDegreeMeasure_succ_atom, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hE.preimage (measurable_of_countable g)), Measure.dirac_apply' _ hE]
  convert rfl using 2
  simp only [Set.indicator]
  change (if (k : ℤ) - 1 ∈ E then (1 : ℝ≥0∞) else 0) =
    if g (k + 1) ∈ E then 1 else 0
  rw [hk]

private theorem integerBridgePhase_shift_nat (k : ℕ) (t : ℝ) :
    integerBridgePhase ((k : ℤ) - 1) t =
      integerBridgePhase (-1) t * (Complex.exp ((t : ℂ) * Complex.I)) ^ k := by
  unfold integerBridgePhase
  rw [show (((k : ℤ) - 1 : ℤ) : ℂ) * t * Complex.I =
    ((-1 : ℂ) * t * Complex.I) + (k : ℂ) * ((t : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul]
  simp

/-- The literal offspring characteristic is the ordinary probability
generating series on the unit circle, with its `-1` displacement shift. -/
theorem actualBCOffspring_characteristic_series (t : ℝ) :
    integerBridgeCharacteristic actualBCOffspringIncrement t =
      integerBridgePhase (-1) t * ∑' k : ℕ,
        ((rawOffspringWeight k).toReal : ℂ) * (Complex.exp ((t : ℂ) * Complex.I)) ^ k := by
  have hMass (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
    ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k
  rw [integerBridgeCharacteristic, actualBCOffspringIncrement_eq_weighted_atoms,
    MeasureTheory.integral_sum_dirac hMass, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [integerBridgePhase_shift_nat, Complex.real_smul]
  ring

/-- The first two actual offspring coefficients give a quantitative bound
on the modulus of the original integer characteristic function. -/
theorem actualBCOffspring_characteristic_norm_le (t : ℝ) :
    ‖integerBridgeCharacteristic actualBCOffspringIncrement t‖ ≤
      Real.exp (-((rawOffspringWeight 0).toReal * (rawOffspringWeight 1).toReal *
        (1 - Real.cos t))) := by
  let a (k : ℕ) : ℝ := (rawOffspringWeight k).toReal
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have ha (k : ℕ) : 0 ≤ a k := ENNReal.toReal_nonneg
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hA : HasSum a 1 := by
    have hSum : (∑' k : ℕ, rawOffspringWeight k) ≠ ∞ := by
      rw [original_unmarked_offspring_total_one]
      simp
    have h := ENNReal.hasSum_toReal hSum
    rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hSum k),
      original_unmarked_offspring_total_one, ENNReal.toReal_one] at h
    exact h
  let Φ : ℂ := ∑' k : ℕ, (a k : ℂ) * z ^ k
  have hN : Summable (fun k : ℕ => ‖(a k : ℂ) * z ^ k‖) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _),
      norm_pow, hz, one_pow, mul_one] using hA.summable
  have hC : HasSum (fun k : ℕ => (a k : ℂ) * z ^ k) Φ := hN.of_norm.hasSum
  have hR : HasSum (fun k : ℕ => a k * (1 : ℝ) ^ k) 1 := by
    simpa only [one_pow, mul_one] using hA
  have hBound := WP.PositiveConvolution.positive_series_character_exp_bound a 1 zero_le_one ha
    z Φ 1 zero_lt_one hz hC hR
  have hZ : z.re = Real.cos t := by simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos]
  rw [actualBCOffspring_characteristic_series, show (∑' k : ℕ,
    ((rawOffspringWeight k).toReal : ℂ) * (Complex.exp ((t : ℂ) * Complex.I)) ^ k) = Φ from rfl,
    norm_mul, norm_integerBridgePhase, one_mul]
  simpa only [div_one, one_pow, hZ, a] using hBound

end WP.V5.Brownian.BC.OrdinaryOffspring
