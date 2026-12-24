import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedMoments

/-! Polynomial moments of the original increment used in the physical marked bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The original integer offspring increment has all absolute polynomial
moments, by the actual exponential moment of the angular vertex weights. -/
theorem actualBCOffspringIncrement_integrable_abs_pow (p : ℕ) :
    Integrable (fun z : ℤ => |(z : ℝ)|^p) actualBCOffspringIncrement := by
  obtain ⟨δ, hδ, hδSum⟩ := original_offspring_exponential_moment
  have hSum := (ENNReal.hasSum_toReal hδSum).summable
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hSum
  let C : ℝ := ((p.factorial : ℝ) / δ^p) * Real.exp δ
  have hPoly (k : ℕ) : |(k : ℝ) - 1|^p ≤ C * Real.exp (δ * (k : ℝ)) := by
    have hK : 0 ≤ (k : ℝ) := by positivity
    have hA : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hB := Real.pow_div_factorial_le_exp (δ * ((k : ℝ) + 1))
      (show 0 ≤ δ * ((k : ℝ) + 1) by positivity) p
    have hp : 0 < ((p.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hD : 0 < δ^p := pow_pos hδ _
    have hBound : ((k : ℝ) + 1)^p ≤ ((p.factorial : ℝ) / δ^p) *
        Real.exp (δ * ((k : ℝ) + 1)) := by
      have hMul := (div_le_iff₀ hp).1 hB
      rw [mul_pow] at hMul
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hD).2 (by simpa only [mul_comm] using hMul)
    refine (pow_le_pow_left₀ (abs_nonneg _) hA p).trans (hBound.trans_eq ?_)
    rw [mul_add, mul_one, Real.exp_add]
    unfold C
    ring
  have hP : Summable (fun k : ℕ => (rawOffspringWeight k).toReal * |(k : ℝ) - 1|^p) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hSum.mul_left C)
    intro k
    have hc : 0 ≤ (rawOffspringWeight k).toReal := ENNReal.toReal_nonneg
    calc
      _ ≤ (rawOffspringWeight k).toReal * (C * Real.exp (δ * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (hPoly k) hc
      _ = _ := by ring
  rw [actualBCOffspringIncrement_eq_weighted_atoms]
  apply integrable_sum_dirac
    (fun k => ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k)
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Real.norm_eq_abs,
    abs_pow, abs_abs] using hP

/-- The first coordinate of the original marked law inherits the full
polynomial integrability of the actual unmarked offspring increment. -/
theorem actualBCMarkedOffspring_increment_abs_pow_integrable (p : ℕ) :
    Integrable (fun m : ℕ × ℕ => |(m.1 : ℝ) - 1|^p) actualBCMarkedOffspring := by
  let X (m : ℕ × ℕ) := (actualBCMarkedOffspringStep m).1
  let f (z : ℤ) := |(z : ℝ)|^p
  have hX : Measurable X := measurable_of_countable _
  have hf : Measurable f := measurable_of_countable _
  have h := actualBCOffspringIncrement_integrable_abs_pow p
  rw [← actualBCMarkedOffspring_map_increment] at h
  have h' := (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).1 h
  change Integrable (fun m : ℕ × ℕ => |((X m : ℤ) : ℝ)|^p) actualBCMarkedOffspring at h'
  simpa only [X, actualBCMarkedOffspringStep, Int.cast_sub, Int.cast_natCast, Int.cast_one] using h'

end WP.V5.Brownian.BC.OrdinaryOffspring
