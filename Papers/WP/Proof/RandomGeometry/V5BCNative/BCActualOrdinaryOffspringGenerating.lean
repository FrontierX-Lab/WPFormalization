import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryOffspringQuadraticRemainder

/-! At unit fugacity the quadratic remainder of the true arity series
is half the variance of the actual centered black offspring law. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev p (k : ℕ) : ℝ := (rawOffspringWeight k).toReal

/-- Probability generating function of the original black offspring count. -/
def originalOrdinaryOffspringPgf (s : ℝ) : ℝ := ∑' k : ℕ, p k * s ^ k

private theorem rawOffspringWeight_finite (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
  ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k

private theorem offspring_probability_hasSum : HasSum p 1 := by
  have h : ∑' k : ℕ, rawOffspringWeight k ≠ ∞ := by
    rw [original_unmarked_offspring_total_one]
    simp
  have hs := ENNReal.hasSum_toReal h
  rwa [← ENNReal.tsum_toReal_eq rawOffspringWeight_finite,
    original_unmarked_offspring_total_one, ENNReal.toReal_one] at hs

private theorem offspring_first_moment_hasSum : HasSum (fun k : ℕ => p k * (k : ℝ)) 1 := by
  have h : ∑' k : ℕ, (k : ℝ≥0∞) * rawOffspringWeight k ≠ ∞ := by
    rw [original_ordinary_offspring_mean_one]
    simp
  have hs := ENNReal.hasSum_toReal h
  rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top h k),
    original_ordinary_offspring_mean_one, ENNReal.toReal_one] at hs
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] using hs

private theorem offspring_centered_square_hasSum : HasSum (fun k : ℕ => p k * ((k : ℝ) - 1)^2)
    (∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement) := by
  have h := actualBCOffspringIncrement_integrable_sq
  rw [actualBCOffspringIncrement_eq_weighted_atoms,
    integrable_sum_dirac_iff rawOffspringWeight_finite] at h
  have hS : Summable (fun k : ℕ => p k * ((k : ℝ) - 1)^2) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (_ : ℝ))] using h
  rw [actualBCOffspringIncrement_eq_weighted_atoms, integral_sum_dirac rawOffspringWeight_finite]
  convert hS.hasSum using 1
  congr 1
  funext k
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, smul_eq_mul]

private theorem offspring_uncentered_square_summable : Summable (fun k : ℕ => p k * (k : ℝ)^2) := by
  have hD := (offspring_centered_square_hasSum.summable.add
    (offspring_first_moment_hasSum.summable.mul_left 2)).sub offspring_probability_hasSum.summable
  apply hD.congr
  intro k
  ring

private theorem offspring_factorial_second_hasSum : HasSum (fun k : ℕ => p k *
    ((k : ℝ) * ((k : ℝ) - 1) / 2)) ((∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement) / 2) := by
  have h := offspring_centered_square_hasSum.add
    (offspring_first_moment_hasSum.sub offspring_probability_hasSum)
  have h' := h.div_const 2
  simp only [sub_self, add_zero] at h'
  have hEq : (fun k : ℕ => (p k * ((k : ℝ) - 1)^2 + (p k * (k : ℝ) - p k)) / 2) =
      fun k : ℕ => p k * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
    funext k
    ring
  rw [← hEq]
  exact h'

private theorem normalized_offspring_quadratic_at (s : ℝ) (hs : s ∈ Ioo 0 1) :
    (originalOrdinaryOffspringPgf s - s) / (s - 1)^2 =
      ∑' k : ℕ, p k * offspringQuadraticTerm k s := by
  let R (k : ℕ) := p k * offspringQuadraticTerm k s
  have hR : Summable R := by
    apply offspring_uncentered_square_summable.of_nonneg_of_le
    · intro k
      exact mul_nonneg ENNReal.toReal_nonneg (offspringQuadraticTerm_bounds k ⟨hs.1.le, hs.2.le⟩).1
    · intro k
      exact mul_le_mul_of_nonneg_left
        (offspringQuadraticTerm_bounds k ⟨hs.1.le, hs.2.le⟩).2 ENNReal.toReal_nonneg
  have hExp := (offspring_probability_hasSum.add
    (offspring_first_moment_hasSum.mul_right (s - 1))).add (hR.hasSum.mul_left ((s - 1)^2))
  have hExpanded : HasSum (fun k : ℕ => p k * s ^ k)
      (1 + 1 * (s - 1) + (s - 1)^2 * (∑' k : ℕ, R k)) := by
    have hEq : (fun k : ℕ => (p k + p k * (k : ℝ) * (s - 1)) + (s - 1)^2 * R k) =
        fun k : ℕ => p k * s ^ k := by
      funext k
      rw [pow_eq_affine_add_offspringQuadraticTerm s k]
      dsimp [R]
      ring
    rw [← hEq]
    exact hExp
  have hEq : HasSum (fun k : ℕ => p k * s ^ k) (s + (s - 1)^2 * (∑' k : ℕ, R k)) := by
    convert hExpanded using 1
    ring
  rw [originalOrdinaryOffspringPgf, hEq.tsum_eq, add_sub_cancel_left]
  field_simp [sub_ne_zero.mpr hs.2.ne]
  rfl

/-- The precise quadratic coefficient of the native arity series at its
critical unit fugacity is half the actual black offspring variance. -/
theorem originalOrdinaryOffspringPgf_quadratic_limit :
    Tendsto (fun s : ℝ => (originalOrdinaryOffspringPgf s - s) / (s - 1)^2)
      (𝓝[<] (1 : ℝ)) (𝓝 ((∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement) / 2)) := by
  have h := weighted_offspringQuadraticTerm_tendsto p
    (fun _ => ENNReal.toReal_nonneg) offspring_uncentered_square_summable
  rw [offspring_factorial_second_hasSum.tsum_eq] at h
  apply h.congr'
  filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hPos hLt
  exact (normalized_offspring_quadratic_at s ⟨hPos, hLt⟩).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
