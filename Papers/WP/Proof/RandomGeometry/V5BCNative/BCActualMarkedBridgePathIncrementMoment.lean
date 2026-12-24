import Mathlib.Probability.Process.Kolmogorov
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWeightedMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityPath

/-! Uniform fourth moments of the genuine interpolated traversal process. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private def arityIncrementWeights (n : ℕ) (s t : Icc (0 : ℝ) 1) (i : Fin n) : ℝ :=
  actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ)) -
    actualMarkedArityRamp ((n : ℝ) * (s : ℝ) - (i : ℝ))

private theorem arityPathIncrement_eq_weighted {n : ℕ} (s t : Icc (0 : ℝ) 1)
    (x : Fin n → ℕ × ℕ) :
    actualMarkedWordArityPath x t - actualMarkedWordArityPath x s =
      (Real.sqrt (n : ℝ))⁻¹ * actualMarkedWeightedAritySum (arityIncrementWeights n s t) x := by
  change (Real.sqrt (n : ℝ))⁻¹ *
      (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ)) * (((x i).1 : ℝ) - 1)) -
    (Real.sqrt (n : ℝ))⁻¹ *
      (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * (s : ℝ) - (i : ℝ)) * (((x i).1 : ℝ) - 1)) =
      _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  unfold actualMarkedWeightedAritySum arityIncrementWeights
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem integrable_arityPathIncrement_four (n : ℕ) (s t : Icc (0 : ℝ) 1) :
    Integrable (fun x : Fin n → ℕ × ℕ =>
      (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4)
      (actualMarkedWordProbability n) := by
  simp_rw [arityPathIncrement_eq_weighted, mul_pow]
  exact (actualMarkedWeightedAritySum_pow_integrable (arityIncrementWeights n s t) 4).const_mul _

/-- All original unconditioned interpolated traversal laws have one uniform
fourth-moment bound for increments, with the square of the elapsed time. -/
theorem actualMarkedArityPath_increment_four_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s t : Icc (0 : ℝ) 1,
      (∫ x : Fin n → ℕ × ℕ, (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
        ∂actualMarkedWordProbability n) ≤ C * ((t : ℝ) - (s : ℝ))^2 := by
  obtain ⟨C, hC, hMoment⟩ := actualMarkedWeightedArityMoment_four_bound
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    intro s t
    simpa [actualMarkedWordArityPath] using (show 0 ≤ C * ((t : ℝ) - (s : ℝ))^2 by positivity)
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have hOriented (s t : Icc (0 : ℝ) 1) (hst : s ≤ t) :
        (∫ x : Fin n → ℕ × ℕ, (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
          ∂actualMarkedWordProbability n) ≤ C * ((t : ℝ) - (s : ℝ))^2 := by
      let a := arityIncrementWeights n s t
      let q := ∑ i : Fin n, (a i)^2
      have hq : q ≤ (n : ℝ) * ((t : ℝ) - (s : ℝ)) :=
        actualMarkedArityRamp_sum_sq_increment n s t hst
      have hqn : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
      have hs := (sq_le_sq₀ hqn (hqn.trans hq)).2 hq
      simp_rw [arityPathIncrement_eq_weighted, mul_pow]
      rw [integral_const_mul]
      change ((Real.sqrt (n : ℝ))⁻¹)^4 * actualMarkedWeightedArityMoment a 4 ≤ _
      calc
        _ ≤ ((Real.sqrt (n : ℝ))⁻¹)^4 * (C * q^2) :=
          mul_le_mul_of_nonneg_left (hMoment n a) (by positivity)
        _ ≤ ((Real.sqrt (n : ℝ))⁻¹)^4 * (C * ((n : ℝ) * ((t : ℝ) - (s : ℝ)))^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (by positivity)
        _ = _ := by
          rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hn'.le]
          field_simp [hn'.ne']
    intro s t
    rcases le_total s t with h | h
    · exact hOriented s t h
    · have hPow (x : Fin n → ℕ × ℕ) :
        (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4 =
          (actualMarkedWordArityPath x s - actualMarkedWordArityPath x t)^4 := by ring
      simp_rw [hPow]
      rw [show ((t : ℝ) - (s : ℝ))^2 = ((s : ℝ) - (t : ℝ))^2 by ring]
      exact hOriented t s h

/-- A uniform probability bound for excursions of the original traversal
process between two specified times. -/
theorem actualMarkedArityPath_increment_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s t : Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a →
      (actualMarkedWordProbability n).real
        {x | a ≤ |actualMarkedWordArityPath x t - actualMarkedWordArityPath x s|} ≤
        C * ((t : ℝ) - (s : ℝ))^2 / a^4 := by
  obtain ⟨C, hC, hBound⟩ := actualMarkedArityPath_increment_four_bound
  refine ⟨C, hC, fun n s t a ha => ?_⟩
  let X (x : Fin n → ℕ × ℕ) := (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
  let μ := actualMarkedWordProbability n
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hSub : {x : Fin n → ℕ × ℕ | a ≤ |actualMarkedWordArityPath x t -
      actualMarkedWordArityPath x s|} ⊆ {x | a^4 ≤ X x} := by
    intro x hx
    change a ≤ |actualMarkedWordArityPath x t - actualMarkedWordArityPath x s| at hx
    change a^4 ≤ X x
    have h := pow_le_pow_left₀ ha.le hx 4
    rwa [← abs_pow, abs_of_nonneg (by positivity)] at h
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => by
      change 0 ≤ (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
      positivity))
    (integrable_arityPathIncrement_four n s t) (a^4)
  apply (le_div_iff₀ (pow_pos ha 4)).2
  rw [mul_comm _ (a^4)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) (pow_nonneg ha.le _)).trans
    (hMarkov.trans (hBound n s t))

/-- The original unconditioned arity interpolation satisfies the
Kolmogorov moment condition with one constant independent of its length. -/
theorem actualMarkedArityPath_kolmogorov :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      ProbabilityTheory.IsKolmogorovProcess
        (fun (t : Icc (0 : ℝ) 1) (x : Fin n → ℕ × ℕ) => actualMarkedWordArityPath x t)
        (actualMarkedWordProbability n) 4 2 C := by
  obtain ⟨C, hC, hBound⟩ := actualMarkedArityPath_increment_four_bound
  refine ⟨C.toNNReal, fun n => ?_⟩
  apply ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t => measurable_of_countable _) _ (by norm_num) (by norm_num)
  intro s t
  let f (x : Fin n → ℕ × ℕ) := (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
  have hFn (x : Fin n → ℕ × ℕ) :
      edist (actualMarkedWordArityPath x s) (actualMarkedWordArityPath x t) ^ (4 : ℝ) =
        ENNReal.ofReal (f x) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_pow (abs_nonneg _), abs_sub_comm, ← abs_pow,
      abs_of_nonneg (by positivity)]
  simp_rw [hFn]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_arityPathIncrement_four n s t)
    (Filter.Eventually.of_forall (fun x => by
      change 0 ≤ (actualMarkedWordArityPath x t - actualMarkedWordArityPath x s)^4
      positivity))]
  have hDist : edist s t ^ (2 : ℝ) = ENNReal.ofReal (((t : ℝ) - (s : ℝ))^2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, edist_dist]
    change ENNReal.ofReal |(s : ℝ) - (t : ℝ)| ^ (2 : ℕ) = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _), abs_sub_comm, sq_abs]
  rw [hDist]
  change ENNReal.ofReal (∫ x, f x ∂actualMarkedWordProbability n) ≤
    ENNReal.ofReal C * ENNReal.ofReal (((t : ℝ) - (s : ℝ))^2)
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hBound n s t)


end WP.V5.Brownian.BC.OrdinaryOffspring
