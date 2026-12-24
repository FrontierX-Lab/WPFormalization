import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.ActualModeEnergy

/-! Exact angular orthogonality for the genuine period-one functions. All
finite coefficients retain their actual integer frequencies and complex phase. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

theorem continuous_circleMode (k : ℤ) : Continuous (circleMode k) := by
  unfold circleMode
  fun_prop

theorem circleMode_zero (theta : ℝ) : circleMode 0 theta = 1 := by
  simp [circleMode]

theorem circleMode_add (i j : ℤ) (theta : ℝ) :
    circleMode (i + j) theta = circleMode i theta * circleMode j theta := by
  unfold circleMode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem circleMode_conj (k : ℤ) (theta : ℝ) :
    conj (circleMode k theta) = circleMode (-k) theta := by
  unfold circleMode
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring

theorem integral_circleMode (k : ℤ) :
    (∫ theta in (0 : ℝ)..1, circleMode k theta) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, circleMode_zero]
  · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim)]
    let c : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero
          (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have heq : circleMode k = fun theta : ℝ => Complex.exp (c * theta) := by
      funext theta
      unfold circleMode c
      congr 1
      push_cast
      ring
    rw [heq, integral_exp_mul_complex hc]
    simp [c, Complex.exp_int_mul_two_pi_mul_I]

theorem integral_circleMode_pair (i j : ℤ) :
    (∫ theta in (0 : ℝ)..1, conj (circleMode i theta) * circleMode j theta) =
      if i = j then 1 else 0 := by
  have heq : (fun theta : ℝ => conj (circleMode i theta) * circleMode j theta) =
      circleMode (j - i) := by
    funext theta
    rw [circleMode_conj, sub_eq_add_neg, circleMode_add]
    exact mul_comm _ _
  rw [heq, integral_circleMode]
  by_cases hij : i = j
  · simp [hij]
  · simp [sub_ne_zero.mpr (Ne.symm hij), hij]

/-- Parseval for an arbitrary finite set of the actual period-one modes.
This is an exact integral identity, not a coefficient-norm definition. -/
theorem finite_circle_modes_parseval (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ theta in (0 : ℝ)..1, ‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2) =
      ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hpoint (theta : ℝ) :
      (‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2 : ℝ) =
        (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
          (conj (circleMode i theta) * circleMode j theta)).re := by
    have hcomplex : ((‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
          (conj (circleMode i theta) * circleMode j theta) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact congrArg Complex.re hcomplex
  have hint (i j : ℤ) : IntervalIntegrable
      (fun theta : ℝ => conj (c i) * c j * (conj (circleMode i theta) * circleMode j theta))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((Complex.continuous_conj.comp (continuous_circleMode i)).mul (continuous_circleMode j))
  have hrow (i : ℤ) : IntervalIntegrable
      (fun theta : ℝ => ∑ j ∈ s,
        conj (c i) * c j * (conj (circleMode i theta) * circleMode j theta)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold circleMode
    fun_prop
  have hsum : IntervalIntegrable
      (fun theta : ℝ => ∑ i ∈ s, ∑ j ∈ s,
        conj (c i) * c j * (conj (circleMode i theta) * circleMode j theta)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold circleMode
    fun_prop
  rw [show (fun theta : ℝ => ‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2) =
      fun theta => (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
        (conj (circleMode i theta) * circleMode j theta)).re from funext hpoint]
  have hre := Complex.reCLM.intervalIntegral_comp_comm hsum
  change (∫ theta in (0 : ℝ)..1,
      (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
        (conj (circleMode i theta) * circleMode j theta)).re) =
    (∫ theta in (0 : ℝ)..1, ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j *
        (conj (circleMode i theta) * circleMode j theta)).re at hre
  rw [hre]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hint _ j),
    intervalIntegral.integral_const_mul, integral_circleMode_pair]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * (if i = j then 1 else 0)) =
      ∑ i ∈ s, conj (c i) * c i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_ite, hi]
  rw [hdiag]
  change Complex.reCLM (∑ i ∈ s, conj (c i) * c i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

end WP.V5.Stage1.FermiCollar
