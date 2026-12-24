import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Quantitative normal approximation for the conditional products of
characteristic functions along finite spatial branches. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem product_sub_norm_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have his : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hgprod : ‖∏ j ∈ s, g j‖ ≤ 1 :=
      (Finset.norm_prod_le s g).trans (by
        simpa only [Finset.prod_const_one] using
          (Finset.prod_le_prod₀ (s := s) (f := fun j => ‖g j‖) (g := fun _ => (1 : ℝ))
            (fun _ _ => norm_nonneg _) (fun j hj => hg j (his j hj))))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(f i - g i) * (∏ j ∈ s, g j) +
          f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ := by congr 1; ring
      _ ≤ ‖(f i - g i) * (∏ j ∈ s, g j)‖ +
          ‖f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul]
        refine add_le_add ((mul_le_mul_of_nonneg_left hgprod (norm_nonneg _)).trans_eq (mul_one _)) ?_
        exact ((mul_le_mul_of_nonneg_right (hf i (Finset.mem_insert_self ..))
          (norm_nonneg _)).trans_eq (one_mul _)).trans
            (ih (fun j hj => hf j (his j hj)) (fun j hj => hg j (his j hj)))

private theorem exp_neg_sub_linear (v : ℝ) (hv : 0 ≤ v) :
    |Real.exp (-v) - (1-v)| ≤ v^2 := by
  let f (t : ℝ) := Real.exp ((-v)*t)
  let I := Icc (0 : ℝ) 1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hf : ∀ n : ℕ, ContDiff ℝ n f := fun _ => by dsimp [f]; fun_prop
  have hDeriv (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      iteratedDerivWithin n f I t = (-v)^n * f t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hI (hf n).contDiffAt ht]
    exact congrFun (iteratedDeriv_exp_const_mul n (-v)) t
  have hBound (t : ℝ) (ht : t ∈ I) :
      ‖iteratedDerivWithin 2 f I t‖ ≤ v^2 := by
    rw [hDeriv 2 t ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _),neg_sq]
    have hExp : f t ≤ 1 := by
      dsimp [f]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) ht.1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (sq_nonneg v)
  have hTaylor : taylorWithinEval f 1 I 0 1 = 1-v := by
    rw [show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      hDeriv 1 0 (left_mem_Icc.mpr zero_le_one)]
    simp [f, sub_eq_add_neg]
  have h := taylor_mean_remainder_bound (f := f) (a := 0) (b := 1) (x := 1)
    (n := 1) zero_le_one (hf 2).contDiffOn (right_mem_Icc.mpr zero_le_one) hBound
  change ‖f 1 - taylorWithinEval f 1 I 0 1‖ ≤ _ at h
  rw [hTaylor] at h
  simpa [Real.norm_eq_abs,f] using h

/-- At unit argument the characteristic function of a centered law lies
within its third absolute moment of the quadratic expansion. -/
theorem centeredCharFun_unit_quadratic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : MemLp id 3 μ) (h₀ : (∫ x, x ∂μ) = 0) :
    ‖charFun μ 1 - (1 - ((∫ x, x^2 ∂μ : ℝ) : ℂ) / 2)‖ ≤
      (∫ x, |x|^3 ∂μ) / 2 := by
  let I := Icc (0 : ℝ) 1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hf := contDiff_charFun hm
  have hB (t : ℝ) (ht : t ∈ I) :
      ‖iteratedDerivWithin 3 (charFun μ) I t‖ ≤ (∫ x, |x|^3 ∂μ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hI hf.contDiffAt ht, iteratedDeriv_charFun hm,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    ext x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
  have hTaylor : taylorWithinEval (charFun μ) 2 I 0 1 =
      1 - ((∫ x, x^2 ∂μ : ℝ) : ℂ) / 2 := by
    have hT : taylorWithinEval (charFun μ) 2 I 0 1 =
        taylorWithinEval (charFun μ) 2 univ 0 1 := by
      simp only [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      have hk' : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv hI
        (hf.of_le (by exact_mod_cast hk')).contDiffAt (left_mem_Icc.mpr zero_le_one)]
    rw [hT,taylorWithinEval_charFun_zero (hm.mono_exponent (by norm_num))]
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, integral_const,
      probReal_univ, smul_eq_mul, Complex.ofReal_one, Nat.factorial_one, pow_one, one_mul,
      Nat.factorial_two, Nat.cast_ofNat, Complex.ofReal_zero, h₀, mul_zero, add_zero,
      Complex.I_sq, mul_neg, neg_mul, mul_one]
    ring
  have h := taylor_mean_remainder_bound (f := charFun μ) (a := 0) (b := 1) (x := 1)
    (n := 2) zero_le_one hf.contDiffOn (right_mem_Icc.mpr zero_le_one) hB
  change ‖charFun μ 1 - taylorWithinEval (charFun μ) 2 I 0 1‖ ≤ _ at h
  rw [hTaylor] at h
  simpa using h

/-- Quantitative Gaussian approximation for the product of centered
marginal characteristic functions. Each marginal law can be different,
as happens after conditioning on the entire discrete tree. -/
theorem centeredCharFun_product_normal_error {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i ∈ s, MemLp id 3 (μ i)) (h₀ : ∀ i ∈ s, (∫ x, x ∂μ i) = 0) :
    let v (i : ι) := (∫ x, x^2 ∂μ i)/2
    ‖(∏ i ∈ s, charFun (μ i) 1) - (Real.exp (-∑ i ∈ s, v i) : ℂ)‖ ≤
      ∑ i ∈ s, ((∫ x, |x|^3 ∂μ i)/2 + (v i)^2) := by
  dsimp only
  let v (i : ι) := (∫ x, x^2 ∂μ i)/2
  have hv (i : ι) : 0 ≤ v i := div_nonneg (integral_nonneg fun x => sq_nonneg x) (by norm_num)
  have hNormal : (∏ i ∈ s, (Real.exp (-v i) : ℂ)) = (Real.exp (-∑ i ∈ s, v i) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]
  change ‖(∏ i ∈ s, charFun (μ i) 1) - (Real.exp (-∑ i ∈ s, v i) : ℂ)‖ ≤ _
  rw [←hNormal]
  refine (product_sub_norm_le s _ _ (fun i _ => norm_charFun_le_one _) (fun i _ => ?_)).trans ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv i))
  · apply Finset.sum_le_sum
    intro i hi
    have h := centeredCharFun_unit_quadratic (hm i hi) (h₀ i hi)
    have h' := exp_neg_sub_linear (v i) (hv i)
    calc
      ‖charFun (μ i) 1 - (Real.exp (-v i) : ℂ)‖ =
          ‖(charFun (μ i) 1 - (1 - (v i : ℂ))) +
            ((1 - (v i : ℂ)) - (Real.exp (-v i) : ℂ))‖ := by congr 1; ring
      _ ≤ ‖charFun (μ i) 1 - (1 - (v i : ℂ))‖ +
          ‖(1 - (v i : ℂ)) - (Real.exp (-v i) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · simpa only [v, Complex.ofReal_div, Complex.ofReal_ofNat] using h
        · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_sub_comm]
          exact h'

end WP.V5.Brownian.BC.OrdinaryOffspring
