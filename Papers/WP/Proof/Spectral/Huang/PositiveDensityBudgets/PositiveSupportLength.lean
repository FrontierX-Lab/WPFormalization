import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicBound

/-! Uniform convolution bounds and a linear parabolic estimate at the given support length. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PositiveBudgets
open Set MeasureTheory DetectorProof CriticalCountProof ActualTraceDeterministic

/-- Keep the original support length even when it is smaller than one. -/
theorem convolution_bounds_at_length (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hs : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B := by
  have hc := bump_convolution_continuous b
  have hcs := bump_convolution_compact b
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  have hB : 0 ≤ max 0 M := le_max_left _ _
  have hb (x : ℝ) : |huangBumpConvolution b x| ≤ max 0 M :=
    (Real.norm_eq_abs _ ▸ hM x : |huangBumpConvolution b x| ≤ M).trans (le_max_right _ _)
  have hz (x : ℝ) (hx : L < |x|) : huangBumpConvolution b x = 0 := by
    by_contra he
    exact hx.not_ge (abs_le.mpr (hs (subset_closure (show
      x ∈ Function.support (huangBumpConvolution b) from he))))
  refine ⟨_, hB, ?_⟩
  intro j hj
  obtain ⟨hpc, _, hpe, hpb, hps⟩ := positive_convolution_power_properties
    _ L _ hc hcs (bump_convolution_even b) (bump_convolution_nonneg b)
    (bump_convolution_integral_one b) hB hb hz (j - 1)
  rw [huangConvolutionTest, ite_eq_right (show j ≠ 0 by omega)]
  refine ⟨by positivity, hB, hpc.measurable, hpe, hpb, ?_⟩
  simpa only [Nat.sub_add_cancel hj] using hps

private theorem moving_harmonic_bound (L : ℝ) (Q : ℕ) (hL : 0 < L) (hQ : 1 ≤ Q)
    (r : ℝ) (hr : r ≤ (Q : ℝ) * L) :
    ∑ k ∈ Finset.Icc 1 ⌊2 * truncationHeight L Q * Real.sinh (r / 2)⌋₊, (k : ℝ)⁻¹ ≤
      (1 + Real.log 3 + 3 * L / 2) * (Q : ℝ) := by
  let z := 2 * truncationHeight L Q * Real.sinh (r / 2)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hZ : z ≤ 3 * Real.exp (3 * L * Q / 2) := by
    have hS : 2 * Real.sinh (r / 2) ≤ Real.exp ((Q : ℝ) * L / 2) := by
      rw [Real.sinh_eq]
      linarith only [Real.exp_pos (-(r / 2)), Real.exp_le_exp.mpr
        (show r / 2 ≤ (Q : ℝ) * L / 2 by linarith only [hr])]
    calc
      z = truncationHeight L Q * (2 * Real.sinh (r / 2)) := by unfold z; ring
      _ ≤ truncationHeight L Q * Real.exp ((Q : ℝ) * L / 2) :=
        mul_le_mul_of_nonneg_left hS (by unfold truncationHeight; positivity)
      _ = _ := by
        rw [truncationHeight, mul_assoc, ← Real.exp_add]
        ring_nf
  by_cases hz : 1 ≤ z
  · have hlog := Real.log_le_log (zero_lt_one.trans_le hz) hZ
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hH := harmonic_floor_le_one_add_log z hz
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hH
    simp only [Rat.cast_inv, Rat.cast_natCast] at hH
    apply hH.trans
    nlinarith only [hlog, hq, mul_le_mul_of_nonneg_left hq h3]
  · have hzero : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hz)
    rw [show ⌊2 * truncationHeight L Q * Real.sinh (r / 2)⌋₊ = 0 from hzero,
      Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.sum_empty]
    positivity

/-- For p=z the Abel radial function is fixed. Only the cusp harmonic cutoff grows. -/
theorem base_parabolic_at_length (b : HuangBump) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ C * (Q : ℝ) := by
  let f := huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))
  let K := fun r => radialKernel f r * Real.cosh (r / 2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b _
  have hc : HasCompactSupport f := by
    have he : f = huangBumpConvolution b := by
      unfold f
      rw [mul_one, ← pow_one (Polynomial.X : Polynomial ℝ), polynomialTest_X_pow]
      rfl
    rw [he]
    exact bump_convolution_compact b
  have hd := hs.continuous_deriv (by simp)
  have hi : IntegrableOn K (Ioi 0) volume :=
    (abel_weighted_absolute_integral (deriv f) hd.measurable
      (hd.integrable_of_hasCompactSupport hc.deriv).integrableOn).1
  let c := 1 + Real.log 3 + 3 * L / 2
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    unfold c
    positivity
  have hI : 0 ≤ ∫ r in Ioi 0, |K r| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨2 * (∫ r in Ioi 0, |K r|) * c, by positivity, ?_⟩
  intro Q hQ
  let Z := fun r => ∑ k ∈ Finset.Icc 1 ⌊2 * truncationHeight L Q *
    Real.sinh (r / 2)⌋₊, (k : ℝ)⁻¹
  let T := (Q : ℝ) * L
  have hsub : Ioc 0 T ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hmono : (∫ r in Ioc 0 T, |K r|) ≤ ∫ r in Ioi 0, |K r| :=
    setIntegral_mono_set hi.abs (ae_of_all _ fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall hsub)
  change |2 * ∫ r in Icc 0 T, K r * Z r| ≤ _
  rw [integral_Icc_eq_integral_Ioc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (∫ r in Ioc 0 T, |K r| * (c * Q)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hi.mono_set hsub).abs.mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hz : 0 ≤ Z r := Finset.sum_nonneg fun _ _ => by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left (moving_harmonic_bound L Q hL hQ r hr.2) (abs_nonneg _)
    _ = 2 * (∫ r in Ioc 0 T, |K r|) * c * Q := by rw [integral_mul_const]; ring
    _ ≤ _ := by gcongr

end WP.V5.Spectral.PositiveBudgets
