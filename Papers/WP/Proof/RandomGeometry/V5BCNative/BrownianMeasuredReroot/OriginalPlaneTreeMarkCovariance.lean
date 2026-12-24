import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkCharacteristic

/-! Conditional Gaussian approximation as a bounded continuous test of
the physical lifetime. The error is uniform over the original shapes. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval BoundedContinuousFunction

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

variable {k m : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

def markWeights (q : PlaneShape m) (r : Fin m) : ℝ :=
  scale m * ∑ i, c i * coeffs q (slot m (t i)) r

def markBound (m : ℕ) : ℝ := scale m * ∑ i, |c i|

theorem markWeights_bound (q : PlaneShape m) (r : Fin m) :
    |markWeights t c q r| ≤ markBound c m := by
  rw [markWeights, abs_mul, abs_of_pos (scale_pos _)]
  apply mul_le_mul_of_nonneg_left _ (scale_pos m).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (coeffs_le q _ _)

theorem markWeights_variance (q : PlaneShape m) :
    (∑ r, markWeights t c q r ^ 2) / 3 =
      (∑ i, ∑ j, c i * c j * overlap q (t i) (t j)) / 2 := by
  have h (r : Fin m) : markWeights t c q r ^ 2 =
      3 / 2 * OddBridge.ratio m * ∑ i, ∑ j, c i * c j *
        (coeffs q (slot m (t i)) r * coeffs q (slot m (t j)) r) := by
    rw [markWeights, mul_pow, scale_sq, pow_two, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he :
      (∑ i, ∑ j, c i * c j * overlap q (t i) (t j)) = OddBridge.ratio m *
        ∑ i, ∑ r, ∑ j, c i * c j * (coeffs q (slot m (t i)) r * coeffs q (slot m (t j)) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm (f := fun r j =>
      c i * c j * (coeffs q (slot m (t i)) r * coeffs q (slot m (t j)) r)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [overlap, mul_left_comm, Finset.mul_sum (f := fun r =>
      coeffs q (slot m (t i)) r * coeffs q (slot m (t j)) r)]
  rw [he]
  ring

def halfCovariance (x : C(I, ℝ)) : ℝ :=
  (∑ i, ∑ j, c i * c j * segmentMin (t i) (t j) x) / 2

theorem continuous_halfCovariance : Continuous (halfCovariance t c) := by
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (segmentMin_lipschitz (t i) (t j)).continuous)

def covarianceBound (m : ℕ) : ℝ :=
  (∑ i, ∑ j, |c i * c j|) * (3 * OddBridge.ratio m) / 2

theorem covariance_error (hm : 0 < m) (q : PlaneShape m) :
    |(∑ r, markWeights t c q r ^ 2) / 3 - halfCovariance t c (centeredShapePath q)| ≤
      covarianceBound c m := by
  rw [markWeights_variance, halfCovariance,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (overlap_error hm q _ _) (abs_nonneg _)

def gaussianTest : C(I, ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (Real.exp (-max 0 (halfCovariance t c x)) : ℂ))
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.max (continuous_halfCovariance t c)).neg))
    1 (fun _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))

private theorem exp_neg_diff (a b : ℝ) (ha : 0 ≤ a) :
    Real.exp (-a) - Real.exp (-b) ≤ |a - b| := by
  have he : Real.exp (-a) * Real.exp (a - b) = Real.exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos (-a)).le
  have hv := mul_le_mul_of_nonneg_left (neg_le_abs (a - b)) (Real.exp_pos (-a)).le
  have hw := mul_le_of_le_one_left (abs_nonneg (a - b))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  linarith

private theorem gauss_diff (a b : ℝ) (ha : 0 ≤ a) :
    |Real.exp (-a) - Real.exp (-max 0 b)| ≤ |a - b| := by
  apply le_trans _ (show |a - max 0 b| ≤ |a - b| from by
    rcases le_total 0 b with h | h
    · rw [max_eq_right h]
    rw [max_eq_left h, sub_zero, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (h.trans ha))]
    linarith)
  apply abs_le.mpr
  have h := exp_neg_diff (max 0 b) a (le_max_left _ _)
  rw [abs_sub_comm] at h
  exact ⟨by linarith, exp_neg_diff _ _ ha⟩

theorem markChar_gaussian (hm : 0 < m) (q : PlaneShape m) (hb : markBound c m ≤ 1) :
    ‖markChar (markWeights t c q) - gaussianTest t c (centeredShapePath q)‖ ≤
      markBound c m ^ 2 + covarianceBound c m := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (markChar_error _ (markWeights_bound t c q) hb) ?_
  change ‖(Real.exp (-((∑ r, markWeights t c q r ^ 2) / 3)) : ℂ) -
    (Real.exp (-max 0 (halfCovariance t c (centeredShapePath q))) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (gauss_diff _ _ (by positivity)).trans (covariance_error t c hm q)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
