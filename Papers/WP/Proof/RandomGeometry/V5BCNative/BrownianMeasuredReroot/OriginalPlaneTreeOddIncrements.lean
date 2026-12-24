import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddFourth

/-! Fourth moments and tail bounds for the actual continuous interpolation. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

variable {m : ℕ}

private def coeff (n : ℕ) (s t : I) (i : Fin n) : ℝ :=
  actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - i.val) -
  actualMarkedArityRamp ((n : ℝ) * (s : ℝ) - i.val)

private theorem coeff_bounds (n : ℕ) (s t : I) (hst : s ≤ t) (i : Fin n) :
    coeff n s t i ∈ Icc (0 : ℝ) 1 := by
  unfold coeff actualMarkedArityRamp
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _
      (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (show (s : ℝ) ≤ (t : ℝ) from hst) (Nat.cast_nonneg n)) _)))
  · exact (sub_le_self _ (le_min zero_le_one (le_max_left _ _))).trans (min_le_left _ _)

private theorem path_increment (w : OddBridge m) (s t : I) :
    w.rootedPath.1 t - w.rootedPath.1 s =
      (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹ *
        ∑ i, coeff (2 * m + 1) s t i * w.sign i := by
  let n := 2 * m + 1
  change (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin n,
    actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - i.val) * (((w.arityWord i).1 : ℝ) - 1)) -
    (Real.sqrt (n : ℝ))⁻¹ * (∑ i : Fin n,
    actualMarkedArityRamp ((n : ℝ) * (s : ℝ) - i.val) * (((w.arityWord i).1 : ℝ) - 1)) = _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff, sign, actualBCMarkedOffspringStep, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, sub_mul]
  rfl

theorem fourth_path_increment (m : ℕ) {s t : I} (hst : s ≤ t) :
    (∑ w : OddBridge m, (uniform m w).toReal *
      (w.rootedPath.1 t - w.rootedPath.1 s) ^ 4) ≤ 169 * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  let n := 2 * m + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hm := fourth_weighted (m := m) _ (coeff_bounds n s t hst)
  have ha : ∑ i, coeff n s t i = (n : ℝ) * ((t : ℝ) - (s : ℝ)) := by
    unfold coeff
    rw [Finset.sum_sub_distrib, actualMarkedArityRamp_sum_time, actualMarkedArityRamp_sum_time,
      mul_sub]
  rw [ha] at hm
  have fact (w : OddBridge m) :
      (uniform m w).toReal * (w.rootedPath.1 t - w.rootedPath.1 s) ^ 4 =
      (Real.sqrt (n : ℝ))⁻¹ ^ 4 *
        ((uniform m w).toReal * (∑ i, coeff n s t i * w.sign i) ^ 4) := by
    rw [path_increment, mul_pow, mul_left_comm]
  simp_rw [fact]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hn.le]
  field_simp [hn.ne']

theorem path_increment_tail (m : ℕ) [MeasurableSpace (OddBridge m)]
    [MeasurableSingletonClass (OddBridge m)] (s t : I) (hst : s ≤ t) (u : ℝ) (hu : 0 < u) :
    (uniform m).toMeasure.real {w | u ≤ |w.rootedPath.1 t - w.rootedPath.1 s|} ≤
      169 * ((t : ℝ) - (s : ℝ)) ^ 2 / u ^ 4 := by
  let X (w : OddBridge m) := (w.rootedPath.1 t - w.rootedPath.1 s) ^ 4
  let μ := (uniform m).toMeasure
  have hsub : {w : OddBridge m | u ≤ |w.rootedPath.1 t - w.rootedPath.1 s|} ⊆
      {w | u ^ 4 ≤ X w} := by
    intro w hw
    change u ≤ |w.rootedPath.1 t - w.rootedPath.1 s| at hw
    have h := pow_le_pow_left₀ hu.le hw 4
    rw [← abs_pow, abs_of_nonneg (by positivity)] at h
    exact h
  have hi : Integrable X μ := Integrable.of_finite
  have hX : ∀ w, 0 ≤ X w := fun w => by unfold X; positivity
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX) hi (u ^ 4)
  apply (le_div_iff₀ (pow_pos hu 4)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub)
    (pow_nonneg hu.le _)).trans (hMarkov.trans ?_)
  unfold μ
  rw [PMF.integral_eq_sum]
  exact fourth_path_increment m hst

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
