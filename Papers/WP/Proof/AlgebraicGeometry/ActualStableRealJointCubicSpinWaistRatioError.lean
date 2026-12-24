import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistRatio

/-! Integrated error for replacing the logarithmic derivative by its first Fourier term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_ratio_error {L E : ℝ} {k : ℤ} {h q : ℝ → ℂ} (hL : 0 < L)
    (hk : k = 1 ∨ k = -1) (hE : E ≤ 1)
    (hc : ContinuousOn h (Icc 0 L)) (hq : Continuous q)
    (hb : ∀ s ∈ Icc (0 : ℝ) L, L * ‖h s - k * τ / L‖ ≤ E) (e : ℂ) :
    (L * (∫ s in (0 : ℝ)..L, 2 * (q s).re) -
      2 * (∫ s in (0 : ℝ)..L, k * (τ + e) / h s * q s).re) ^ 2 ≤
      L ^ 3 * (E + ‖e‖) ^ 2 * (∫ s in (0 : ℝ)..L, ‖q s‖ ^ 2) := by
  let a := fun s => k * (τ + e) / h s
  let F := fun s : ℝ => (L : ℂ) * q s - a s * q s
  have ha : ContinuousOn a (Icc 0 L) :=
    continuousOn_const.div hc fun s hs => (waist_ratio hL hk hE (hb s hs) e).1
  have hi : IntervalIntegrable (fun s => (L : ℂ) * q s) volume 0 L :=
    (continuous_const.mul hq).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s => a s * q s) volume 0 L :=
    (ha.mul hq.continuousOn).intervalIntegrable_of_Icc hL.le
  have hF : IntervalIntegrable F volume 0 L := hi.sub hj
  have hv : L * (∫ s in (0 : ℝ)..L, 2 * (q s).re) -
      2 * (∫ s in (0 : ℝ)..L, k * (τ + e) / h s * q s).re =
      2 * (∫ s in (0 : ℝ)..L, F s).re := by
    have hr : (∫ s in (0 : ℝ)..L, (q s).re) = (∫ s in (0 : ℝ)..L, q s).re :=
      Complex.reCLM.intervalIntegral_comp_comm (hq.intervalIntegrable 0 L)
    unfold F
    rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,hr,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hv]
  let m := ∫ s in (0 : ℝ)..L, ‖q s‖
  have hmean : |2 * (∫ s in (0 : ℝ)..L, F s).re| ≤ L * (E + ‖e‖) * m := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * ‖∫ s in (0 : ℝ)..L, F s‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ ≤ 2 * (∫ s in (0 : ℝ)..L, ‖F s‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hL.le)
          (by norm_num)
      _ ≤ _ := by
        unfold m
        rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hL.le (hF.norm.const_mul 2)
          ((hq.norm.intervalIntegrable _ _).const_mul (L * (E + ‖e‖)))
        intro s hs
        rw [show F s = ((L : ℂ) - a s) * q s by rw [sub_mul],norm_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (waist_ratio hL hk hE (hb s hs) e).2 (norm_nonneg _)
  calc
    _ ≤ (L * (E + ‖e‖) * m) ^ 2 := sq_le_sq.mpr (hmean.trans (le_abs_self _))
    _ = (E + ‖e‖) ^ 2 * (-L * m) ^ 2 := by ring
    _ ≤ (E + ‖e‖) ^ 2 * (L ^ 3 * ∫ s in (0 : ℝ)..L, ‖q s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (waist_cauchy hL.le _ hq.norm) (sq_nonneg _)
    _ = _ := by ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
