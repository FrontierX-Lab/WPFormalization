import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelBetaCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact Beta-to-Abel integral substitution for the free Green row. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- The normalized real Beta integrand before the common factor (1/π). -/
def greenNormalizedBetaIntegrand (s a x : ℝ) : ℝ :=
  (4 : ℝ) ^ (s - 1) * x ^ (s - 1) * (1 - x) ^ (s - 1) /
    (4 * x + greenAbelDisplacement a) ^ s

/-- The real Abel integrand on the unit coordinate ray. -/
def greenAbelUnitIntegrand (s a y : ℝ) : ℝ :=
  y ^ (s - 1) / Real.sqrt ((1 - y) * (1 - a ^ 2 * y))

private theorem beta_den_pos (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) :
    0 < 4 * x + greenAbelDisplacement a := by
  unfold greenAbelDisplacement
  exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (pow_pos (sub_pos.mpr ha') 2) ha)

private def greenBetaJacobian (a x : ℝ) : ℝ :=
  4 / (a * (4 * x + greenAbelDisplacement a)) *
    (1 - a * greenAbelBetaCoordinate a x - 2 * x)

private theorem green_beta_numerator_ne (a x : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hx : 0 ≤ x) (hTurn : x ≠ (1 - a) / 2) :
    1 - a * greenAbelBetaCoordinate a x - 2 * x ≠ 0 := by
  rw [green_abel_beta_jacobian_factor a x ha ha' hx]
  apply div_ne_zero _ (beta_den_pos a x ha ha' hx).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hTurn.symm))
    (add_pos_of_nonneg_of_pos hx (div_pos (sub_pos.mpr ha') (by positivity))).ne'

private theorem green_beta_jacobian_sign (a x : ℝ) (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) :
    (x ≤ (1 - a) / 2 → 0 ≤ greenBetaJacobian a x) ∧
      ((1 - a) / 2 ≤ x → greenBetaJacobian a x ≤ 0) := by
  let T := (1 - a) / 2
  have hAdd : 0 < x + (1 - a) / (2 * a) :=
    add_pos_of_nonneg_of_pos hx (div_pos (sub_pos.mpr ha') (by positivity))
  have hd := beta_den_pos a x ha ha' hx
  have hBase : 0 ≤ 4 / (a * (4 * x + greenAbelDisplacement a)) :=
    div_nonneg (by norm_num) (mul_nonneg ha.le hd.le)
  unfold greenBetaJacobian
  rw [green_abel_beta_jacobian_factor a x ha ha' hx]
  constructor
  · intro h
    exact mul_nonneg hBase
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) hAdd.le) hd.le)
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hBase
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (sub_nonpos.mpr h)) hAdd.le) hd.le)

private theorem green_beta_abel_scaling (s a x : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hTurn : x ≠ (1 - a) / 2) :
    greenNormalizedBetaIntegrand s a x =
      (a ^ s / 4) * (|greenBetaJacobian a x| *
        greenAbelUnitIntegrand s a (greenAbelBetaCoordinate a x)) := by
  let d := 4 * x + greenAbelDisplacement a
  let y := greenAbelBetaCoordinate a x
  let b := 1 - a * y - 2 * x
  have hd : 0 < d := beta_den_pos a x ha ha' hx.1.le
  have hb : b ≠ 0 := green_beta_numerator_ne a x ha ha' hx.1.le hTurn
  have hBase : 0 ≤ (4 : ℝ) / (a * d) := div_nonneg (by norm_num) (mul_nonneg ha.le hd.le)
  have hSqrt : Real.sqrt ((1 - y) * (1 - a ^ 2 * y)) = |b| := by
    rw [show (1 - y) * (1 - a ^ 2 * y) = b ^ 2 from
      green_abel_beta_discriminant a x ha ha' hx.1.le, Real.sqrt_sq_eq_abs]
  have hy : y ^ (s - 1) =
      ((4 : ℝ) ^ (s - 1) * x ^ (s - 1) * (1 - x) ^ (s - 1)) /
        (a ^ (s - 1) * d ^ (s - 1)) := by
    change (4 * x * (1 - x) / (a*d)) ^ (s-1) = _
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
    have h4x : 0 ≤ 4*x := mul_nonneg (by norm_num) hx0
    rw [Real.div_rpow (mul_nonneg h4x hx1) (mul_nonneg ha.le hd.le),
      Real.mul_rpow h4x hx1,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx0,
      Real.mul_rpow ha.le hd.le]
  have hPow (q : ℝ) (hq : 0 < q) : q ^ s = q ^ (s - 1) * q := by
    calc
      q ^ s = q ^ (s-1+1) := by rw [sub_add_cancel]
      _ = q ^ (s-1) * q := by rw [Real.rpow_add hq, Real.rpow_one]
  change (4 : ℝ) ^ (s - 1) * x ^ (s - 1) * (1 - x) ^ (s - 1) / d ^ s =
    (a ^ s / 4) * (|(4 / (a*d)) * b| *
      (y ^ (s - 1) / Real.sqrt ((1 - y) * (1 - a ^ 2 * y))))
  rw [hSqrt,abs_mul,abs_of_nonneg hBase,hy,hPow d hd,hPow a ha]
  have haPow : a ^ (s-1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hdPow : d ^ (s-1) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
  field_simp [ha.ne',hd.ne',haPow,hdPow,abs_ne_zero.mpr hb]

private theorem green_beta_integrand_interval_integrable (s a : ℝ) (hs : 1 < s)
    (ha : 0 < a) (ha' : a < 1) {u v : ℝ} (hu : u ∈ Icc 0 1) (_hv : v ∈ Icc 0 1)
    (huv : u ≤ v) :
    IntervalIntegrable (greenNormalizedBetaIntegrand s a) volume u v := by
  have hPow : Continuous (fun q : ℝ => q ^ (s - 1)) :=
    continuous_iff_continuousAt.mpr (fun q => Real.continuousAt_rpow_const q _ (Or.inr (by linarith)))
  have hPowS : Continuous (fun q : ℝ => q ^ s) :=
    continuous_iff_continuousAt.mpr (fun q => Real.continuousAt_rpow_const q _ (Or.inr (by linarith)))
  have hDen : Continuous (fun x : ℝ => (4 * x + greenAbelDisplacement a) ^ s) :=
    hPowS.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hNum : Continuous (fun x : ℝ => (4 : ℝ) ^ (s - 1) * x ^ (s - 1) * (1 - x) ^ (s - 1)) :=
    (continuous_const.mul hPow).mul (hPow.comp (continuous_const.sub continuous_id))
  have hF : ContinuousOn (greenNormalizedBetaIntegrand s a) (Icc u v) :=
    hNum.continuousOn.div hDen.continuousOn (fun x hx =>
      (Real.rpow_pos_of_pos (beta_den_pos a x ha ha' (hu.1.trans hx.1)) _).ne')
  exact hF.intervalIntegrable_of_Icc huv

set_option maxHeartbeats 500000 in
/-- Both monotonic branches of the exact Beta substitution give the
same unit Abel integral, with their full physical coefficient. -/
theorem green_abel_beta_integral (s a : ℝ) (hs : 1 < s) (ha : 0 < a) (ha' : a < 1) :
    (∫ x in (0 : ℝ)..1, greenNormalizedBetaIntegrand s a x) =
      (a ^ s / 2) * ∫ y in (0 : ℝ)..1, greenAbelUnitIntegrand s a y := by
  let T := (1 - a) / 2
  let Y := greenAbelBetaCoordinate a
  let dY := greenBetaJacobian a
  let B := greenNormalizedBetaIntegrand s a
  let G := greenAbelUnitIntegrand s a
  have hT₀ : 0 < T := half_pos (sub_pos.mpr ha')
  have hT₁ : T < 1 := by dsimp [T]; linarith
  obtain ⟨hY0,hYT,hY1⟩ := green_abel_beta_coordinate_endpoints a ha ha'
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt Y (dY x) x :=
    green_abel_beta_coordinate_hasDerivAt a x ha ha' hx
  have hL : (∫ x in (0 : ℝ)..T, dY x * G (Y x)) = ∫ y in (0 : ℝ)..1, G y := by
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Y) (f' := dY) (g := G) (a := 0) (b := T)
      (by
        rw [uIcc_of_le hT₀.le]
        exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (by
        rw [min_eq_left hT₀.le,max_eq_right hT₀.le]
        exact fun x hx => hd x hx.1.le)
      (by
        rw [min_eq_left hT₀.le,max_eq_right hT₀.le]
        exact fun x hx => (green_beta_jacobian_sign a x ha ha' hx.1.le).1 hx.2.le)
    simpa only [smul_eq_mul,Function.comp_def,show Y 0 = 0 from hY0,show Y T = 1 from hYT] using h
  have hR : (∫ x in T..(1 : ℝ), dY x * G (Y x)) = -(∫ y in (0 : ℝ)..1, G y) := by
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (f := Y) (f' := dY) (g := G) (a := T) (b := 1)
      (by
        rw [uIcc_of_le hT₁.le]
        exact fun x hx => (hd x (hT₀.le.trans hx.1)).continuousAt.continuousWithinAt)
      (by
        rw [min_eq_left hT₁.le,max_eq_right hT₁.le]
        exact fun x hx => hd x (hT₀.le.trans hx.1.le))
      (by
        rw [min_eq_left hT₁.le,max_eq_right hT₁.le]
        exact fun x hx => (green_beta_jacobian_sign a x ha ha' (hT₀.le.trans hx.1.le)).2 hx.1.le)
    simpa only [smul_eq_mul,Function.comp_def,show Y 1 = 0 from hY1,show Y T = 1 from hYT,
      intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1)] using h
  have hBLeft : (∫ x in (0 : ℝ)..T, B x) =
      (a ^ s / 4) * (∫ x in (0 : ℝ)..T, dY x * G (Y x)) := by
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hT₀.le,
      intervalIntegral.integral_of_le hT₀.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hSign := (green_beta_jacobian_sign a x ha ha' hx.1.le).1 hx.2.le
    simpa only [B,Y,G,dY,abs_of_nonneg hSign] using
      green_beta_abel_scaling s a x ha ha' ⟨hx.1,hx.2.trans hT₁⟩ hx.2.ne
  have hBRight : (∫ x in T..(1 : ℝ), B x) =
      -(a ^ s / 4) * (∫ x in T..(1 : ℝ), dY x * G (Y x)) := by
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hT₁.le,
      intervalIntegral.integral_of_le hT₁.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hSign := (green_beta_jacobian_sign a x ha ha' (hT₀.le.trans hx.1.le)).2 hx.1.le
    simpa only [B,Y,G,dY,abs_of_nonpos hSign,neg_mul,mul_neg] using
      green_beta_abel_scaling s a x ha ha' ⟨hT₀.trans hx.1,hx.2⟩ hx.1.ne'
  have hT : T ∈ Icc (0 : ℝ) 1 := ⟨hT₀.le,hT₁.le⟩
  have hB0 : IntervalIntegrable B volume 0 T :=
    green_beta_integrand_interval_integrable s a hs ha ha' (by norm_num) hT hT₀.le
  have hB1 : IntervalIntegrable B volume T 1 :=
    green_beta_integrand_interval_integrable s a hs ha ha' hT (by norm_num) hT₁.le
  change (∫ x in (0 : ℝ)..1, B x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hB0 hB1,hBLeft,hBRight,hL,hR]
  ring

end WP.V5.Spectral.SchulzeExact
