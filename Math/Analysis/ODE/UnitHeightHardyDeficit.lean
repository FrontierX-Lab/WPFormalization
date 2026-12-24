import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! At a Dirichlet horocycle, the sharp Hardy deficit controls both mass and
radial energy on the fixed height-one-to-two collar. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory InnerProductSpace
open scoped Topology

namespace WP.Analysis

private theorem norm_sq_le_unit_collar_derivative_integral {g dg : ℝ → ℂ}
    (hg : ∀ y ∈ Icc (1 : ℝ) 2, HasDerivAt g (dg y) y)
    (hd : ContinuousOn dg (Icc (1 : ℝ) 2)) (h0 : g 1 = 0)
    {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 2) :
    ‖g y‖ ^ 2 ≤ ∫ t in (1 : ℝ)..2, ‖dg t‖ ^ 2 := by
  have hSub : Icc (1 : ℝ) y ⊆ Icc 1 2 := Icc_subset_Icc le_rfl hy.2
  have hd' := hd.mono hSub
  have hdInt := hd'.intervalIntegrable_of_Icc (μ := volume) hy.1
  have hN := hd'.norm.intervalIntegrable_of_Icc (μ := volume) hy.1
  have hS : IntervalIntegrable (fun t => ‖dg t‖ ^ 2) volume 1 y :=
    (hd'.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hy.1
  let A := ∫ t in (1 : ℝ)..y, ‖dg t‖
  let Q := ∫ t in (1 : ℝ)..y, ‖dg t‖ ^ 2
  have hFund : (∫ t in (1 : ℝ)..y, dg t) = g y := by
    have hD (t : ℝ) (ht : t ∈ uIcc (1 : ℝ) y) : HasDerivAt g (dg t) t := by
      rw [uIcc_of_le hy.1] at ht
      exact hg t (hSub ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hdInt, h0, sub_zero]
  have hLe : ‖g y‖ ≤ A := by
    rw [← hFund]
    exact intervalIntegral.norm_integral_le_integral_norm hy.1
  have hPos : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hy.1 (fun _ => norm_nonneg _)
  have hDiff : 0 ≤ (∫ t in (1 : ℝ)..y, (‖dg t‖ - A) ^ 2) :=
    intervalIntegral.integral_nonneg_of_forall hy.1 (fun _ => sq_nonneg _)
  have hPoly :
      (∫ t in (1 : ℝ)..y, (‖dg t‖ - A) ^ 2) = Q - 2 * A ^ 2 + (y - 1) * A ^ 2 := by
    have hExpand (t : ℝ) :
        (‖dg t‖ - A) ^ 2 = ‖dg t‖ ^ 2 - (2 * A) * ‖dg t‖ + A ^ 2 := by ring
    simp only [hExpand]
    rw [intervalIntegral.integral_add
          (hS.sub (hN.const_mul (2 * A))) (intervalIntegrable_const (c := A ^ 2)),
        intervalIntegral.integral_sub hS (hN.const_mul (2 * A))]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change Q - 2 * A * A + (y - 1) * A ^ 2 = _
    ring
  have hA : A ^ 2 ≤ Q := by
    rw [hPoly] at hDiff
    have h := mul_le_mul_of_nonneg_right (show y - 1 ≤ 1 by linarith [hy.2]) (sq_nonneg A)
    linarith
  have hM : Q ≤ ∫ t in (1 : ℝ)..2, ‖dg t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact (hd.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  exact ((sq_le_sq₀ (norm_nonneg _) hPos).mpr hLe).trans (hA.trans hM)

private theorem cusp_hardy_identity_at {f df : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hf : HasDerivAt f (df y) y) :
    HasDerivAt (fun t => ‖f t‖ ^ 2 / (2 * t))
      (‖df y‖ ^ 2 - ‖f y‖ ^ 2 / y ^ 2 / 4 -
        ‖df y - (1 / (2 * y)) • f y‖ ^ 2) y := by
  have hD : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (2 : ℝ)
  have h := hf.norm_sq.div hD (by positivity)
  convert h using 1
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  field_simp [hy.ne']
  ring_nf
  field_simp [hy.ne']
  ring

private theorem cusp_weighted_derivative {f df : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (hf : HasDerivAt f (df y) y) :
    HasDerivAt (fun t => (Real.sqrt t)⁻¹ • f t)
      ((Real.sqrt y)⁻¹ • (df y - (1 / (2 * y)) • f y)) y := by
  have hs := (Real.hasDerivAt_sqrt hy.ne').inv (Real.sqrt_pos.mpr hy).ne'
  convert hs.smul hf using 1
  simp only [Pi.inv_apply]
  rw [smul_sub, smul_smul, Real.sq_sqrt hy.le, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Sharp threshold excess for a complex radial mode with zero value at the
first height. The same excess bounds the radial gradient and mass in the
fixed collar; no limiting boundary value is required at infinity. -/
theorem unit_height_hardy_deficit_controls_collar
    (f df : ℝ → ℂ) (h0 : f 1 = 0)
    (hf : ∀ y ∈ Ici (1 : ℝ), HasDerivAt f (df y) y)
    (hdf : ContinuousOn df (Ici (1 : ℝ)))
    (hM : IntegrableOn (fun t => ‖f t‖ ^ 2 / t ^ 2) (Ioi (1 : ℝ)))
    (hE : IntegrableOn (fun t => ‖df t‖ ^ 2) (Ioi (1 : ℝ))) :
    let D := (∫ t in Ioi (1 : ℝ), ‖df t‖ ^ 2) -
      (1 / 4) * ∫ t in Ioi (1 : ℝ), ‖f t‖ ^ 2 / t ^ 2
    0 ≤ D ∧ (∫ t in Ioc (1 : ℝ) 2, ‖f t‖ ^ 2 / t ^ 2) ≤ D ∧
      (∫ t in Ioc (1 : ℝ) 2, ‖df t‖ ^ 2) ≤ 3 * D := by
  intro D
  let M (t : ℝ) := ‖f t‖ ^ 2 / t ^ 2
  let E (t : ℝ) := ‖df t‖ ^ 2
  let R (t : ℝ) := ‖df t - (1 / (2 * t)) • f t‖ ^ 2
  let F (t : ℝ) := ‖f t‖ ^ 2 / (2 * t)
  have hfC : ContinuousOn f (Ici (1 : ℝ)) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hM' : ContinuousOn M (Ici (1 : ℝ)) :=
    (hfC.norm.pow 2).div (continuous_id.pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (zero_lt_one.trans_le ht).ne')
  have hA : ContinuousOn (fun t : ℝ => 1 / (2 * t)) (Ici (1 : ℝ)) :=
    continuousOn_const.div (by fun_prop) (fun t ht => by
      have ht' := zero_lt_one.trans_le (show 1 ≤ t from ht)
      positivity)
  have hR : ContinuousOn R (Ici (1 : ℝ)) := (hdf.sub (hA.smul hfC)).norm.pow 2
  have hE' : ContinuousOn E (Ici (1 : ℝ)) := hdf.norm.pow 2
  have hIdentity {t : ℝ} (ht : 2 ≤ t) :
      (∫ y in (1 : ℝ)..t, R y) + F t =
        (∫ y in (1 : ℝ)..t, E y) - (1 / 4) * ∫ y in (1 : ℝ)..t, M y := by
    have ht' : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 2).trans ht
    have hS : Icc (1 : ℝ) t ⊆ Ici 1 := fun _ hy => hy.1
    have hMi := (hM'.mono hS).intervalIntegrable_of_Icc (μ := volume) ht'
    have hEi := (hE'.mono hS).intervalIntegrable_of_Icc (μ := volume) ht'
    have hRi := (hR.mono hS).intervalIntegrable_of_Icc (μ := volume) ht'
    have hDer (y : ℝ) (hy : y ∈ uIcc (1 : ℝ) t) :
        HasDerivAt F (E y - (1 / 4) * M y - R y) y := by
      rw [uIcc_of_le ht'] at hy
      convert cusp_hardy_identity_at (zero_lt_one.trans_le hy.1) (hf y hy.1) using 1
      dsimp [E, M, R]
      ring
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
      ((hEi.sub (hMi.const_mul (1 / 4))).sub hRi)
    rw [intervalIntegral.integral_sub (hEi.sub (hMi.const_mul (1 / 4))) hRi,
      intervalIntegral.integral_sub hEi (hMi.const_mul (1 / 4)),
      intervalIntegral.integral_const_mul] at hInt
    have hz : F 1 = 0 := by simp [F, h0]
    linarith [hInt.trans (by rw [hz, sub_zero])]
  let B := ∫ y in (1 : ℝ)..2, R y
  have hB₀ : 0 ≤ B :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
  have hBD : B ≤ D := by
    have hLim := (intervalIntegral_tendsto_integral_Ioi 1 hE tendsto_id).sub
      ((intervalIntegral_tendsto_integral_Ioi 1 hM tendsto_id).const_mul (1 / 4))
    apply ge_of_tendsto hLim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht' : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 2).trans ht
    have hRi := (hR.mono (show Icc 1 t ⊆ Ici 1 from fun _ hy => hy.1)).intervalIntegrable_of_Icc
      (μ := volume) ht'
    have hLE : B ≤ ∫ y in (1 : ℝ)..t, R y :=
      intervalIntegral.integral_mono_interval le_rfl (by norm_num) ht
        (Eventually.of_forall fun _ => sq_nonneg _) hRi
    have hF : 0 ≤ F t := div_nonneg (sq_nonneg _) (by positivity)
    exact hLE.trans ((le_add_of_nonneg_right hF).trans_eq (hIdentity ht))
  let g (t : ℝ) := (Real.sqrt t)⁻¹ • f t
  let dg (t : ℝ) := (Real.sqrt t)⁻¹ • (df t - (1 / (2 * t)) • f t)
  have hSqrtInv : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Ici (1 : ℝ)) :=
    Real.continuous_sqrt.continuousOn.inv₀
      (fun t ht => (Real.sqrt_pos.mpr (zero_lt_one.trans_le ht)).ne')
  have hdg : ContinuousOn dg (Icc (1 : ℝ) 2) :=
    (hSqrtInv.smul (hdf.sub (hA.smul hfC))).mono (fun _ ht => ht.1)
  have hg (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : HasDerivAt g (dg t) t :=
    cusp_weighted_derivative (zero_lt_one.trans_le ht.1) (hf t ht.1)
  have hG0 : g 1 = 0 := by simp [g, h0]
  have hSqInv {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) : ‖(Real.sqrt t)⁻¹‖ ^ 2 = t⁻¹ := by
    rw [Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by linarith [ht.1])]
  have hBound {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 2) : M y ≤ B := by
    have hG := norm_sq_le_unit_collar_derivative_integral hg hdg hG0 hy
    have hz : 0 < y := zero_lt_one.trans_le hy.1
    have hMle : M y ≤ ‖g y‖ ^ 2 := by
      rw [show ‖g y‖ ^ 2 = y⁻¹ * ‖f y‖ ^ 2 by
        rw [show g y = (Real.sqrt y)⁻¹ • f y from rfl, norm_smul, mul_pow, hSqInv hy]]
      dsimp [M]
      rw [← div_eq_inv_mul]
      apply div_le_div_of_nonneg_left (sq_nonneg _) hz
      nlinarith [mul_nonneg hz.le (show 0 ≤ y - 1 by linarith [hy.1])]
    have hInt : (∫ t in (1 : ℝ)..2, ‖dg t‖ ^ 2) ≤ B := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hdg.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
        ((hR.mono (show Icc 1 2 ⊆ Ici 1 from fun _ ht => ht.1)).intervalIntegrable_of_Icc
          (by norm_num))
      intro t ht
      change ‖dg t‖ ^ 2 ≤ R t
      rw [show ‖dg t‖ ^ 2 = t⁻¹ * R t by
        rw [show dg t = (Real.sqrt t)⁻¹ • (df t - (1 / (2 * t)) • f t) from rfl,
          norm_smul, mul_pow, hSqInv ht]]
      exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1)
    exact hMle.trans (hG.trans hInt)
  have hCollarM : (∫ t in (1 : ℝ)..2, M t) ≤ B := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      ((hM'.mono (show Icc 1 2 ⊆ Ici 1 from fun _ ht => ht.1)).intervalIntegrable_of_Icc
        (by norm_num))
      (intervalIntegrable_const (μ := volume) (c := B)) (fun t ht => hBound ht)
    simpa only [intervalIntegral.integral_const, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      using h
  have hEbound (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : E t ≤ 2 * R t + M t / 2 := by
    let a := (1 / (2 * t)) • f t
    have h := norm_add_le (df t - a) a
    rw [sub_add_cancel] at h
    have hSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    have ha : ‖a‖ ^ 2 = M t / 4 := by
      change ‖(1 / (2 * t)) • f t‖ ^ 2 = M t / 4
      have ht' := zero_lt_one.trans_le ht.1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      unfold M
      field_simp [ht'.ne']
      ring
    change ‖df t‖ ^ 2 ≤ (‖df t - a‖ + ‖a‖) ^ 2 at hSq
    have h := sq_nonneg (‖df t - a‖ - ‖a‖)
    change ‖df t‖ ^ 2 ≤ 2 * ‖df t - a‖ ^ 2 + M t / 2
    nlinarith
  have hCollarE : (∫ t in (1 : ℝ)..2, E t) ≤ 3 * B := by
    have hSub : Icc (1 : ℝ) 2 ⊆ Ici 1 := fun _ ht => ht.1
    have hMi := (hM'.mono hSub).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have hRi := (hR.mono hSub).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have hEi := (hE'.mono hSub).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have h := intervalIntegral.integral_mono_on (by norm_num) hEi
      ((hRi.const_mul 2).add (hMi.div_const 2)) hEbound
    rw [intervalIntegral.integral_add (hRi.const_mul 2) (hMi.div_const 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at h
    change (∫ t in (1 : ℝ)..2, E t) ≤ 2 * B + (∫ t in (1 : ℝ)..2, M t) / 2 at h
    linarith
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact ⟨hB₀.trans hBD, hCollarM.trans hBD,
    hCollarE.trans (mul_le_mul_of_nonneg_left hBD (by norm_num))⟩

end WP.Analysis
