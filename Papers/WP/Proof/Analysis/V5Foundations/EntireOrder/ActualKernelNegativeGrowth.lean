import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.ActualBesselNegativeGrowth
import Papers.WP.Proof.Analysis.ActionIntegral
/-! The literal real integral on a fixed subinterval transfers the actual
Bessel lower bound to K and H at the negative axis. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsEntireOrderProof
open WP Set Filter MeasureTheory
open scoped Topology

lemma a_continuous_for_growth : Continuous a := by
  unfold a
  have h : Continuous (deriv X) := by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_X_differentiable 1).continuous
  exact Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)

lemma K_negative_exp_lower (Y R:ℝ) (hY:Y < y₀) (hR:0 ≤ R) (hRY:8*Y ≤ R) :
    Real.exp (Real.sqrt (R/4))/4  ≤  (K Y (-(R:ℂ))).re := by
  let f : ℝ→ℝ := fun s =>  a (Y-R/2*(1-s^2))
  have hf : Continuous f := by dsimp [f];exact a_continuous_for_growth.comp (by fun_prop)
  have hn (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : 0 ≤ f s := by
    apply (a_pos_before_y₀ _ _).le
    have hsq : s^2 ≤ 1 := by nlinarith [hs.1,hs.2,sq_nonneg s]
    nlinarith [mul_nonneg (div_nonneg hR (by norm_num : (0:ℝ)≤2)) (sub_nonneg.mpr hsq)]
  have hb (s:ℝ) (hs:s∈Icc (0:ℝ) (1/2)) :
      Real.exp (Real.sqrt (R/4))/2  ≤  f s := by
    have hsq : s^2 ≤ 1/4 := by nlinarith [hs.1,hs.2,sq_nonneg s]
    have harg : R/4  ≤  -(Y-R/2*(1-s^2)) := by
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hsq)]
    have hmono := a_negative_mono (R/4) (-(Y-R/2*(1-s^2))) (by positivity) harg
    have hl := a_negative_exp_lower (R/4) (by positivity)
    dsimp [f]
    simpa only [neg_neg] using hl.trans hmono
  have hsmall := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/2)
    (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ =>  Real.exp (Real.sqrt (R/4))/2) volume 0 (1/2))
    (hf.intervalIntegrable _ _) hb
  have hwhole := intervalIntegral.integral_mono_interval (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun s hs =>  hn s ⟨hs.1.le,hs.2⟩)))
    (hf.intervalIntegrable _ _ : IntervalIntegrable f volume 0 1)
  have hid : (K Y (-(R:ℂ))).re = ∫s:ℝ in (0)..1,f s := by
    simpa only [f,Complex.ofReal_neg,neg_div,neg_mul,sub_eq_add_neg] using K_real_integral Y (-R)
  rw [hid]
  have hconst : (∫_:ℝ in (0)..(1/2),Real.exp (Real.sqrt (R/4))/2) = Real.exp (Real.sqrt (R/4))/4 := by
    simp;ring
  rw [hconst] at hsmall
  exact hsmall.trans hwhole

lemma H0_negative_exp_lower (R:ℝ) (hR:0 ≤ R) :
    3/128*Real.exp (Real.sqrt (R/4))  ≤  (H 0 (-(R:ℂ))).re := by
  let f : ℝ→ℝ := fun s =>  s^2*a (-R/2*(1-s^2))
  have hf : Continuous f := by
    dsimp [f]
    exact (continuous_id.pow 2).mul (a_continuous_for_growth.comp (by fun_prop))
  have hn (s:ℝ) (hs:s∈Icc (0:ℝ) 1) : 0 ≤ f s := by
    dsimp [f]
    apply mul_nonneg (sq_nonneg s)
    have hsq : s^2 ≤ 1 := by nlinarith [hs.1,hs.2,sq_nonneg s]
    have harg : -R/2*(1-s^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hsq)
    exact (a_one_le_of_nonpos _ harg).trans' (by norm_num)
  have hb (s:ℝ) (hs:s∈Icc (1/4:ℝ) (1/2)) :
      Real.exp (Real.sqrt (R/4))/32  ≤  f s := by
    have hsq : 1/16 ≤ s^2 ∧ s^2 ≤ 1/4 := by constructor  <;>  nlinarith [hs.1,hs.2,sq_nonneg s]
    have harg : R/4 ≤ -(-R/2*(1-s^2)) := by nlinarith
    have hl := (a_negative_exp_lower (R/4) (by positivity)).trans
      (a_negative_mono (R/4) (-(-R/2*(1-s^2))) (by positivity) harg)
    simp only [neg_neg] at hl
    have hx := mul_le_mul hsq.1 hl (by positivity : 0 ≤ Real.exp (Real.sqrt (R/4))/2) (sq_nonneg s)
    dsimp [f]
    nlinarith
  have hsmall := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 1/2)
    (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ =>  Real.exp (Real.sqrt (R/4))/32) volume (1/4) (1/2))
    (hf.intervalIntegrable _ _) hb
  have hwhole := intervalIntegral.integral_mono_interval (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ (fun s hs =>  hn s ⟨hs.1.le,hs.2⟩)))
    (hf.intervalIntegrable _ _ : IntervalIntegrable f volume 0 1)
  have hid : (H 0 (-(R:ℂ))).re = 3*∫s:ℝ in (0)..1,f s := by
    simpa only [Complex.ofReal_zero,Complex.ofReal_neg,zero_add] using H_real_integral 0 (-R)
  rw [hid]
  have hconst : (∫_:ℝ in (1/4)..(1/2),Real.exp (Real.sqrt (R/4))/32) = Real.exp (Real.sqrt (R/4))/128 := by
    simp;ring
  rw [hconst] at hsmall
  nlinarith [hsmall.trans hwhole]

end WP.V5.FoundationsEntireOrderProof
