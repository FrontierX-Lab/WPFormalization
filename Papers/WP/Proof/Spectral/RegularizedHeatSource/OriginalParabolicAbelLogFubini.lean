import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicAbelLogAngle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual logarithmic parabolic radial weight unfolds to the exact
one-dimensional Abel finite part by absolutely convergent Fubini. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Spectral.ActualTraceDeterministic

/-- Integrating the original parabolic log against the literal radial
Abel transform yields the original one-dimensional finite part. -/
theorem original_parabolic_abel_log_fubini
    (d : ℝ→ℝ) (hd : Measurable d) (T M : ℝ) (hT : 0<T) (hM : 0≤M)
    (hdT : ∀ u>T, d u=0) (hdM : ∀ u∈Ioc (0:ℝ) T, ‖d u‖≤M) :
    let w (r : ℝ) := Real.eulerMascheroniConstant+Real.log (2*Real.sinh (r/2))
    let A (r : ℝ) := -(1/(Real.sqrt 2*Real.pi)) *
      (∫ u in Ioi r,d u/√(Real.cosh u-Real.cosh r))*Real.cosh (r/2)
    IntegrableOn (fun r => 2*A r*w r) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ),2*A r*w r) =
        -(∫ u in Ioi (0:ℝ), d u*(Real.eulerMascheroniConstant+Real.log (Real.sinh (u/2)))) := by
  intro w A
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let k (r u : ℝ) := Real.cosh (r/2)/√(Real.cosh u-Real.cosh r)
  let F (r u : ℝ) := (Ioi r).indicator (fun y => d y*(k r y*w r)) u
  let e : ℝ := Real.pi/√2
  let W := max 0 (w T)
  let V (u : ℝ) := Real.eulerMascheroniConstant+Real.log (Real.sinh (u/2))
  have hW : 0≤W := le_max_left _ _
  have he : 0≤e := div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have hw : Measurable w := measurable_const.add
    (Real.measurable_log.comp (by fun_prop))
  have hk : Measurable (Function.uncurry k) := by
    apply Measurable.div
    · apply Continuous.measurable
      fun_prop
    · apply Continuous.measurable
      fun_prop
  have hF : Measurable (Function.uncurry F) := by
    rw [show Function.uncurry F = {p : ℝ×ℝ | p.1<p.2}.indicator
      (fun p => d p.2*(k p.1 p.2*w p.1)) from by
      funext p
      rcases p with ⟨r,u⟩
      change F r u = {p : ℝ×ℝ | p.1<p.2}.indicator (fun p => d p.2*(k p.1 p.2*w p.1)) (r,u)
      by_cases hp : r<u <;> simp [F,hp]]
    exact ((hd.comp measurable_snd).mul (hk.mul (hw.comp measurable_fst))).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hRow (u : ℝ) (hu : 0<u) : (fun r => F r u) =
      (Iio u).indicator (fun r => d u*(k r u*w r)) := by
    funext r
    by_cases hru : r<u <;> simp [F,hru]
  have hR (u : ℝ) (hu : 0<u) : μ.restrict (Iio u)=(volume : Measure ℝ).restrict (Ioo 0 u) := by
    change (volume.restrict (Ioi (0:ℝ))).restrict (Iio u)=_
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext r
    simp [and_comm]
  have hFiber (u : ℝ) (hu : 0<u) : Integrable (fun r => F r u) μ := by
    rw [hRow u hu,integrable_indicator_iff measurableSet_Iio]
    change Integrable _ (μ.restrict (Iio u))
    rw [hR u hu]
    exact (parabolic_abel_log_angle_integral u hu).1.const_mul _
  have hRead (u : ℝ) (hu : 0<u) : (∫ r,F r u ∂μ)=d u*(e*V u) := by
    rw [hRow u hu,integral_indicator measurableSet_Iio,hR u hu,integral_const_mul]
    exact congrArg (fun z : ℝ => d u*z) (parabolic_abel_log_angle_integral u hu).2
  have hBound (u : ℝ) (hu : u∈Ioc (0:ℝ) T) :
      (∫ r,‖F r u‖ ∂μ)≤M*(e*(2*W+|Real.eulerMascheroniConstant|+|Real.log (Real.sinh (T/2))|+
        Real.log 2+‖Real.log u‖)) := by
    have hwle (r : ℝ) (hr : r∈Ioo (0:ℝ) u) : w r≤W := by
      apply le_trans _ (le_max_right _ _)
      dsimp only [w]
      apply add_le_add_right
      apply Real.log_le_log
      · exact mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (half_pos hr.1))
      · exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr
          (div_le_div_of_nonneg_right (hr.2.le.trans hu.2) (by norm_num))) (by norm_num)
    have hk0 (r : ℝ) : 0≤k r u := div_nonneg (Real.cosh_pos _).le (Real.sqrt_nonneg _)
    obtain ⟨hiK,hIntK⟩ := abel_angle_integral u hu.1
    obtain ⟨hiW,hIntW⟩ := parabolic_abel_log_angle_integral u hu.1
    change IntegrableOn (fun r => k r u) (Ioo 0 u) (volume : Measure ℝ) at hiK
    change IntegrableOn (fun r => k r u*w r) (Ioo 0 u) (volume : Measure ℝ) at hiW
    change (∫ r in Ioo (0:ℝ) u,k r u)=e at hIntK
    change (∫ r in Ioo (0:ℝ) u,k r u*w r)=e*V u at hIntW
    have hAbs : (∫ r in Ioo (0:ℝ) u, k r u*|w r|)≤e*(2*W-V u) := by
      have hA : IntegrableOn (fun r => k r u*|w r|) (Ioo (0:ℝ) u) := by
        have h := (hiW.norm : IntegrableOn (fun r => ‖k r u*w r‖) (Ioo (0:ℝ) u) (volume : Measure ℝ))
        simpa only [IntegrableOn,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hk0 _)] using h
      have hLe := integral_mono_ae hA ((hiK.const_mul (2*W)).sub hiW) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hv : |w r|≤2*W-w r := (abs_le.mpr ⟨by linarith [hwle r hr],by linarith [hwle r hr]⟩)
        change k r u*|w r|≤2*W*k r u-k r u*w r
        nlinarith only [mul_le_mul_of_nonneg_left hv (hk0 r)])
      change _≤∫ r in Ioo (0:ℝ) u, 2*W*k r u-k r u*w r at hLe
      rw [integral_sub (hiK.const_mul (2*W)) hiW,integral_const_mul,hIntK,hIntW] at hLe
      exact hLe.trans_eq (by dsimp [e,V]; ring)
    have hNorm : (∫ r,‖F r u‖ ∂μ)=‖d u‖*∫ r in Ioo (0:ℝ) u,k r u*|w r| := by
      have hh : (fun r => ‖F r u‖)=(Iio u).indicator (fun r => ‖d u‖*(k r u*|w r|)) := by
        funext r
        by_cases hru : r<u
        · simp [F,hru,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hk0 r)]
        · simp [F,hru]
      rw [hh,integral_indicator measurableSet_Iio,hR u hu.1,integral_const_mul]
    have hL : |Real.log (Real.sinh (u/2))|≤|Real.log (Real.sinh (T/2))|+Real.log 2+‖Real.log u‖ := by
      have hU : Real.log (Real.sinh (u/2))≤Real.log (Real.sinh (T/2)) :=
        Real.log_le_log (Real.sinh_pos_iff.mpr (half_pos hu.1))
          (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hu.2 (by norm_num)))
      have hlow := Real.log_le_log (half_pos hu.1) (Real.self_le_sinh_iff.mpr (half_pos hu.1).le)
      rw [Real.log_div hu.1.ne' two_ne_zero] at hlow
      rw [Real.norm_eq_abs,abs_le]
      have hN : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
      exact ⟨by linarith [neg_abs_le (Real.log u),abs_nonneg (Real.log (Real.sinh (T/2)))],
        by linarith [le_abs_self (Real.log (Real.sinh (T/2))),abs_nonneg (Real.log u)]⟩
    rw [hNorm]
    refine mul_le_mul (hdM u hu) (hAbs.trans ?_) (integral_nonneg fun r => mul_nonneg (hk0 r) (abs_nonneg _)) hM
    apply mul_le_mul_of_nonneg_left _ he
    dsimp only [V]
    linarith only [hL,neg_abs_le (Real.eulerMascheroniConstant),
      neg_abs_le (Real.log (Real.sinh (u/2)))]
  have hFull : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hFiber u hu
    · let C := 2*W+|Real.eulerMascheroniConstant|+|Real.log (Real.sinh (T/2))|+Real.log 2
      let D (u : ℝ) := (Ioc (0:ℝ) T).indicator (fun u => M*(e*(C+‖Real.log u‖))) u
      have hD : Integrable D μ := by
        apply (integrable_indicator_iff measurableSet_Ioc).mpr
        change IntegrableOn (fun u => M*(e*(C+‖Real.log u‖))) (Ioc (0:ℝ) T) μ
        rw [IntegrableOn,Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc (0:ℝ) T⊆Ioi 0)]
        have hLog := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=T)).1
        exact (((integrable_const C).add hLog.norm).const_mul e).const_mul M
      apply hD.mono' (hF.norm.stronglyMeasurable.integral_prod_left' (μ:=μ)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      change (∫ r, ‖F r u‖ ∂μ) ≤ D u
      by_cases huT : u≤T
      · simpa only [D,indicator_of_mem (show u∈Ioc (0:ℝ) T from ⟨hu,huT⟩),C] using hBound u ⟨hu,huT⟩
      · have hz : d u=0 := hdT u (lt_of_not_ge huT)
        have hZero (r : ℝ) : F r u=0 := by simp [F,hz]
        simp [hZero,D,huT]
  have hK (r : ℝ) (hr : 0<r) : 2*A r*w r=-(2/(√2*Real.pi))*(∫ u,F r u ∂μ) := by
    have hs : μ.restrict (Ioi r)=(volume : Measure ℝ).restrict (Ioi r) := by
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
    unfold F
    rw [integral_indicator measurableSet_Ioi,hs]
    have hId (u : ℝ) : d u*(k r u*w r)=(Real.cosh (r/2)*w r)*(d u/√(Real.cosh u-Real.cosh r)) := by
      dsimp only [k]
      ring
    simp_rw [hId,integral_const_mul]
    dsimp only [A]
    ring
  have hKae : (fun r => 2*A r*w r)=ᵐ[μ] fun r => -(2/(√2*Real.pi))*(∫ u,F r u ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hK r hr
  refine ⟨((hFull.integral_prod_left).const_mul _).congr hKae.symm,?_⟩
  rw [integral_congr_ae hKae,integral_const_mul,integral_integral_swap hFull]
  have hFinal : (∫ u,∫ r,F r u ∂μ ∂μ)=e*(∫ u,d u*V u ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hRead u hu]
    ring
  rw [hFinal]
  have hNormalization : -(2/(√2*Real.pi))*e = -1 := by
    dsimp [e]
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ))).ne']
    nlinarith only [Real.sq_sqrt (show 0≤(2:ℝ) from by norm_num)]
  rw [←mul_assoc,hNormalization,neg_one_mul]

end WP.V5.Stage1.RegularizedHeat
