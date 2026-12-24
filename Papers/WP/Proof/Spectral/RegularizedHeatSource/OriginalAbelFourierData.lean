import Papers.WP.Proof.Spectral.MultiplierProperties.RealFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact smooth even original Abel tests have their literal Fourier
inversion with the unscaled physical normalization and finite moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped FourierTransform SchwartzMap InnerProductSpace Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Spectral.MultiplierProperties

/-- The literal unscaled real Fourier test appearing in the original
geometric and spectral trace formulas. -/
def originalAbelFourierReal (f : ℝ→ℝ) (r : ℝ) : ℝ :=
  (∫ u : ℝ, (f u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))).re

/-- Real cosine inversion of the compact original even test and absolute
integrability with every polynomial spectral weight. -/
theorem original_even_abel_fourier_data
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hC : HasCompactSupport f)
    (hEven : Function.Even f) :
    let H := originalAbelFourierReal f
    Continuous H ∧ Integrable H ∧
      (∀ k : ℕ, Integrable (fun r => ‖H r‖*‖r‖^k)) ∧
      (∀ t : ℝ, (∫ r : ℝ,H r*Real.cos (r*t))=2*Real.pi*f t) ∧
      H 0=2*(∫ t in Ioi (0:ℝ), f t) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0<C ∧ ∀ r,‖r‖^k*‖H r‖≤C := by
  intro H
  let a : ℝ := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let u (x : ℝ) := (f x:ℂ)
  have hU : HasCompactSupport u := hC.comp_left Complex.ofReal_zero
  have hS : ContDiff ℝ (⊤ : ℕ∞) u := Complex.ofRealCLM.contDiff.comp hf
  let F := hU.toSchwartzMap hS
  let G := 𝓕 F
  have hG (ξ : ℝ) : G ξ = 𝓕 u ξ := rfl
  let S := (LinearEquiv.smulOfNeZero ℝ ℝ a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquivOfContinuous
    (show Continuous (fun r : ℝ => a⁻¹*r) from continuous_const.mul continuous_id)
  let K := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ S G
  let L := SchwartzMap.postcompCLM Complex.reCLM K
  have hK (r : ℝ) : K r = 𝓕 u (r/a) := by
    change 𝓕 u (a⁻¹*r) = _
    congr 1
    ring
  have hL (r : ℝ) : L r=H r := by
    change (K r).re = (∫ u : ℝ,(f u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))).re
    rw [hK,unscaled_eq_fourier]
  have hLfun : (L : ℝ→ℝ)=H := funext hL
  refine ⟨hLfun ▸ L.continuous,hLfun ▸ L.integrable,?_,?_,?_,?_⟩
  · intro k
    simpa only [hL,mul_comm] using L.integrable_pow_mul volume k
  · intro t
    let V (ξ : ℝ) := Complex.exp ((↑(2*Real.pi*ξ*t):ℂ)*Complex.I) * G ξ
    have hInt : Integrable V := by
      apply G.integrable.norm.mono' (by fun_prop)
      exact ae_of_all _ fun ξ => by
        dsimp [V]
        rw [norm_mul,Complex.norm_exp]
        simp [Complex.mul_re]
    have hVI : (∫ ξ,V ξ)=(f t:ℂ) := by
      have he := (hS.continuous.fourierInv_fourier_eq F.integrable G.integrable)
      have hv := congrFun he t
      rw [Real.fourierInv_eq'] at hv
      change (∫ ξ, _)=u t at hv
      convert hv using 1
      congr 1
      funext ξ
      simp [V,smul_eq_mul,hG]
      left
      congr 1
      ring
    have hGreal (ξ : ℝ) : (G ξ).im=0 := by
      rw [hG,←show a*ξ/a=ξ by field_simp [ha.ne'],←unscaled_eq_fourier]
      exact real_even_transform_im f hEven (a*ξ)
    have hVG (ξ : ℝ) : (V ξ).re =(G ξ).re*Real.cos (a*ξ*t) := by
      simp [V,a,Complex.mul_re,Complex.mul_im,Complex.exp_re,hGreal ξ,mul_comm]
    have hRead : (∫ ξ,(G ξ).re*Real.cos (a*ξ*t))=f t := by
      simp_rw [←hVG]
      exact (Complex.reCLM.integral_comp_comm hInt).trans (congrArg Complex.re hVI)
    let Q (ξ : ℝ) := (G ξ).re*Real.cos (a*ξ*t)
    calc
      _ = ∫ r : ℝ, Q (a⁻¹*r) := by
        apply integral_congr_ae
        exact ae_of_all _ fun r => by
          change H r*Real.cos (r*t)=Q (a⁻¹*r)
          rw [←hL r]
          change (K r).re*Real.cos (r*t)=(G (a⁻¹*r)).re*Real.cos (a*(a⁻¹*r)*t)
          rw [hK,hG,show a*(a⁻¹*r)*t=r*t by field_simp [ha.ne'],div_eq_inv_mul]
      _ = 2*Real.pi*f t := by
        rw [Measure.integral_comp_inv_mul_left,abs_of_pos ha,smul_eq_mul]
        exact congrArg (fun r => a*r) hRead
  · have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hC
    have hHalf : (∫ t : ℝ,f t)=2*(∫ t in Ioi (0:ℝ), f t) := by
      have hSplit := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hfI
      rw [compl_Ioi,integral_Iic_eq_integral_Iio] at hSplit
      have he : (∫ t in Ioi (0:ℝ),f t)=(∫ t in Iio (0:ℝ),f t) := by
        rw [←integral_Iic_eq_integral_Iio]
        calc
          _ = ∫ x in Ioi (0:ℝ),f (-x) := integral_congr_ae (ae_of_all _ fun x => (hEven x).symm)
          _ = _ := by simpa only [neg_zero] using (integral_comp_neg_Ioi (f:=f) (c:=0))
      rw [←he] at hSplit
      linarith only [hSplit]
    change originalAbelFourierReal f 0=_
    unfold originalAbelFourierReal
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,integral_complex_ofReal,
      Complex.ofReal_re,hHalf]
  · intro k
    obtain ⟨C,hC,h⟩ := L.decay k 0
    exact ⟨C,hC,fun r => by simpa only [norm_iteratedFDeriv_zero,hL] using h r⟩

end WP.V5.Stage1.RegularizedHeat
