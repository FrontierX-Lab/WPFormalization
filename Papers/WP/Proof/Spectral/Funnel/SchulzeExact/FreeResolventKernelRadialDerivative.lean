import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBound
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBetaPrimitive
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelFluxScaling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Radial differentiation of the explicit free resolvent kernel away
from the hyperbolic diagonal. The Beta endpoint domination is retained. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Function MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private def radialBetaPower (z w : ℂ) (t x : ℝ) : ℂ :=
  (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1) * ((4 * x + t : ℝ) : ℂ) ^ w

private def radialBetaPowerIntegral (z w : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) 1, radialBetaPower z w t x

private theorem radialBetaPower_continuousOn (z w : ℂ) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (radialBetaPower z w t) (Ioo 0 1) := by
  intro x hx
  have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
  have hY : 1 - (x : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
  have hT : ((4 * x + t : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by linarith [hx.1])
  have hC : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
  have hR : ContinuousAt (fun y : ℝ => ((4 * y + t : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)).continuousAt
  exact (((hC.cpow continuousAt_const hX).mul
    ((continuousAt_const.sub hC).cpow continuousAt_const hY)).mul
    (hR.cpow continuousAt_const hT)).continuousWithinAt

private theorem radialBetaPower_hasDerivAt_parameter (z w : ℂ) (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun v : ℝ => radialBetaPower z w v x)
      (w * radialBetaPower z (w - 1) t x) t := by
  by_cases hw : w = 0
  · simp only [hw,radialBetaPower,Complex.cpow_zero,mul_one,zero_mul]
    exact hasDerivAt_const t _
  have hPos : 0 < 4 * x + t := by linarith [hx.1]
  have hT : HasDerivAt (fun v : ℝ => 4 * x + v) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_add (4 * x)
  have hP := (hasDerivAt_ofReal_cpow_const hPos.ne' hw).scomp t hT
  have hB := hP.const_mul ((x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1))
  simpa only [radialBetaPower,Function.comp_def,one_smul,mul_left_comm
    ((x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1)) w] using hB

private theorem radialBetaPowerIntegral_hasDerivAt (z w : ℂ) (hz : 0 < z.re) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (radialBetaPowerIntegral z w) (w * radialBetaPowerIntegral z (w - 1) t) t := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let S := Ioo (t / 2) (2 * t)
  let V := Icc (t / 2) (2 * t + 4)
  let β (x : ℝ) := (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1)
  have hβ : Integrable β μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mp
      (Complex.betaIntegral_convergent hz hz)).mono_set Ioo_subset_Ioc_self
  have hV (v : ℝ) (hv : v ∈ S) (x : ℝ) (hx : x ∈ Ioo 0 1) : 4 * x + v ∈ V :=
    ⟨by linarith only [hv.1,hx.1],by linarith only [hv.2,hx.2]⟩
  have hS : S ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have htS : t ∈ S := mem_of_mem_nhds hS
  have hVpos (y : ℝ) (hy : y ∈ V) : 0 < y := (half_pos ht).trans_le hy.1
  have hC (ω : ℂ) : ContinuousOn (fun y : ℝ => (y : ℂ) ^ ω) V := by
    exact Complex.continuous_ofReal.continuousOn.cpow continuousOn_const fun y hy =>
      ofReal_mem_slitPlane.mpr (hVpos y hy)
  obtain ⟨C,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC w)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC (w - 1))
  have hI : Integrable (radialBetaPower z w t) μ := by
    apply (hβ.norm.mul_const C).mono'
      ((radialBetaPower_continuousOn z w t ht).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖β x * ((4 * x + t : ℝ) : ℂ) ^ w‖ ≤ ‖β x‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC₀ _ (hV t htS x hx)) (norm_nonneg _)
  have hMeas : ∀ᶠ v in 𝓝 t, AEStronglyMeasurable (radialBetaPower z w v) μ := by
    filter_upwards [hS] with v hv
    exact (radialBetaPower_continuousOn z w v ((half_pos ht).trans hv.1)).aestronglyMeasurable
      measurableSet_Ioo
  have hDMeas : AEStronglyMeasurable (fun x => w * radialBetaPower z (w - 1) t x) μ :=
    aestronglyMeasurable_const.mul ((radialBetaPower_continuousOn z (w - 1) t ht).aestronglyMeasurable
      measurableSet_Ioo)
  have hDInt : Integrable (fun x => ‖w‖ * (‖β x‖ * D)) μ := (hβ.norm.mul_const D).const_mul _
  have hBound : ∀ᵐ x ∂μ, ∀ v ∈ S, ‖w * radialBetaPower z (w - 1) v x‖ ≤ ‖w‖ * (‖β x‖ * D) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx v hv
    change ‖w * (β x * ((4 * x + v : ℝ) : ℂ) ^ (w - 1))‖ ≤ _
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hD _ (hV v hv x hx)) (norm_nonneg _)) (norm_nonneg _)
  have hDeriv : ∀ᵐ x ∂μ, ∀ v ∈ S,
      HasDerivAt (fun q : ℝ => radialBetaPower z w q x) (w * radialBetaPower z (w - 1) v x) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx v hv
    exact radialBetaPower_hasDerivAt_parameter z w v x ((half_pos ht).trans hv.1) hx
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hMeas hI hDMeas
    hBound hDInt hDeriv).2
  rw [integral_const_mul] at h
  exact h

/-- The first two radial derivatives of the explicit free hyperbolic
resolvent kernel are exact integrals on its literal Beta cell. -/
theorem free_hyperbolic_resolvent_radial_derivatives (z : ℂ) (hz : 0 < z.re) (t : ℝ) (ht : 0 < t) :
    let c := (4 : ℂ) ^ (z - 1) / (Real.pi : ℂ)
    HasDerivAt (freeHyperbolicResolventKernel z)
      (c * (-z * radialBetaPowerIntegral z (-z - 1) t)) t ∧
    HasDerivAt (deriv (freeHyperbolicResolventKernel z))
      (c * (-z * ((-z - 1) * radialBetaPowerIntegral z (-z - 1 - 1) t))) t := by
  let c := (4 : ℂ) ^ (z - 1) / (Real.pi : ℂ)
  have hFirst (q : ℝ) (hq : 0 < q) : HasDerivAt (freeHyperbolicResolventKernel z)
      (c * (-z * radialBetaPowerIntegral z (-z - 1) q)) q :=
    (radialBetaPowerIntegral_hasDerivAt z (-z) hz q hq).const_mul c
  have hSecond := ((radialBetaPowerIntegral_hasDerivAt z (-z - 1) hz t ht).const_mul (-z)).const_mul c
  refine ⟨hFirst t ht,hSecond.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds ht] with q hq
  exact (hFirst q hq).deriv

end WP.V5.Spectral.SchulzeExact

open Complex Filter Function MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem radialBetaPower_integrable (z w : ℂ) (hz : 0 < z.re)
    (t : ℝ) (ht : 0 < t) : IntegrableOn (radialBetaPower z w t) (Ioo 0 1) := by
  have hL : (0 : ℝ) ≤ 1 := by norm_num
  have hC : ContinuousOn (fun x => ((4 * x + t : ℝ) : ℂ) ^ w) (uIcc 0 1) := by
    rw [uIcc_of_le hL]
    apply ContinuousOn.cpow
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
    · exact continuousOn_const
    · intro x hx
      exact ofReal_mem_slitPlane.mpr (by linarith only [ht,hx.1])
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mp
    ((Complex.betaIntegral_convergent hz hz).mul_continuousOn hC)

/-- Differentiating the true radial Green kernel adds one radial inverse
power. The control is the positive real kernel at the real part of the
same original spectral parameter. -/
theorem free_radial_green_derivative_le_real_kernel (z : ℂ) (hz : 0 < z.re)
    (t : ℝ) (ht : 0 < t) :
    ‖deriv (freeHyperbolicResolventKernel z) t‖ ≤
      (‖z‖ / t) * ‖freeHyperbolicResolventKernel (z.re : ℂ) t‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let p (w : ℂ) := (4 : ℂ)^(w-1)/(Real.pi : ℂ)
  let β := radialBetaPower z (-z) t
  let γ := radialBetaPower z (-z-1) t
  let B (x : ℝ) := ‖β x‖
  let σ := (z.re : ℂ)
  have hB : Integrable B μ := (radialBetaPower_integrable z (-z) hz t ht).norm
  have hNorm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      radialBetaPower σ (-σ) t x = (B x : ℂ) := by
    have hX := hx.1
    have hY := sub_pos.mpr hx.2
    have hT : 0 < 4*x+t := by linarith
    have hY' : (1 : ℂ) - (x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
    have hb : B x = x^(z.re-1)*(1-x)^(z.re-1)*(4*x+t)^(-z.re) := by
      simp only [B,β,radialBetaPower,hY',norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,
        Complex.norm_cpow_eq_rpow_re_of_pos hY,Complex.norm_cpow_eq_rpow_re_of_pos hT,
        Complex.sub_re,Complex.one_re,Complex.neg_re]
    rw [hb]
    unfold σ radialBetaPower
    rw [hY',← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_neg]
    simp only [Complex.ofReal_mul,Complex.ofReal_cpow hX.le,Complex.ofReal_cpow hY.le,
      Complex.ofReal_cpow hT.le]
  have hAbs : radialBetaPowerIntegral σ (-σ) t = (↑(∫ x, B x ∂μ) : ℂ) := by
    calc
      _ = ∫ x, (B x : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
        exact hNorm x hx
      _ = _ := integral_complex_ofReal
  have hPref : ‖p z‖ = ‖p σ‖ := by
    unfold p σ
    rw [norm_div,norm_div,show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    simp only [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (4 : ℝ)),
      Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  have hExact : ‖freeHyperbolicResolventKernel σ t‖ = ‖p z‖ * ∫ x, B x ∂μ := by
    change ‖p σ * radialBetaPowerIntegral σ (-σ) t‖ = _
    rw [norm_mul,hAbs,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun x => norm_nonneg (β x))),← hPref]
  have hDyn (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖γ x‖ ≤ t⁻¹ * B x := by
    have hT : 0 < 4*x+t := by linarith [hx.1]
    have he : γ x = β x / ((4*x+t : ℝ) : ℂ) := by
      unfold γ β radialBetaPower
      rw [cpow_sub (-z) 1 (Complex.ofReal_ne_zero.mpr hT.ne'),cpow_one,mul_div_assoc]
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) ht (by linarith [hx.1])).trans_eq
      (by rw [div_eq_mul_inv,mul_comm])
  have hG : ‖radialBetaPowerIntegral z (-z-1) t‖ ≤ t⁻¹ * ∫ x, B x ∂μ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hB.const_mul _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact hDyn x hx
  have hD := (free_hyperbolic_resolvent_radial_derivatives z hz t ht).1.deriv
  rw [hD,norm_mul,norm_mul,norm_neg,hExact]
  calc
    _ ≤ ‖p z‖ * (‖z‖ * (t⁻¹ * ∫ x, B x ∂μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- A bounded original spectral strip gives the first derivative the
same Green decay, with one further power of the physical radial variable. -/
theorem free_hyperbolic_resolvent_radial_derivative_power_bound
    (r R T M : ℝ) (hr : 0 < r) (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (z : ℂ) (t : ℝ), r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M → T ≤ t →
      ‖deriv (freeHyperbolicResolventKernel z) t‖ ≤ C * t^(-r-1) := by
  obtain ⟨C,hC,hK⟩ := free_hyperbolic_resolvent_kernel_power_bound r R T hr hT
  refine ⟨M*C,mul_nonneg hM hC,?_⟩
  intro z t hz hz' hzM ht
  have ht₀ := hT.trans_le ht
  have hK' := hK ((z.re : ℝ) : ℂ) t (by simpa only [Complex.ofReal_re])
    (by simpa only [Complex.ofReal_re]) ht
  calc
    _ ≤ (‖z‖/t) * ‖freeHyperbolicResolventKernel (z.re : ℂ) t‖ :=
      free_radial_green_derivative_le_real_kernel z (hr.trans_le hz) t ht₀
    _ ≤ (M/t) * (C*t^(-r)) := mul_le_mul (div_le_div_of_nonneg_right hzM ht₀.le)
      hK' (norm_nonneg _) (div_nonneg hM ht₀.le)
    _ = _ := by rw [Real.rpow_sub_one ht₀.ne']; ring

private def radialDerivativeBetaEnvelope (r : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ)^((r : ℂ)-1) * (1-(x : ℂ))^((r : ℂ)-1)

private theorem radial_derivative_beta_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (radialDerivativeBetaEnvelope r) (Ioo (0 : ℝ) 1) := by
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ 1 by norm_num)).mp
    (Complex.betaIntegral_convergent (show 0 < ((r:ℝ):ℂ).re from hr) hr)).mono_set Ioo_subset_Ioc_self

private theorem radial_derivative_beta_majorant (r R T : ℝ) (hr : 0 < r) (hT : 0 < T)
    (z : ℂ) (t x : ℝ) (hz : r ≤ z.re) (hZ : z.re ≤ R) (ht : T ≤ t) (hx : x ∈ Ioo 0 1) :
    ‖radialBetaPower z (-z-1) t x‖ ≤ ‖radialDerivativeBetaEnvelope r x‖ * (min T 1)^(-R-1) := by
  have hX := hx.1
  have hY := sub_pos.mpr hx.2
  have hT' : 0 < 4*x+t := by linarith only [hx.1,hT,ht]
  have hMin : 0 < min T 1 := lt_min hT zero_lt_one
  have hPow : (4*x+t)^(-z.re-1) ≤ (min T 1)^(-R-1) := by
    calc
      _ ≤ (min T 1)^(-z.re-1) := Real.rpow_le_rpow_of_nonpos hMin
        ((min_le_left _ _).trans (by linarith only [ht,hX])) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hMin (min_le_right _ _) (by linarith)
  have he : (1 : ℂ)-(x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
  simp only [radialBetaPower,radialDerivativeBetaEnvelope,he,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hX,Complex.norm_cpow_eq_rpow_re_of_pos hY,
    Complex.norm_cpow_eq_rpow_re_of_pos hT',Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.ofReal_re]
  refine mul_le_mul ?_ hPow (Real.rpow_nonneg hT'.le _) (by positivity)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hX hx.2.le (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hY (by linarith) (by linarith)) (by positivity) (by positivity)

/-- The actual first radial Green derivative is jointly continuous in its
physical distance and spectral parameter away from the diagonal. -/
theorem free_hyperbolic_resolvent_radial_derivative_continuousOn :
    ContinuousOn (fun q : ℂ × ℝ => deriv (freeHyperbolicResolventKernel q.1) q.2)
      {q | 0 < q.1.re ∧ 0 < q.2} := by
  intro p hp
  let r := p.1.re/2
  let R := p.1.re+1
  let T := p.2/2
  let V : Set (ℂ × ℝ) := {q | r < q.1.re ∧ q.1.re < R ∧ T < q.2}
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F (q : ℂ × ℝ) (x : ℝ) := radialBetaPower q.1 (-q.1-1) q.2 x
  have hP₁ : 0 < p.1.re := hp.1
  have hP₂ : 0 < p.2 := hp.2
  have hr := half_pos hP₁
  have hT := half_pos hP₂
  have hRe : Continuous (fun q : ℂ × ℝ => q.1.re) := Complex.continuous_re.comp continuous_fst
  have hV : IsOpen V := (isOpen_lt continuous_const hRe).inter
    ((isOpen_lt hRe continuous_const).inter (isOpen_lt continuous_const continuous_snd))
  have hpV : p ∈ V := ⟨by dsimp only [r]; linarith,by dsimp only [R]; linarith,by dsimp only [T]; linarith⟩
  have hI : ContinuousOn (fun q => ∫ x, F q x ∂μ) V := by
    apply continuousOn_of_dominated (bound := fun x => ‖radialDerivativeBetaEnvelope r x‖*(min T 1)^(-R-1))
    · intro q hq
      exact (radialBetaPower_continuousOn q.1 (-q.1-1) q.2 (hT.trans hq.2.2)).aestronglyMeasurable
        measurableSet_Ioo
    · intro q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact radial_derivative_beta_majorant r R T hr hT q.1 q.2 x hq.1.le hq.2.1.le hq.2.2.le hx
    · exact (radial_derivative_beta_integrable r hr).norm.mul_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      intro q hq
      have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
      have hY : 1-(x : ℂ) ∈ slitPlane := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub]
        exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
      have hT' : ((4*x+q.2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by
        have hq₂ := hT.trans hq.2.2
        linarith only [hx.1,hq₂])
      have hZ : ContinuousAt (fun u : ℂ × ℝ => u.1-1) q := by fun_prop
      have hN : ContinuousAt (fun u : ℂ × ℝ => -u.1-1) q := by fun_prop
      have hR : ContinuousAt (fun u : ℂ × ℝ => ((4*x+u.2 : ℝ) : ℂ)) q :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).continuousAt
      exact (((continuousAt_const.cpow hZ hX).mul (continuousAt_const.cpow hZ hY)).mul
        (hR.cpow hN hT')).continuousWithinAt
  have hConst : ContinuousAt (fun q : ℂ × ℝ => (4 : ℂ)^(q.1-1)/(Real.pi : ℂ)*(-q.1)) p := by
    have hZ : ContinuousAt (fun q : ℂ × ℝ => q.1-1) p := by fun_prop
    exact ((hZ.const_cpow (Or.inl (by norm_num))).div_const _).mul continuous_fst.continuousAt.neg
  have hCont := hConst.mul ((hI p hpV).continuousAt (hV.mem_nhds hpV))
  apply (hCont.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hV.mem_nhds hpV] with q hq
  have he := (free_hyperbolic_resolvent_radial_derivatives q.1 (hr.trans hq.1) q.2 (hT.trans hq.2.2)).1.deriv
  rw [he]
  simp only [F,μ,radialBetaPowerIntegral,Pi.mul_apply,mul_assoc]

/-- The actual first radial derivative is a holomorphic spectral
family off the diagonal, on the same positive-real-part half-plane. -/
theorem free_hyperbolic_resolvent_radial_derivative_analyticOnNhd (t : ℝ) (ht : 0 < t) :
    AnalyticOnNhd ℂ (fun z => deriv (freeHyperbolicResolventKernel z) t) {z | 0 < z.re} := by
  intro z hz
  let r := z.re/2
  let R := z.re+1
  let V : Set ℂ := {w | r < w.re ∧ w.re < R}
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F (w : ℂ) (x : ℝ) := radialBetaPower w (-w-1) t x
  let β (x : ℝ) := (x : ℂ) ^ ((r : ℂ)-1) * (1-(x : ℂ)) ^ ((r : ℂ)-1)
  let M := (min t 1)^(-R-1)
  have hz₀ : 0 < z.re := hz
  have hr : 0 < r := half_pos hz₀
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hzV : z ∈ V := ⟨by dsimp only [r]; linarith only [hz₀],by dsimp only [R]; linarith⟩
  have hβ : Integrable β μ := by
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ 1 by norm_num)).mp
      (Complex.betaIntegral_convergent (show 0 < ((r:ℝ):ℂ).re from hr) hr)).mono_set
      Ioo_subset_Ioc_self
  have hMeas (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (radialBetaPower_continuousOn w (-w-1) t ht).aestronglyMeasurable measurableSet_Ioo
  have hHol : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => F w x) V := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    intro w hw
    have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
    have hY : 1-(x : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub]
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
    have hT : ((4*x+t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    have h1 : DifferentiableAt ℂ (fun q : ℂ => q-1) w := by fun_prop
    have h2 : DifferentiableAt ℂ (fun q : ℂ => -q-1) w := by fun_prop
    exact ((((differentiableAt_const _).cpow h1 hX).mul
      ((differentiableAt_const _).cpow h1 hY)).mul
        ((differentiableAt_const _).cpow h2 hT)).differentiableWithinAt
  have hDom : ∀ᵐ x ∂μ, ∀ w ∈ V, ‖F w x‖ ≤ ‖β x‖ * M := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx w hw
    exact radial_derivative_beta_majorant r R t hr ht w t x hw.1.le hw.2.le le_rfl hx
  have hI := WP.Analysis.differentiableOn_integral_of_holomorphic_dominated hV hMeas hHol hDom
    (hβ.norm.mul_const M)
  have hP : DifferentiableOn ℂ (fun w : ℂ => (4 : ℂ)^(w-1)/(Real.pi : ℂ)*(-w)) V := by
    intro w hw
    have hA : DifferentiableAt ℂ (fun q : ℂ => (4 : ℂ)^(q-1)/(Real.pi : ℂ)) w :=
      (((differentiableAt_id.sub_const (1:ℂ)).const_cpow (Or.inl (by norm_num))).div_const _)
    exact (hA.mul differentiableAt_id.neg).differentiableWithinAt
  have hFinal : DifferentiableOn ℂ (fun w => deriv (freeHyperbolicResolventKernel w) t) V := by
    apply (hP.mul hI).congr
    intro w hw
    have hd := (free_hyperbolic_resolvent_radial_derivatives w (hr.trans hw.1) t ht).1.deriv
    rw [hd]
    simp only [F,μ,radialBetaPowerIntegral,Pi.mul_apply,mul_assoc]
  exact hFinal.analyticOnNhd hV z hzV

private def betaPrimitiveDerivative (z : ℂ) (t x : ℝ) : ℂ :=
  radialBetaPower z (-z - 1 - 1) t x *
    (z * (1 - 2 * (x : ℂ)) * ((4 * x + t : ℝ) : ℂ) -
      4 * (z + 1) * (x : ℂ) * (1 - (x : ℂ)))

private theorem radial_beta_integrands (z : ℂ) (t x : ℝ) (ht : 0 < t) (hx : x ∈ Ioo 0 1) :
    ((t * (t + 4) : ℝ) : ℂ) * (z * (z + 1)) * radialBetaPower z (-z - 1 - 1) t x +
      ((2 * t + 4 : ℝ) : ℂ) * (-z) * radialBetaPower z (-z - 1) t x -
      (z * (z - 1)) * radialBetaPower z (-z) t x =
        (4 * z) * betaPrimitiveDerivative z t x := by
  let v := ((4 * x + t : ℝ) : ℂ)
  let β := (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1)
  have hV : v ≠ 0 := ofReal_ne_zero.mpr (by linarith only [ht,hx.1])
  have hOne : v ^ (-z - 1) = v ^ (-z - 1 - 1) * v := by
    calc
      _ = v ^ (-z - 1 - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [cpow_add _ _ hV,cpow_one]
  have hTwo : v ^ (-z) = v ^ (-z - 1 - 1) * v ^ 2 := by
    calc
      _ = v ^ (-z - 1 - 1 + (2 : ℂ)) := by congr 1; ring
      _ = _ := by rw [cpow_add _ _ hV]; norm_num [cpow_natCast]
  change ((t * (t + 4) : ℝ) : ℂ) * (z * (z + 1)) * (β * v ^ (-z - 1 - 1)) +
      ((2 * t + 4 : ℝ) : ℂ) * (-z) * (β * v ^ (-z - 1)) -
      (z * (z - 1)) * (β * v ^ (-z)) =
        (4 * z) * (β * v ^ (-z - 1 - 1) *
          (z * (1 - 2 * (x : ℂ)) * v - 4 * (z + 1) * (x : ℂ) * (1 - (x : ℂ))))
  rw [hOne,hTwo]
  have hVval : v = 4 * (x : ℂ) + (t : ℂ) := by
    simp only [v, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  simp only [hVval, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

private theorem radial_beta_integrals (z : ℂ) (hz : 0 < z.re) (t : ℝ) (ht : 0 < t) :
    ((t * (t + 4) : ℝ) : ℂ) * (z * (z + 1)) * radialBetaPowerIntegral z (-z - 1 - 1) t +
      ((2 * t + 4 : ℝ) : ℂ) * (-z) * radialBetaPowerIntegral z (-z - 1) t -
      (z * (z - 1)) * radialBetaPowerIntegral z (-z) t = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let U := ((t * (t + 4) : ℝ) : ℂ) * (z * (z + 1))
  let V := ((2 * t + 4 : ℝ) : ℂ) * (-z)
  let W := z * (z - 1)
  let f (x : ℝ) := U * radialBetaPower z (-z - 1 - 1) t x +
    V * radialBetaPower z (-z - 1) t x - W * radialBetaPower z (-z) t x
  let g := betaPrimitiveDerivative z t
  have hI₁ : Integrable (fun x => U * radialBetaPower z (-z - 1 - 1) t x) μ :=
    (radialBetaPower_integrable z _ hz t ht).const_mul _
  have hI₂ : Integrable (fun x => V * radialBetaPower z (-z - 1) t x) μ :=
    (radialBetaPower_integrable z _ hz t ht).const_mul _
  have hI₀ : Integrable (fun x => W * radialBetaPower z (-z) t x) μ :=
    (radialBetaPower_integrable z _ hz t ht).const_mul _
  have hFi : Integrable f μ := (hI₁.add hI₂).sub hI₀
  have hEq : f =ᵐ[μ] fun x => (4 * z) * g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact radial_beta_integrands z t x ht hx
  have hGi := (hFi.congr hEq).const_mul (4 * z)⁻¹
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hz
  have hZ : 4 * z ≠ 0 := mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) hz₀
  have hG : Integrable g μ := by
    apply hGi.congr
    exact Eventually.of_forall (fun x => by
      change (4 * z)⁻¹ * ((4 * z) * g x) = g x
      rw [← mul_assoc,inv_mul_cancel₀ hZ,one_mul])
  have hL : (0 : ℝ) ≤ 1 := by norm_num
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
    (continuousOn_freeKernelBetaPrimitive z hz t ht)
    (fun x hx => hasDerivAt_freeKernelBetaPrimitive z hz t x ht hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL).mpr hG)
  obtain ⟨hZero,hOne⟩ := free_kernel_beta_primitive_boundary z hz t
  rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo,hZero,hOne,sub_zero] at hFTC
  change (∫ x in Ioo (0 : ℝ) 1, g x) = 0 at hFTC
  have hIntegral : ∫ x, f x ∂μ = 0 := by
    rw [integral_congr_ae hEq, integral_const_mul]
    change (4 * z) * (∫ x in Ioo (0 : ℝ) 1, g x) = 0
    rw [hFTC,mul_zero]
  rw [show (∫ x, f x ∂μ) = U * radialBetaPowerIntegral z (-z - 1 - 1) t +
      V * radialBetaPowerIntegral z (-z - 1) t - W * radialBetaPowerIntegral z (-z) t by
        calc
          _ = (∫ x, (U * radialBetaPower z (-z - 1 - 1) t x +
                  V * radialBetaPower z (-z - 1) t x) ∂μ) -
              ∫ x, W * radialBetaPower z (-z) t x ∂μ := by
            simpa only [f,Pi.add_apply,Pi.sub_apply] using integral_sub (hI₁.add hI₂) hI₀
          _ = _ := by
            have hSum := integral_add hI₁ hI₂
            change (∫ x, (U * radialBetaPower z (-z - 1 - 1) t x +
              V * radialBetaPower z (-z - 1) t x) ∂μ) = _ at hSum
            rw [hSum,integral_const_mul,integral_const_mul,integral_const_mul]
            rfl] at hIntegral
  exact hIntegral

/-- The explicit free kernel satisfies the original radial resolvent
equation off the diagonal in `t = 2 (cosh d - 1)`. -/
theorem free_hyperbolic_resolvent_kernel_radial_equation (z : ℂ) (hz : 0 < z.re)
    (t : ℝ) (ht : 0 < t) :
    ((t * (t + 4) : ℝ) : ℂ) * deriv (deriv (freeHyperbolicResolventKernel z)) t +
      ((2 * t + 4 : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) t -
      (z * (z - 1)) * freeHyperbolicResolventKernel z t = 0 := by
  obtain ⟨hFirst,hSecond⟩ := free_hyperbolic_resolvent_radial_derivatives z hz t ht
  rw [hFirst.deriv,hSecond.deriv]
  let c := (4 : ℂ) ^ (z - 1) / (Real.pi : ℂ)
  change ((t * (t + 4) : ℝ) : ℂ) * (c * (-z * ((-z - 1) *
        radialBetaPowerIntegral z (-z - 1 - 1) t))) +
    ((2 * t + 4 : ℝ) : ℂ) * (c * (-z * radialBetaPowerIntegral z (-z - 1) t)) -
    (z * (z - 1)) * (c * radialBetaPowerIntegral z (-z) t) = 0
  calc
    _ = c * (((t * (t + 4) : ℝ) : ℂ) * (z * (z + 1)) *
      radialBetaPowerIntegral z (-z - 1 - 1) t +
        ((2 * t + 4 : ℝ) : ℂ) * (-z) * radialBetaPowerIntegral z (-z - 1) t -
        (z * (z - 1)) * radialBetaPowerIntegral z (-z) t) := by ring
    _ = _ := by rw [radial_beta_integrals z hz t ht,mul_zero]

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

private theorem radialBetaPowerIntegral_real_derivative (s t : ℝ) (ht : 0 < t) :
    radialBetaPowerIntegral (s : ℂ) (-(s : ℂ) - 1) t =
      (((∫ x in Ioo (0 : ℝ) 1, freeKernelRealDerivativeProfile s t x) : ℝ) : ℂ) := by
  let f := freeKernelRealDerivativeProfile s t
  have hCast := intervalIntegral.integral_ofReal (a := 0) (b := 1) (f := f) (μ := volume)
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hCast
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (f x : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hA : 0 ≤ 4 * x + t := by linarith only [hx.1,ht]
      change radialBetaPower (s : ℂ) (-(s : ℂ) - 1) t x = (freeKernelRealDerivativeProfile s t x : ℂ)
      simp only [radialBetaPower,freeKernelRealDerivativeProfile,Complex.ofReal_mul,
        Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),Complex.ofReal_cpow hA,
        Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
    _ = _ := hCast

private theorem free_hyperbolic_resolvent_real_flux_eq_rescaled
    (s t : ℝ) (hs : 1 < s) (ht : 0 < t) :
    (t : ℂ) * deriv (freeHyperbolicResolventKernel (s : ℂ)) t =
      (((4 : ℝ) ^ (s - 1) / Real.pi * (-s) *
        (∫ u in Ioi (0 : ℝ), ({u : ℝ | t * u < 1}).indicator
          (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u) : ℝ) : ℂ) := by
  have hsRe : 0 < ((s : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using zero_lt_one.trans hs
  rw [(free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hsRe t ht).1.deriv,
    radialBetaPowerIntegral_real_derivative s t ht]
  let C := (4 : ℝ) ^ (s - 1) / Real.pi * (-s)
  let I := ∫ x in Ioo (0 : ℝ) 1, freeKernelRealDerivativeProfile s t x
  let J := ∫ u in Ioi (0 : ℝ), ({u : ℝ | t * u < 1}).indicator
    (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u
  change (t : ℂ) * (((4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)) * (-(s : ℂ) * (I : ℂ))) =
    ((C * J : ℝ) : ℂ)
  have hP : (4 : ℂ) ^ ((s : ℂ) - 1) = (((4 : ℝ) ^ (s - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : 0 ≤ (4 : ℝ)),Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  have hJ : t * I = J := free_kernel_flux_scaling_identity s t ht
  rw [← hJ,hP]
  dsimp only [C]
  push_cast
  ring

/-- The free radial Green kernel has the exact normalized physical
outward flux at its diagonal, for initial real spectral parameters. -/
theorem free_hyperbolic_resolvent_diagonal_flux (s : ℝ) (hs : 1 < s) :
    Tendsto (fun t : ℝ => (t : ℂ) * deriv (freeHyperbolicResolventKernel (s : ℂ)) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-((4 * Real.pi : ℝ) : ℂ)⁻¹)) := by
  let C := (4 : ℝ) ^ (s - 1) / Real.pi * (-s)
  have hInt := free_kernel_flux_rescaled_integral_tendsto s hs
  rw [free_kernel_flux_profile_integral s (zero_lt_one.trans hs)] at hInt
  have hConst : C * ((4 : ℝ) ^ (-s) / s) = -(4 * Real.pi)⁻¹ := by
    have hPower : (4 : ℝ) ^ (s - 1) * (4 : ℝ) ^ (-s) = (4 : ℝ)⁻¹ := by
      rw [← Real.rpow_add (by norm_num),show s - 1 + -s = -1 by ring,Real.rpow_neg_one]
    calc
      _ = -((4 : ℝ) ^ (s - 1) * (4 : ℝ) ^ (-s)) / Real.pi := by
        dsimp only [C]
        field_simp [(zero_lt_one.trans hs).ne', Real.pi_ne_zero]
        <;> ring
      _ = _ := by rw [hPower]; ring
  have h := (Complex.continuous_ofReal.tendsto _).comp (hInt.const_mul C)
  rw [hConst,Complex.ofReal_neg,Complex.ofReal_inv] at h
  apply h.congr' _
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (free_hyperbolic_resolvent_real_flux_eq_rescaled s t hs ht).symm

end WP.V5.Spectral.SchulzeExact
