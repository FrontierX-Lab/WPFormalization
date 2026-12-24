import Papers.WP.Proof.Spectral.Funnel.Energy.CuspBoundaryMass

/-! The literal angular mean of a square-integrable eigenfunction in an
embedded cusp. The zero mode has an exact exponential instead of a one-sided
tail comparison. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

private theorem half_line_constant_mode_exact (v : ℝ→ℂ) (k : ℝ) (hk : 0<k)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hODE : ∀ r : ℝ, deriv (deriv v) r = k^2 • v r)
    (hL2 : IntegrableOn (fun r => ‖v r‖^2) (Ioi 0)) (r : ℝ) (hr : 0≤r) :
    v r = Real.exp (-k*r) • v 0 := by
  let e (t : ℝ) := Real.exp (-k*t) • v 0
  let q (t : ℝ) := v t-e t
  have he (t : ℝ) : HasDerivAt e ((-k*Real.exp (-k*t)) • v 0) t := by
    have hLin : HasDerivAt (fun x : ℝ=>-k*x) (-k) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (-k)
    have ht := ((Real.hasDerivAt_exp (-k*t)).comp t hLin).smul_const (v 0)
    simpa only [e,Function.comp_apply,mul_comm (Real.exp (-k*t)) (-k)] using ht
  have heD : deriv e = fun t=>-k • e t := by
    funext t
    rw [(he t).deriv,smul_smul]
  have he' : Differentiable ℝ e := fun t=>(he t).differentiableAt
  have heD2 (t : ℝ) : HasDerivAt (fun t=>-k • e t)
      (-k • ((-k*Real.exp (-k*t)) • v 0)) t := (he t).const_smul (-k:ℝ)
  have he'' : Differentiable ℝ (deriv e) := by
    rw [heD]
    exact fun t=>(heD2 t).differentiableAt
  have heODE (t : ℝ) : deriv (deriv e) t = k^2 • e t := by
    rw [heD,(heD2 t).deriv]
    unfold e
    rw [smul_smul,smul_smul,show -k*(-k*Real.exp (-k*t))=k^2*Real.exp (-k*t) by ring]
  have hqD : deriv q = fun r=>deriv v r-deriv e r :=
    funext fun t=>((hv t).hasDerivAt.sub (he' t).hasDerivAt).deriv
  have hq : Differentiable ℝ q := hv.sub he'
  have hq' : Differentiable ℝ (deriv q) := hqD ▸ (hv'.sub he'')
  have hqODE (t : ℝ) (_ : 0≤t) : deriv (deriv q) t = k^2 • q t := by
    rw [hqD,deriv_fun_sub (hv' t) (he'' t),hODE t,heODE t,smul_sub]
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have heL2 : Integrable (fun t=>‖e t‖^2) μ := by
    have heE (t : ℝ) : ‖e t‖^2=Real.exp (-2*k*t)*‖v 0‖^2 := by
      unfold e
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,pow_two (Real.exp _),←Real.exp_add]
      congr 2
      ring
    have hRate : -2*k<0 := by linarith
    simpa only [heE] using (integrableOn_exp_mul_Ioi hRate 0).mul_const (‖v 0‖^2)
  have hVmem := (memLp_two_iff_integrable_sq_norm hv.continuous.aestronglyMeasurable).mpr hL2
  have hEmem := (memLp_two_iff_integrable_sq_norm he'.continuous.aestronglyMeasurable).mpr heL2
  have hqL2 : IntegrableOn (fun t=>‖q t‖^2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq_norm hq.continuous.aestronglyMeasurable).mp (hVmem.sub hEmem)
  have hq0 : q 0=0 := by simp [q,e]
  have h0 := halfLine_mode_zero_of_boundary q (fun _=>k^2) 0 k hk hq hq'
    (fun _ _=>le_rfl) hqODE hqL2 le_rfl hq0 r hr
  exact sub_eq_zero.mp h0

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual zero Fourier coefficient of the period-one cusp profile is
the boundary mean multiplied by `exp ((1/2-k)*r)`. The period is that of the
same geometrically embedded cusp, and no growth premise is imposed. -/
theorem actual_log_cusp_zero_mode_eq
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (r : ℝ) (hr : 0≤r) :
    actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0 r =
      Real.exp ((1/2-k)*r) • actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0 0 := by
  let f := actualLogCuspPullback Γ u P Y hY
  let b (m : ℤ) (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient f m r
  let M (r : ℝ) := (Y*Real.exp r)⁻¹*∫ t in Ico (0:ℝ) 1, ‖f (r,t)‖^2
  have hf : Continuous f := (actual_log_cusp_eigen_equation Γ u P Y hY _ hu).1.continuous
  have hSums (r : ℝ) : HasSum (fun m => ‖b m r‖^2) (M r) := by
    have h := (actualCircleCoefficients_parseval (fun t => f (r,t))
      (hf.comp (continuous_const.prodMk continuous_id))).mul_left ((Y*Real.exp r)⁻¹)
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc] at h
    have hρ : 0≤cuspModeWeight Y r := by unfold cuspModeWeight; positivity
    simpa only [b,norm_smul,Real.norm_of_nonneg hρ,mul_pow,cusp_mode_weight_sq Y hY r,
      actualRadialCoefficient,M] using h
  have hM : IntegrableOn M (Ioi 0) :=
    (actual_log_cusp_square_mass Γ u hu.1 P Y hY hInj).1
  obtain ⟨hD,hD',hODE⟩ := actual_log_cusp_conjugated_mode Γ u P Y hY γ hFrame k hu 0
  have hb : Differentiable ℝ (b 0) := hD
  have hb' : Differentiable ℝ (deriv (b 0)) := hD'
  have hODE' (t : ℝ) : deriv (deriv (b 0)) t=k^2 • b 0 t := by
    simpa only [b,f,Int.cast_zero,zero_pow two_ne_zero,mul_zero,zero_mul,add_zero] using hODE t
  have hL2 : IntegrableOn (fun t=>‖b 0 t‖^2) (Ioi 0) := by
    apply hM.mono' (hb.continuous.norm.pow 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←(hSums t).tsum_eq]
    exact (hSums t).summable.le_tsum 0 (fun j _=>sq_nonneg _)
  have hExact := half_line_constant_mode_exact (b 0) k hk hb hb' hODE' hL2 r hr
  have hRho : 0<cuspModeWeight Y r := by unfold cuspModeWeight; positivity
  have hR : Real.exp (-k*r)*cuspModeWeight Y 0 =
      cuspModeWeight Y r*Real.exp ((1/2-k)*r) := by
    unfold cuspModeWeight
    simp only [neg_zero,zero_div,Real.exp_zero,mul_one]
    rw [mul_assoc,←Real.exp_add,mul_comm (Real.exp _) (Real.sqrt _)]
    congr 2
    ring
  change cuspModeWeight Y r • actualRadialCoefficient f 0 r =
      Real.exp (-k*r) • (cuspModeWeight Y 0 • actualRadialCoefficient f 0 0) at hExact
  rw [smul_smul,hR,←smul_smul] at hExact
  exact (smul_right_injective ℂ hRho.ne') hExact

/-- At a positive real normalized eigenstate, the actual real angular
mean is nondecreasing through the observation annulus. -/
theorem actual_log_cusp_zero_mean_le
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hk' : k≤1/2) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hPos : ∀ p, 0≤(u p).re) (r : ℝ) (hr : 0≤r) :
    (∫ t in Ico (0:ℝ) 1, (actualLogCuspPullback Γ u P Y hY (0,t)).re) ≤
      ∫ t in Ico (0:ℝ) 1, (actualLogCuspPullback Γ u P Y hY (r,t)).re := by
  let f := actualLogCuspPullback Γ u P Y hY
  have hf : Continuous f := (actual_log_cusp_eigen_equation Γ u P Y hY _ hu).1.continuous
  have he (r : ℝ) : (actualRadialCoefficient f 0 r).re =
      ∫ t in Ico (0:ℝ) 1, (f (r,t)).re := by
    unfold actualRadialCoefficient actualCircleCoefficient circleMode
    simp only [Int.cast_zero,zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,map_one,one_mul]
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc]
    have hI : IntegrableOn (fun t : ℝ=>f (r,t)) (Ico 0 1) :=
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
    change RCLike.re (∫ t in Ico (0:ℝ) 1, f (r,t))=_
    exact (integral_re hI).symm
  change (∫ t in Ico (0:ℝ) 1, (f (0,t)).re)≤_
  have hR := congrArg Complex.re (actual_log_cusp_zero_mode_eq Γ u P Y hY γ hFrame k hk hu hInj r hr)
  change (actualRadialCoefficient f 0 r).re =
    (Real.exp ((1/2-k)*r) • actualRadialCoefficient f 0 0).re at hR
  rw [Complex.smul_re,he r,he 0] at hR
  change _ ≤ ∫ t in Ico (0:ℝ) 1, (f (r,t)).re
  rw [hR]
  have hB : 0≤∫ t in Ico (0:ℝ) 1, (f (0,t)).re := integral_nonneg (fun t=>hPos _)
  exact le_mul_of_one_le_left hB (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hk') hr))

end WP.V5.Spectral.FunnelModes
