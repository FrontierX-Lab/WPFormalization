import Papers.WP.Proof.Spectral.Funnel.Energy.CuspPeriodMass
import Papers.WP.Proof.Spectral.Funnel.Energy.CircleParseval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The original cusp end contribution to (K.21), on the physical L² measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Angular square mass at logarithmic height, with its exact physical
circumference. -/
def actual_log_cusp_radial_mass (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (r : ℝ) : ℝ :=
  (Y*Real.exp r)⁻¹ * ∫ t in Ico (0:ℝ) 1, ‖actualLogCuspPullback Γ u P Y hY (r,t)‖^2

/-- On a physical period-one cusp the sharp squared mode decay holds
between arbitrary ordered logarithmic heights. All signs and the zero
Fourier mode are included in the angular norm. -/
theorem actual_log_cusp_radial_mass_decay_c2
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : IsC2EigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    actual_log_cusp_radial_mass Γ u P Y hY s ≤
      Real.exp (-2*k*(s-r)) * actual_log_cusp_radial_mass Γ u P Y hY r := by
  let f := actualLogCuspPullback Γ u P Y hY
  let w (r : ℝ) := (Y*Real.exp r)⁻¹
  let M (r : ℝ) := w r * ∫ t in Ico (0:ℝ) 1, ‖f (r,t)‖^2
  let b (m : ℤ) (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient f m r
  let D (m : ℤ) (r : ℝ) := ‖b m r‖^2
  have hf : Continuous f := (actual_log_cusp_eigen_equation_c2 Γ u P Y hY _ hu).1.continuous
  have hSums (r : ℝ) : HasSum (fun m => D m r) (M r) := by
    have h := (actualCircleCoefficients_parseval (fun t => f (r,t))
      (hf.comp (continuous_const.prodMk continuous_id))).mul_left (w r)
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc] at h
    have hρ : 0≤cuspModeWeight Y r := by unfold cuspModeWeight; positivity
    change HasSum (fun m => ‖cuspModeWeight Y r • actualRadialCoefficient f m r‖^2) _
    simpa only [norm_smul,Real.norm_of_nonneg hρ,mul_pow,cusp_mode_weight_sq Y hY r,
      actualRadialCoefficient,w] using h
  have hCont := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by norm_num))
  have hM : IntegrableOn M (Ioi (0:ℝ)) :=
    (actual_log_cusp_square_mass_of_continuous Γ u hCont hu.1.2 P Y hY hInj).1
  change M s ≤ Real.exp (-2*k*(s-r))*M r
  have hComp : M s ≤ Real.exp (-2*k*(s-r))*M r := by
    have hS := (hSums r).mul_left (Real.exp (-2*k*(s-r)))
    rw [←(hSums s).tsum_eq,←hS.tsum_eq]
    refine (hSums s).summable.tsum_le_tsum (fun m => ?_) hS.summable
    obtain ⟨hb,hb',hODE⟩ := actual_log_cusp_conjugated_mode_c2 Γ u P Y hY γ hFrame k hu m
    have hb₀ : Differentiable ℝ (b m) := hb
    have hb₁ : Differentiable ℝ (deriv (b m)) := hb'
    have hODE' (x : ℝ) (_ : 0≤x) : deriv (deriv (b m)) x =
        (k^2+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp x)^2) • b m x := hODE x
    have hInt : IntegrableOn (D m) (Ioi 0) := by
      apply hM.mono' (hb₀.continuous.norm.pow 2).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      rw [←(hSums x).tsum_eq]
      exact (hSums x).summable.le_tsum m (fun j _ => sq_nonneg _)
    have hh := halfLine_mode_exponential_decay (b m)
      (fun x => k^2+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp x)^2) 0 k hk hb₀ hb₁
      (fun x _ => le_add_of_nonneg_right (by positivity)) hODE' hInt r hr s hrs
    have he : Real.exp (-k*(s-r))^2=Real.exp (-2*k*(s-r)) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [mul_pow,he])
  exact hComp

/-- On a physical period-one cusp the sharp squared mode decay holds
between arbitrary ordered logarithmic heights. All signs and the zero
Fourier mode are included in the angular norm. -/
theorem actual_log_cusp_radial_mass_decay
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    actual_log_cusp_radial_mass Γ u P Y hY s ≤
      Real.exp (-2*k*(s-r)) * actual_log_cusp_radial_mass Γ u P Y hY r :=
  actual_log_cusp_radial_mass_decay_c2 Γ u P Y hY γ hFrame k hk
    (isC2EigenSection_of_smooth Γ hu) hInj r s hr hrs

/-- The sharp boundary-mass inequality on the actual embedded cusp.
The boundary circumference is exactly 1/Y, with all Fourier signs and
the zero mode included. -/
theorem actual_cusp_end_mass_le_boundary
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
      ‖u p‖^2 ∂OrbitSurface.area Γ) ≤
      ((1/Y) * ∫ t in Ico (0:ℝ) 1, ‖actualLogCuspPullback Γ u P Y hY (0,t)‖^2)/(2*k) := by
  let w (r : ℝ) := (Y*Real.exp r)⁻¹
  let M := actual_log_cusp_radial_mass Γ u P Y hY
  obtain ⟨hM,hMdis⟩ := actual_log_cusp_square_mass Γ u hu.1 P Y hY hInj
  change IntegrableOn M (Ioi (0:ℝ)) at hM
  have hComp (r : ℝ) (hr : 0≤r) : M r ≤ Real.exp (-2*k*r)*M 0 := by
    simpa only [M, sub_zero] using
      actual_log_cusp_radial_mass_decay Γ u P Y hY γ hFrame k hk hu hInj 0 r le_rfl hr
  have he : w 0=1/Y := by simp [w,one_div]
  rw [←hMdis,←he]
  change (∫ r in Ioi (0:ℝ), M r) ≤ M 0/(2*k)
  have hRate : -2*k<0 := by linarith
  calc
    _ ≤ ∫ r in Ioi (0:ℝ), Real.exp (-2*k*r)*M 0 := by
      apply integral_mono_ae hM ((integrableOn_exp_mul_Ioi hRate 0).mul_const _)
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
      exact hComp r hr.le
    _ = _ := by
      rw [integral_mul_const,integral_exp_mul_Ioi hRate 0,mul_zero,Real.exp_zero]
      field_simp [hk.ne']

/-- Raising the genuine cusp cutoff from `Y` to `Y * exp d` keeps at most
`exp (-2*k*d)` times the original tail mass. The decrease is valid for
every actual subquarter eigensection, including its residual zero mode. -/
theorem actual_cusp_tail_mass_decay_c2
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : IsC2EigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Y*Real.exp d)),
      ‖u p‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*d) *
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ := by
  let Z := Y * Real.exp d
  have hZ : 0 < Z := mul_pos hY (Real.exp_pos d)
  have hYZ : Y ≤ Z := le_mul_of_one_le_right hY.le (Real.one_le_exp hd)
  have hStrip : horoballStrip 1 Z ⊆ horoballStrip 1 Y :=
    fun _ hx => ⟨hx.1,hYZ.trans_lt hx.2⟩
  have hInjZ : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Z) :=
    hInj.mono (image_mono hStrip)
  have hCont := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by norm_num))
  obtain ⟨hLow,hLowEq⟩ := actual_log_cusp_square_mass_of_continuous Γ u hCont hu.1.2 P Y hY hInj
  obtain ⟨hHigh,hHighEq⟩ := actual_log_cusp_square_mass_of_continuous Γ u hCont hu.1.2 P Z hZ hInjZ
  let M := actual_log_cusp_radial_mass Γ u P Y hY
  let N := actual_log_cusp_radial_mass Γ u P Z hZ
  have hShift (r : ℝ) : N r = M (r+d) := by
    have hHeight : Z*Real.exp r = Y*Real.exp (r+d) := by
      rw [Real.exp_add]
      unfold Z
      ring
    have hPoint (t : ℝ) :
        logarithmicCuspPoint Z hZ (r,t) = logarithmicCuspPoint Y hY (r+d,t) := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · exact hHeight
    simp only [N, M, actual_log_cusp_radial_mass, actualLogCuspPullback, hHeight, hPoint]
  rw [← hHighEq, ← hLowEq, ← integral_const_mul]
  change (∫ r in Ioi (0:ℝ), N r) ≤ ∫ r in Ioi (0:ℝ), Real.exp (-2*k*d)*M r
  apply integral_mono_ae hHigh (hLow.const_mul _)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have hDecay := actual_log_cusp_radial_mass_decay_c2 Γ u P Y hY γ hFrame k hk hu hInj
    r (r+d) hr.le (le_add_of_nonneg_right hd)
  rw [add_sub_cancel_left] at hDecay
  change N r ≤ Real.exp (-2*k*d)*M r
  rwa [hShift]

/-- Raising the genuine cusp cutoff from `Y` to `Y * exp d` keeps at most
`exp (-2*k*d)` times the original tail mass. The decrease is valid for
every actual subquarter eigensection, including its residual zero mode. -/
theorem actual_cusp_tail_mass_decay
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hk : 0<k) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Y*Real.exp d)),
      ‖u p‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*k*d) *
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ :=
  actual_cusp_tail_mass_decay_c2 Γ u P Y hY γ hFrame k hk
    (isC2EigenSection_of_smooth Γ hu) hInj d hd

end WP.V5.Spectral.FunnelModes
