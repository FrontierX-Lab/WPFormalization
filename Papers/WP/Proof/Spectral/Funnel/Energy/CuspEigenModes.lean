import Papers.WP.Proof.Spectral.Funnel.Energy.CuspBoundaryMass

/-! Weighted Fourier modes on an original cusp at arbitrary real eigenvalue. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem hasDerivAt_eigen_cusp_mode_weight (Y r : ℝ) :
    HasDerivAt (cuspModeWeight Y) ((-1/2:ℝ)*cuspModeWeight Y r) r := by
  have hLinear : HasDerivAt (fun x : ℝ => -x/2) (-1/2:ℝ) r := (hasDerivAt_id r).neg.div_const 2
  have h := ((Real.hasDerivAt_exp (-r/2)).comp r hLinear).const_mul (Real.sqrt (1/Y))
  convert h using 1
  · funext x
    simp only [cuspModeWeight,Function.comp_apply]
  · unfold cuspModeWeight
    ring

set_option maxHeartbeats 800000 in
-- The cusp mode differentiates the original Fourier integrals twice.
/-- The physical density conjugation gives the exact radial potential at each eigenvalue. -/
theorem actual_log_cusp_conjugated_eigen_mode_c2 (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ))
    (Y : ℝ) (hY : 0 < Y) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ) (hu : IsC2EigenSection Γ β u) (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m
    let b := fun r => cuspModeWeight Y r • a r
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧
      ∀ r, deriv (deriv b) r = (1/4-β+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2) • b r := by
  dsimp only
  let f := actualLogCuspPullback Γ u P Y hY
  let a := actualRadialCoefficient f m
  let b := fun r => cuspModeWeight Y r • a r
  obtain ⟨hf,hPDE⟩ := actual_log_cusp_eigen_equation_c2 Γ u P Y hY _ hu
  have ha₁ := contDiff_actualRadialCoefficient f (hf.of_le (by norm_num)) m
  have hD : deriv a = actualRadialCoefficient (radialPartial f) m := by
    funext r
    exact (hasDerivAt_actualRadialCoefficient f (hf.of_le (by norm_num)) m r).deriv
  have hf₁ : ContDiff ℝ 1 (radialPartial f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have ha : Differentiable ℝ a := ha₁.differentiable (by simp)
  have ha' : Differentiable ℝ (deriv a) := hD ▸
    (contDiff_actualRadialCoefficient _ hf₁ m).differentiable (by simp)
  have hd (r : ℝ) := ((hasDerivAt_eigen_cusp_mode_weight Y r).smul (ha r).hasDerivAt)
  have hb : deriv b = fun r =>
      cuspModeWeight Y r • deriv a r + ((-1/2:ℝ)*cuspModeWeight Y r) • a r :=
    funext (fun r => (hd r).deriv)
  have hdd (r : ℝ) :=
    (((hasDerivAt_eigen_cusp_mode_weight Y r).smul (ha' r).hasDerivAt).add
      (((hasDerivAt_eigen_cusp_mode_weight Y r).const_mul (-1/2:ℝ)).smul (ha r).hasDerivAt))
  refine ⟨fun r => (hd r).differentiableAt,?_,?_⟩
  · rw [hb]
    exact fun r => (hdd r).differentiableAt
  intro r
  have h := cusp_mode_projection_c2 Y _ f hf m r (actual_log_cusp_periodic Γ u P Y hY γ hFrame r)
    (hPDE r)
  change deriv (deriv a) r-deriv a r =
    (4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2-β) • a r at h
  change deriv (deriv b) r = _ • b r
  have he : HasDerivAt (fun w => cuspModeWeight Y w • deriv a w +
      ((-1/2:ℝ)*cuspModeWeight Y w) • a w)
      (cuspModeWeight Y r • deriv (deriv a) r + ((-1/2:ℝ)*cuspModeWeight Y r) • deriv a r +
        (((-1/2:ℝ)*cuspModeWeight Y r) • deriv a r +
          ((-1/2:ℝ)*((-1/2:ℝ)*cuspModeWeight Y r)) • a r)) r := hdd r
  rw [hb,he.deriv]
  simp only [b,Complex.real_smul] at h ⊢
  push_cast at h ⊢
  linear_combination (cuspModeWeight Y r:ℂ)*h

/-- The exact radial equation of the weighted mode of a smooth native eigensection. -/
theorem actual_log_cusp_conjugated_eigen_mode (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ))
    (Y : ℝ) (hY : 0 < Y) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ) (hu : ActualPDE.IsEigenSection Γ β u) (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m
    let b := fun r => cuspModeWeight Y r • a r
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧
      ∀ r, deriv (deriv b) r = (1/4-β+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2) • b r :=
  actual_log_cusp_conjugated_eigen_mode_c2 Γ u P Y hY γ hFrame β (isC2EigenSection_of_smooth Γ hu) m


/-- Parseval on the physical period-one cusp, including the true area density. -/
theorem actual_log_cusp_weighted_parseval
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (β : ℝ) (hu : IsC2EigenSection Γ β u) (r : ℝ) :
    HasSum (fun m : ℤ => ‖cuspModeWeight Y r •
      actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m r‖ ^ 2)
      (actual_log_cusp_radial_mass Γ u P Y hY r) := by
  let f := actualLogCuspPullback Γ u P Y hY
  have hf : Continuous f := (actual_log_cusp_eigen_equation_c2 Γ u P Y hY β hu).1.continuous
  have h := (actualCircleCoefficients_parseval (fun t => f (r,t))
    (hf.comp (continuous_const.prodMk continuous_id))).mul_left ((Y * Real.exp r)⁻¹)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at h
  have hw : 0 ≤ cuspModeWeight Y r := by unfold cuspModeWeight; positivity
  simpa only [norm_smul, Real.norm_of_nonneg hw, mul_pow, cusp_mode_weight_sq Y hY r,
    actualRadialCoefficient, actual_log_cusp_radial_mass, f] using h

/-- The original surface L² mass makes each weighted Fourier coefficient
square integrable on the logarithmic half-line. -/
theorem actual_weighted_cusp_mode_integrable
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (β : ℝ) (hu : IsC2EigenSection Γ β u) (m : ℤ)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    IntegrableOn
      (fun r => ‖cuspModeWeight Y r •
        actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m r‖ ^ 2) (Ioi 0) := by
  let f := actualLogCuspPullback Γ u P Y hY
  have hf : ContDiff ℝ 2 f := (actual_log_cusp_eigen_equation_c2 Γ u P Y hY β hu).1
  have hWeight : Continuous (cuspModeWeight Y) :=
    (show Differentiable ℝ (cuspModeWeight Y) from
      fun r => (hasDerivAt_eigen_cusp_mode_weight Y r).differentiableAt).continuous
  have hb : Continuous (fun r => cuspModeWeight Y r • actualRadialCoefficient f m r) :=
    hWeight.smul (contDiff_actualRadialCoefficient f (hf.of_le (by norm_num)) m).continuous
  have hCont := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by norm_num))
  have hM : IntegrableOn (actual_log_cusp_radial_mass Γ u P Y hY) (Ioi 0) :=
    (actual_log_cusp_square_mass_of_continuous Γ u hCont hu.1.2 P Y hY hInj).1
  apply hM.mono' (hb.norm.pow 2).aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := actual_log_cusp_weighted_parseval Γ u P Y hY β hu r
  rw [← h.tsum_eq]
  exact h.summable.le_tsum m (fun j _ => sq_nonneg _)

end WP.V5.Spectral.FunnelModes
