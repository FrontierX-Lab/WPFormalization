import Papers.WP.Proof.Spectral.Funnel.Energy.CuspEmbeddedTailDecay

/-! A smooth original graph solution with zero constant mode on a
homogeneous physical cusp tail has the same original high-mode decay as a
global eigensection. The forcing on the retained surface is unrestricted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

namespace WP.V5.Spectral.FunnelModes

private theorem hasDerivAt_eigen_cusp_mode_weight (Y r : ℝ) :
    HasDerivAt (cuspModeWeight Y) ((-1/2:ℝ)*cuspModeWeight Y r) r := by
  have hLinear : HasDerivAt (fun x : ℝ => -x/2) (-1/2:ℝ) r := (hasDerivAt_id r).neg.div_const 2
  have h := ((Real.hasDerivAt_exp (-r/2)).comp r hLinear).const_mul (Real.sqrt (1/Y))
  convert h using 1
  · funext x
    simp only [cuspModeWeight,Function.comp_apply]
  · unfold cuspModeWeight
    ring


private theorem conjugated_local_homogeneous_mode
    (Y β : ℝ) (f : ℝ×ℝ→ℂ) (hf : ContDiff ℝ 2 f) (m : ℤ)
    (hPeriod : ∀ r t : ℝ,f (r,t+1)=f (r,t))
    (hPDE : ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ,
      radialPartial (radialPartial f) (r,t)-radialPartial f (r,t)+
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t)=(-β) • f (r,t)) :
    let b := fun r => cuspModeWeight Y r • actualRadialCoefficient f m r
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧
      ∀ r ≥ 0,deriv (deriv b) r = (1/4-β+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2) • b r := by
  let a := actualRadialCoefficient f m
  let b := fun r => cuspModeWeight Y r • a r
  change Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧ _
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
  intro r hr
  have h := cusp_mode_projection_c2 Y β f hf m r (hPeriod r) (hPDE r hr)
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

private theorem high_cusp_potential_lower (Y β : ℝ) (hY : 0 < Y)
    (hHeight : 1 ≤ 1 / 4 - β + 4 * Real.pi ^ 2 * Y ^ 2)
    (m : ℤ) (hm : m ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    (1 : ℝ) ^ 2 ≤
      1 / 4 - β + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * (Y * Real.exp x) ^ 2 := by
  have hAbs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hAbs 2
  have hxY : Y ≤ Y * Real.exp x :=
    le_mul_of_one_le_right hY.le (Real.one_le_exp hx)
  have hSq : Y ^ 2 ≤ (Y * Real.exp x) ^ 2 := pow_le_pow_left₀ hY.le hxY 2
  rw [one_pow]
  refine hHeight.trans (add_le_add_right ?_ _)
  calc
    4 * Real.pi ^ 2 * Y ^ 2 ≤ 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * Y ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg Y)
      simpa only [mul_one] using h
    _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)


variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual homogeneous cusp's weighted angular mass decays exponentially,
assuming its literal constant mode vanishes there. -/
theorem actual_log_cusp_local_homogeneous_radial_decay
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet ∧
      MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hEquation : ∀ r ≥ 0, ∀ t : ℝ,
      let z := P • logarithmicCuspPoint Y hY (r,t)
      ActualPDE.positiveHyperbolicExpression Γ u z = (β:ℂ) * u (OrbitSurface.projection Γ z))
    (hZero : ∀ r ≥ 0, actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0 r=0)
    (hHeight : 1 ≤ 1/4-β+4*Real.pi^2*Y^2)
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    actual_log_cusp_radial_mass Γ u P Y hY s ≤
      Real.exp (-2*(s-r))*actual_log_cusp_radial_mass Γ u P Y hY r := by
  let f := actualLogCuspPullback Γ u P Y hY
  let b (m : ℤ) (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient f m r
  have hEq := actual_log_cusp_complex_eigen_equation_on Γ (m:=2) le_rfl u P Y hY (β:ℂ)
    hu.1 (Ici (0:ℝ)) hEquation
  have hf : ContDiff ℝ 2 f := hEq.1
  have hODE (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
      radialPartial (radialPartial f) (r,t)-radialPartial f (r,t)+
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t)=(-β) • f (r,t) := by
    simpa only [Complex.real_smul,Complex.ofReal_neg,smul_eq_mul] using hEq.2 r (show r∈Ici (0:ℝ) from hr) t
  have hSums (r : ℝ) : HasSum (fun m : ℤ => ‖b m r‖^2) (actual_log_cusp_radial_mass Γ u P Y hY r) := by
    have h := (actualCircleCoefficients_parseval (fun t => f (r,t))
      (hf.continuous.comp (continuous_const.prodMk continuous_id))).mul_left ((Y * Real.exp r)⁻¹)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at h
    have hw : 0 ≤ cuspModeWeight Y r := by unfold cuspModeWeight; positivity
    simpa only [norm_smul, Real.norm_of_nonneg hw, mul_pow, cusp_mode_weight_sq Y hY r,
      actualRadialCoefficient, actual_log_cusp_radial_mass, f, b] using h


  have huC := actual_complex_surface_continuous Γ u (hu.1.of_le (by norm_num))
  have hM := (actual_log_cusp_square_mass_of_continuous Γ u huC hu.2 P Y hY hInj).1
  have hScaled := (hSums r).mul_left (Real.exp (-2*(s-r)))
  rw [←(hSums s).tsum_eq,←hScaled.tsum_eq]
  refine (hSums s).summable.tsum_le_tsum (fun m => ?_) hScaled.summable
  change ‖b m s‖^2≤Real.exp (-2*(s-r))*‖b m r‖^2
  by_cases hm : m=0
  · subst m
    simp [b,f,hZero r hr,hZero s (hr.trans hrs)]
  · obtain ⟨hb,hb',hbODE⟩ := conjugated_local_homogeneous_mode Y β f hf m
      (actual_log_cusp_periodic Γ u P Y hY γ hFrame) hODE
    have hModeL2 : IntegrableOn (fun x => ‖b m x‖^2) (Ioi (0:ℝ)) := by
      apply hM.mono' (hb.continuous.norm.pow 2).aestronglyMeasurable
      filter_upwards with x
      change ‖‖b m x‖^2‖ ≤ actual_log_cusp_radial_mass Γ u P Y hY x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←(hSums x).tsum_eq]
      exact (hSums x).summable.le_tsum m (fun j _ => sq_nonneg _)
    have hDecay := halfLine_mode_exponential_decay (b m)
      (fun x => 1/4-β+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp x)^2)
      0 1 zero_lt_one hb hb' (high_cusp_potential_lower Y β hY hHeight m hm) hbODE hModeL2 r hr s hrs
    have hsquare : Real.exp (-(1:ℝ)*(s-r))^2=Real.exp (-2*(s-r)) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hDecay 2).trans_eq (by rw [mul_pow,hsquare])

/-- The actual area mass of a locally homogeneous zero-mean cusp graph
solution decays under the genuine physical change of truncation height. -/
theorem actual_cusp_local_homogeneous_tail_mass_decay
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet ∧
      MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hEquation : ∀ r ≥ 0, ∀ t : ℝ,
      let z := P • logarithmicCuspPoint Y hY (r,t)
      ActualPDE.positiveHyperbolicExpression Γ u z = (β:ℂ) * u (OrbitSurface.projection Γ z))
    (hZero : ∀ r ≥ 0, actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0 r=0)
    (hHeight : 1 ≤ 1/4-β+4*Real.pi^2*Y^2) (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Y*Real.exp d)),
        ‖u p‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*d)*
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ := by
  let Z := Y * Real.exp d
  have hZ : 0 < Z := mul_pos hY (Real.exp_pos d)
  have hYZ : Y ≤ Z := le_mul_of_one_le_right hY.le (Real.one_le_exp hd)
  have hStrip : horoballStrip 1 Z ⊆ horoballStrip 1 Y :=
    fun _ hx => ⟨hx.1,hYZ.trans_lt hx.2⟩
  have hInjZ : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Z) :=
    hInj.mono (image_mono hStrip)
  have hCont := actual_complex_surface_continuous Γ u (hu.1.of_le (by norm_num))
  obtain ⟨hLow,hLowEq⟩ := actual_log_cusp_square_mass_of_continuous Γ u hCont hu.2 P Y hY hInj
  obtain ⟨hHigh,hHighEq⟩ := actual_log_cusp_square_mass_of_continuous Γ u hCont hu.2 P Z hZ hInjZ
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
  change (∫ r in Ioi (0:ℝ), N r) ≤ ∫ r in Ioi (0:ℝ), Real.exp (-2*d)*M r
  apply integral_mono_ae hHigh (hLow.const_mul _)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have hDecay := actual_log_cusp_local_homogeneous_radial_decay Γ u P Y hY γ hFrame β hu hInj hEquation
    hZero hHeight r (r+d) hr.le (le_add_of_nonneg_right hd)
  rw [add_sub_cancel_left] at hDecay
  change N r ≤ Real.exp (-2*d)*M r
  rwa [hShift]

end WP.V5.Spectral.FunnelModes
