import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricCuspModes
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspZeroModeObservation

/-! Square integrability of the exact resolvent remainder fixes the incoming
coefficient in the actual period-one Fourier constant term. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory
open scoped Topology ContDiff MatrixGroups UpperHalfPlane ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

private theorem continuous_log_cusp_pullback {u : ActualPDE.Surface Γ → ℂ} (hu : Continuous u)
    (P : SL(2,ℝ)) (Y : ℝ) (hY : 0 < Y) : Continuous (actualLogCuspPullback Γ u P Y hY) := by
  have h : Continuous (logarithmicCuspPoint Y hY) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (continuous_const.mul (Real.continuous_exp.comp continuous_fst)))
  exact hu.comp ((OrbitSurface.continuous_projection Γ).comp ((isometry_smul ℍ P).continuous.comp h))

private theorem actualZeroMode_eq_interval (v : ℝ × ℝ → ℂ) (r : ℝ) :
    actualRadialCoefficient v 0 r = ∫ t in (0:ℝ)..1, v (r,t) := by
  simp [actualRadialCoefficient,actualCircleCoefficient,circleMode]

theorem original_cutoff_deep_zero_mode (i j : Fin C.count) (s : ℂ) {T Y : ℝ}
    (hT : C.height j < T) (hY : 0<Y) (hI : C.height i < Y) (hYT : T+1 ≤ Y)
    (r : ℝ) (hr : 0 ≤ r) :
    actualRadialCoefficient
      (actualLogCuspPullback Γ (originalIncomingCuspWave Γ C j s T) (C.scaling i) Y hY) 0 r =
      (if i = j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) := by
  let y : {y : ℝ // 0 < y} := ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩
  have hYle : Y ≤ y.val := le_mul_of_one_le_right hY.le (Real.one_le_exp_iff.mpr hr)
  have hPts (t : ℝ) : logarithmicCuspPoint Y hY (r,t) = Cusps.upperPoint t y := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change t = ((t : ℂ) + (y.val : ℂ)*Complex.I).re
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    · change Y*Real.exp r = ((t : ℂ) + (y.val : ℂ)*Complex.I).im
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,zero_mul,mul_one,add_zero,zero_add,y]
  have hValue (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      actualLogCuspPullback Γ (originalIncomingCuspWave Γ C j s T) (C.scaling i) Y hY (r,t) =
        if i = j then (y.val : ℂ)^s else 0 := by
    rw [actualLogCuspPullback,hPts t]
    exact original_incoming_cusp_wave_deep Γ C i j s hT t ht y (hI.trans_le hYle) (hYT.trans hYle)
  have hPower : (y.val : ℂ)^s = (Y : ℂ)^s*Complex.exp (s*(r : ℂ)) := by
    have hExp : (Real.exp r : ℂ)^s = Complex.exp (s*(r : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm]
    change ((Y*Real.exp r : ℝ) : ℂ)^s = _
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hY.le (Real.exp_pos _).le,hExp]
  rw [actualZeroMode_eq_interval,intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ t : ℝ in Ico (0:ℝ) 1, (if i = j then (y.val : ℂ)^s else 0) :=
      setIntegral_congr_fun measurableSet_Ico hValue
    _ = _ := by simp [integral_const,hPower,ite_mul]

/-- A square-integrable original cusp section has zero incoming coefficient
whenever its constant term on the embedded tail has the two indicial waves. -/
private theorem actual_l2_cusp_incoming_coefficient_zero
    (w : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ)) (Y : ℝ) (hY : 0<Y)
    (s : ℂ) (hs : 1/2 < s.re) (A B : ℂ) (hwc : Continuous w)
    (hLp : MemLp w 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hMode : ∀ r : ℝ, 0 < r →
      actualRadialCoefficient (actualLogCuspPullback Γ w P Y hY) 0 r =
        A*Complex.exp (s*(r : ℂ)) + B*Complex.exp ((1-s)*(r : ℂ))) : A = 0 := by
  let Cusp := actualLogCuspPullback Γ w P Y hY
  have hwP : Continuous Cusp := continuous_log_cusp_pullback Γ hwc P Y hY
  have hMass := actual_log_cusp_square_mass_of_continuous Γ w hwc hLp P Y hY hInj
  let v (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient Cusp 0 r
  have hv : Continuous v := by
    exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).smul
      (continuous_actualCoefficientIntegral Cusp hwP 0)
  have hMassCoeff (r : ℝ) : ‖v r‖^2 ≤ (Y*Real.exp r)⁻¹ * ∫ t in Ico (0:ℝ) 1, ‖Cusp (r,t)‖^2 := by
    have hSum := (actualCircleCoefficients_parseval (fun t => Cusp (r,t))
      (hwP.comp (continuous_const.prodMk continuous_id))).mul_left ((Y*Real.exp r)⁻¹)
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Ico_eq_integral_Ioc] at hSum
    have hρ : 0 ≤ cuspModeWeight Y r := by unfold cuspModeWeight; positivity
    have hS : HasSum (fun m : ℤ => ‖cuspModeWeight Y r • actualRadialCoefficient Cusp m r‖^2)
        ((Y*Real.exp r)⁻¹ * ∫ t in Ico (0:ℝ) 1, ‖Cusp (r,t)‖^2) := by
      simpa only [norm_smul,Real.norm_of_nonneg hρ,mul_pow,cusp_mode_weight_sq Y hY r,
        actualRadialCoefficient] using hSum
    rw [←hS.tsum_eq]
    exact hS.summable.le_tsum 0 (fun m _ => sq_nonneg _)
  have hvLp : IntegrableOn (fun r => ‖v r‖^2) (Ioi 0) :=
    hMass.1.mono' (hv.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hMassCoeff r)
  let c : ℂ := (Real.sqrt (1/Y) : ℝ)
  have hV (r : ℝ) (hr : 0<r) : v r =
      (c*A)*Complex.exp ((s-1/2)*(r : ℂ)) + (c*B)*Complex.exp ((1/2-s)*(r : ℂ)) := by
    have hW : (cuspModeWeight Y r : ℂ) = c*Complex.exp (-(1/2:ℂ)*(r : ℂ)) := by
      unfold cuspModeWeight c
      rw [Complex.ofReal_mul,Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have hE₁ : Complex.exp ((s-1/2)*(r : ℂ)) =
        Complex.exp (-(1/2:ℂ)*(r : ℂ))*Complex.exp (s*(r : ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      ring
    have hE₂ : Complex.exp ((1/2-s)*(r : ℂ)) =
        Complex.exp (-(1/2:ℂ)*(r : ℂ))*Complex.exp ((1-s)*(r : ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      ring
    change cuspModeWeight Y r • actualRadialCoefficient Cusp 0 r = _
    rw [hMode r hr,Complex.real_smul,hW,hE₁,hE₂]
    ring
  have hInt' : IntegrableOn (fun r : ℝ => ‖(c*A)*Complex.exp ((s-1/2)*(r : ℂ)) +
      (c*B)*Complex.exp ((1/2-s)*(r : ℂ))‖^2) (Ioi 0) := by
    apply hvLp.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [hV r hr]
  have hZ := complex_conjugated_incoming_coefficient_zero s (c*A) (c*B) hs hInt'
  have hcZ : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr hY)).ne'
  exact (mul_eq_zero.mp hZ).resolve_left hcZ

/-- The smooth wave with an actual L² remainder after subtracting the
incoming cutoff has exactly the prescribed incoming coefficient in each
original embedded cusp. -/
theorem actual_normalized_incoming_constant_mode
    (u : ActualPDE.Surface Γ → ℂ) (i j : Fin C.count) (s : ℂ) (hs : 1/2 < s.re)
    {T Y : ℝ} (hT : C.height j < T) (hY : 0<Y) (hI : C.height i < Y) (hYT : T+1 ≤ Y)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      s*(1-s)*u (OrbitSurface.projection Γ z))
    (hLp : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y)) :
    ∃ B : ℂ, ∀ r : ℝ, actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
      (if i = j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) + B*Complex.exp ((1-s)*(r : ℂ)) := by
  let b := originalIncomingCuspWave Γ C j s T
  let w := u-b
  let P := C.scaling i
  let Cusp (v : ActualPDE.Surface Γ → ℂ) := actualLogCuspPullback Γ v P Y hY
  let D := if i = j then (Y : ℂ)^s else 0
  have hB := original_incoming_cusp_wave_smooth Γ C j s hT
  have hc (v : ActualPDE.Surface Γ → ℂ)
      (hv : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet) :
      Continuous v := continuous_of_zeroExtendedLift_continuousOn Γ hv.continuousOn
  have huc := hc u hu
  have hbc := hc b hB
  have hwc : Continuous w := huc.sub hbc
  have hCommon (r : ℝ) : actualRadialCoefficient (Cusp w) 0 r =
      actualRadialCoefficient (Cusp u) 0 r - actualRadialCoefficient (Cusp b) 0 r := by
    simp only [actualZeroMode_eq_interval]
    have h₁ : Continuous (fun t : ℝ => Cusp u (r,t)) :=
      (continuous_log_cusp_pullback Γ huc P Y hY).comp (continuous_const.prodMk continuous_id)
    have h₂ : Continuous (fun t : ℝ => Cusp b (r,t)) :=
      (continuous_log_cusp_pullback Γ hbc P Y hY).comp (continuous_const.prodMk continuous_id)
    change (∫ t in (0:ℝ)..1, Cusp u (r,t)-Cusp b (r,t)) = _
    exact intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  obtain ⟨A,B,hMode⟩ := actual_complex_cusp_constant_mode_two_waves Γ C u i Y hY s
    (fun he => (not_lt_of_ge (by rw [he]; norm_num)) hs) (hu.of_le (by simp)) hPDE
  have hA : A-D = 0 := actual_l2_cusp_incoming_coefficient_zero Γ w P Y hY s hs
    (A-D) B hwc hLp hInj (fun r hr => by
      rw [hCommon,hMode r,original_cutoff_deep_zero_mode Γ C i j s hT hY hI hYT r hr.le]
      ring)
  exact ⟨B,fun r => by rw [hMode,sub_eq_zero.mp hA]⟩

/-- A square-integrable original forced wave has only its outgoing zeroth
mode in an embedded cusp above the support of its forcing. -/
theorem actual_l2_cusp_outgoing_of_homogeneous_tail
    (u : ActualPDE.Surface Γ → ℂ) (i : Fin C.count) (s : ℂ) (hs : 1/2 < s.re)
    (Y : ℝ) (hY : 0<Y)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      let z := C.scaling i • logarithmicCuspPoint Y hY (r,t)
      ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (hLp : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y)) :
    ∃ B : ℂ, ∀ r : ℝ, 0 < r →
      actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        B*Complex.exp ((1-s)*(r : ℂ)) := by
  let f := actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0
  obtain ⟨hf,hf',hEq⟩ := actual_complex_log_cusp_fourier_equation_on Γ C u i Y hY
    (s*(1-s)) hu (Ioi 0) hPDE 0
  have hS : s ≠ 1/2 := by
    intro he
    rw [he] at hs
    norm_num at hs
  obtain ⟨A,B,hMode⟩ := complex_two_wave_constant_mode_on s hS f (Ioi 0)
    isOpen_Ioi isPreconnected_Ioi hf hf' (fun r hr => by
      simpa only [Int.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul,
        Complex.ofReal_zero,zero_sub,smul_eq_mul] using hEq r hr)
  have hA := actual_l2_cusp_incoming_coefficient_zero Γ u (C.scaling i) Y hY s hs A B
    (continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn) hLp hInj hMode
  refine ⟨B,fun r hr => ?_⟩
  simpa only [f,hA,zero_mul,zero_add] using hMode r hr

#print axioms actual_normalized_incoming_constant_mode

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
