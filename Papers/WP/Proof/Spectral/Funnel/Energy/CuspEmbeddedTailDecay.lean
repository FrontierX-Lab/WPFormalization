import Papers.WP.Proof.Spectral.Funnel.Energy.CuspEigenModes
import Math.Analysis.ODE.HalfLineNonpositiveMode

/-! Above the continuous threshold, native eigenfunctions have zero constant
mode and uniform square-mass decay in sufficiently high original cusps. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original constant Fourier mode vanishes at and above one quarter.
The assumption of square integrability is on the original quotient measure. -/
theorem actual_log_cusp_zero_mode_eq_zero
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ) (hβ : 1 / 4 ≤ β) (hu : IsC2EigenSection Γ β u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0 = 0 := by
  let a := actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) 0
  let b := fun r => cuspModeWeight Y r • a r
  obtain ⟨hb, hb', hODE⟩ :=
    actual_log_cusp_conjugated_eigen_mode_c2 Γ u P Y hY γ hFrame β hu 0
  have hODE' (r : ℝ) : deriv (deriv b) r = (1 / 4 - β) • b r := by
    simpa only [a, b, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
      using hODE r
  have hL2 := actual_weighted_cusp_mode_integrable Γ u P Y hY β hu 0 hInj
  have hZero : b = 0 :=
    WP.Analysis.half_line_mode_eq_zero_of_nonpositive (sub_nonpos.mpr hβ) hb hb' hODE' hL2
  funext r
  have hw : 0 < cuspModeWeight Y r := by unfold cuspModeWeight; positivity
  change a r = 0
  apply smul_right_injective ℂ hw.ne'
  change b r = cuspModeWeight Y r • (0 : ℂ)
  rw [smul_zero]
  exact congrFun hZero r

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

/-- Once the actual higher modes have potential bounded below by one, the
squared angular mass decreases by at least `exp (-2 * (s - r))`. -/
theorem actual_log_cusp_high_mode_mass_decay
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ) (hβ : 1 / 4 ≤ β) (hu : IsC2EigenSection Γ β u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hHeight : 1 ≤ 1 / 4 - β + 4 * Real.pi ^ 2 * Y ^ 2)
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    actual_log_cusp_radial_mass Γ u P Y hY s ≤
      Real.exp (-2 * (s - r)) * actual_log_cusp_radial_mass Γ u P Y hY r := by
  let f := actualLogCuspPullback Γ u P Y hY
  let b (m : ℤ) (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient f m r
  have hSums (r : ℝ) := actual_log_cusp_weighted_parseval Γ u P Y hY β hu r
  have hScaled := (hSums r).mul_left (Real.exp (-2 * (s-r)))
  rw [← (hSums s).tsum_eq, ← hScaled.tsum_eq]
  refine (hSums s).summable.tsum_le_tsum (fun m => ?_) hScaled.summable
  change ‖b m s‖ ^ 2 ≤ Real.exp (-2 * (s-r)) * ‖b m r‖ ^ 2
  by_cases hm : m = 0
  · subst m
    have hZero := actual_log_cusp_zero_mode_eq_zero Γ u P Y hY γ hFrame β hβ hu hInj
    simp [b, f, hZero]
  · obtain ⟨hb, hb', hODE⟩ :=
      actual_log_cusp_conjugated_eigen_mode_c2 Γ u P Y hY γ hFrame β hu m
    have hL2 := actual_weighted_cusp_mode_integrable Γ u P Y hY β hu m hInj
    have hh := halfLine_mode_exponential_decay (b m)
      (fun x => 1 / 4 - β + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 * (Y * Real.exp x) ^ 2)
      0 1 zero_lt_one hb hb' (high_cusp_potential_lower Y β hY hHeight m hm)
      (fun x _ => hODE x) hL2 r hr s hrs
    have he : Real.exp (-(1 : ℝ) * (s-r)) ^ 2 = Real.exp (-2 * (s-r)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [mul_pow, he])

/-- The true area mass in a cusp for an eigenvalue at or above one quarter
falls exponentially when the cutoff is raised. -/
theorem actual_cusp_embedded_tail_mass_decay_c2
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y)
    (γ : Γ) (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (β : ℝ) (hβ : 1 / 4 ≤ β) (hu : IsC2EigenSection Γ β u)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
    (hHeight : 1 ≤ 1 / 4 - β + 4 * Real.pi ^ 2 * Y ^ 2) (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Y*Real.exp d)),
      ‖u p‖^2 ∂OrbitSurface.area Γ) ≤ Real.exp (-2*d) *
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
  change (∫ r in Ioi (0:ℝ), N r) ≤ ∫ r in Ioi (0:ℝ), Real.exp (-2*d)*M r
  apply integral_mono_ae hHigh (hLow.const_mul _)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have hDecay := actual_log_cusp_high_mode_mass_decay Γ u P Y hY γ hFrame β hβ hu hInj hHeight
    r (r+d) hr.le (le_add_of_nonneg_right hd)
  rw [add_sub_cancel_left] at hDecay
  change N r ≤ Real.exp (-2*d)*M r
  rwa [hShift]

end WP.V5.Spectral.FunnelModes
