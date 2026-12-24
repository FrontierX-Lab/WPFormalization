import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelUnitProfile
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicRadial
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The physical-distance Abel integral for the exact free Green kernel. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- The usual positive-distance Abel integrand on the real initial line. -/
def greenAbelDistanceIntegrand (s r u : ℝ) : ℝ :=
  Real.exp (-(s - 1/2) * u) / Real.sqrt (Real.cosh u - Real.cosh r)

private theorem exp_radial_discriminant (r u : ℝ) :
    (1 - Real.exp (r - u)) * (1 - Real.exp (-r) ^ 2 * Real.exp (r - u)) =
      2 * Real.exp (-u) * (Real.cosh u - Real.cosh r) := by
  let a := Real.exp (-r)
  let b := Real.exp (-u)
  have ha : a ≠ 0 := (Real.exp_pos _).ne'
  have hb : b ≠ 0 := (Real.exp_pos _).ne'
  have hY : Real.exp (r - u) = b / a := by
    change Real.exp (r-u) = Real.exp (-u) / Real.exp (-r)
    rw [← Real.exp_sub]
    congr 1
    ring
  have hr : Real.exp r = a⁻¹ := by simp only [a,Real.exp_neg,inv_inv]
  have hu : Real.exp u = b⁻¹ := by simp only [b,Real.exp_neg,inv_inv]
  change (1 - Real.exp (r-u)) * (1 - a^2 * Real.exp (r-u)) =
    2 * b * (Real.cosh u - Real.cosh r)
  rw [Real.cosh_eq,Real.cosh_eq,hr,hu,hY]
  change (1 - b/a) * (1 - a^2 * (b/a)) = 2*b*((b⁻¹+b)/2-(a⁻¹+a)/2)
  field_simp [ha,hb]
  ring

private theorem green_abel_distance_density (s r u : ℝ) (hr : 0 < r) (hu : r < u) :
    Real.exp (-r) ^ s * (Real.exp (r-u) *
      greenAbelUnitIntegrand s (Real.exp (-r)) (Real.exp (r-u))) =
      (Real.sqrt 2)⁻¹ * greenAbelDistanceIntegrand s r u := by
  let a := Real.exp (-r)
  let y := Real.exp (r-u)
  let d := Real.cosh u - Real.cosh r
  have ha : 0 < a := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hd : 0 < d := sub_pos.mpr (Real.cosh_strictMonoOn hr.le (hr.trans hu).le hu)
  have hAy : a * y = Real.exp (-u) := by
    dsimp only [a,y]
    rw [← Real.exp_add]
    congr 1
    ring
  have hYpow : y * y ^ (s-1) = y ^ s := by
    rw [mul_comm,show y ^ (s-1) * y = y ^ (s-1) * y ^ (1:ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hy,sub_add_cancel]
  have hNum : a ^ s * (y * y ^ (s-1)) = Real.exp (-u/2) * Real.exp (-(s-1/2)*u) := by
    rw [hYpow,← Real.mul_rpow ha.le hy.le,hAy,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
    congr 1
    ring
  have hSqrt : Real.sqrt ((1-y) * (1-a^2*y)) = Real.sqrt 2 * Real.exp (-u/2) * Real.sqrt d := by
    rw [show (1-y) * (1-a^2*y) = 2 * Real.exp (-u) * d from exp_radial_discriminant r u,
      Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) * Real.exp (-u)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hHalf : Real.sqrt (Real.exp (-u)) = Real.exp (-u/2) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      ring
    rw [hHalf]
  change a^s * (y * (y ^ (s-1) / Real.sqrt ((1-y)*(1-a^2*y)))) =
    (Real.sqrt 2)⁻¹ * (Real.exp (-(s-1/2)*u) / Real.sqrt d)
  rw [hSqrt,← mul_div_assoc,← mul_div_assoc,hNum]
  field_simp [(Real.exp_pos (-u/2)).ne', (Real.sqrt_pos.mpr hd).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

private theorem exp_shifted_ray_image (r : ℝ) :
    (fun u : ℝ => Real.exp (r-u)) '' Ioi r = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨Real.exp_pos _,by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (sub_neg.mpr (mem_Ioi.mp hu))⟩
  · intro hy
    refine ⟨r - Real.log y, ?_, ?_⟩
    · exact mem_Ioi.mpr (by linarith [Real.log_neg hy.1 hy.2])
    · change Real.exp (r - (r - Real.log y)) = y
      rw [show r - (r - Real.log y) = Real.log y by ring, Real.exp_log hy.1]

/-- The exact free Green profile equals the classical Abel integral over
the physical distances above the base radius, with its full coefficient. -/
theorem free_hyperbolic_green_profile_abel_distance (s r : ℝ) (hs : 1 < s) (hr : 0 < r) :
    freeHyperbolicGreenProfile (s : ℂ) r =
      ((((2 * Real.pi * Real.sqrt 2)⁻¹ *
        ∫ u in Ioi r, greenAbelDistanceIntegrand s r u) : ℝ) : ℂ) := by
  let a := Real.exp (-r)
  let Y (u : ℝ) := Real.exp (r-u)
  let U := greenAbelUnitIntegrand s a
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by
    dsimp [a]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hr)
  have hDiff (u : ℝ) :
      HasDerivAt Y (-(Y u)) u := by
    have h := (Real.hasDerivAt_exp (r-u)).comp u ((hasDerivAt_id u).const_sub r)
    simpa only [Y,Function.comp_def,id_eq,mul_neg,mul_one] using h
  have hInj : InjOn Y (Ioi r) := by
    intro u _ v _ h
    exact (sub_right_inj).mp (Real.exp_injective h)
  have hSub := integral_image_eq_integral_abs_deriv_smul (f := Y) (f' := fun u => -Y u)
    measurableSet_Ioi (fun u _ => (hDiff u).hasDerivWithinAt) hInj U
  rw [show Y '' Ioi r = Ioo 0 1 from exp_shifted_ray_image r] at hSub
  have hI : (∫ y in (0 : ℝ)..1, U y) = ∫ u in Ioi r, Y u * U (Y u) := by
    rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
    have hY (u : ℝ) : 0 ≤ Y u := (Real.exp_pos _).le
    simpa only [abs_neg,abs_of_nonneg (hY _),smul_eq_mul] using hSub
  have hScale :
      a ^ s * (∫ u in Ioi r, Y u * U (Y u)) =
        (Real.sqrt 2)⁻¹ * (∫ u in Ioi r, greenAbelDistanceIntegrand s r u) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact green_abel_distance_density s r u hr hu
  change freeHyperbolicResolventKernel (s : ℂ) (2 * (Real.cosh r - 1)) = _
  rw [← green_abel_displacement_exp_neg,free_hyperbolic_resolvent_kernel_abel_unit s a hs ha ha1]
  congr 1
  change a ^ s / (2 * Real.pi) * (∫ y in (0 : ℝ)..1, U y) = _
  rw [hI]
  calc
    _ = (a ^ s * ∫ u in Ioi r, Y u * U (Y u)) / (2 * Real.pi) := by ring
    _ = _ := by
      rw [hScale]
      field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

end WP.V5.Spectral.SchulzeExact
