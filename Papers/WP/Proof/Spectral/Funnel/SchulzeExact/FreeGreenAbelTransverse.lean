import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelDistanceProfile
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Change variables in the exact original Abel profile to the transverse
square-root distance. The derivative of the change cancels the singular
Abel square root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- Physical distance at transverse coordinate x. -/
def greenAbelTransverseDistance (r x : ℝ) : ℝ :=
  Real.arcosh (Real.cosh r + x ^ 2)

theorem continuous_greenAbelTransverseDistance :
    Continuous (fun p : ℝ × ℝ => greenAbelTransverseDistance p.1 p.2) := by
  have hC : Continuous (fun p : ℝ × ℝ => Real.cosh p.1 + p.2 ^ 2) := by fun_prop
  apply continuousOn_univ.mp
  exact Real.continuousOn_arcosh.comp hC.continuousOn
    (fun p _ => (Real.one_le_cosh p.1).trans (le_add_of_nonneg_right (sq_nonneg p.2)))

/-- The real initial Green integrand in transverse coordinates. -/
def greenAbelTransverseIntegrand (s r x : ℝ) : ℝ :=
  let u := greenAbelTransverseDistance r x
  2 * Real.exp (-(s - 1 / 2) * u) / Real.sinh u

theorem greenAbelTransverseDistance_cosh (r x : ℝ) :
    Real.cosh (greenAbelTransverseDistance r x) = Real.cosh r + x ^ 2 :=
  Real.cosh_arcosh ((Real.one_le_cosh r).trans (le_add_of_nonneg_right (sq_nonneg x)))

theorem greenAbelTransverseDistance_pos (r x : ℝ) (hx : 0 < x) :
    0 < greenAbelTransverseDistance r x :=
  Real.arcosh_pos (show 1 < Real.cosh r + x ^ 2 by linarith [Real.one_le_cosh r,sq_pos_of_pos hx])

theorem sq_le_sinh_greenAbelTransverseDistance (r x : ℝ) (hx : 0 < x) :
    x ^ 2 ≤ Real.sinh (greenAbelTransverseDistance r x) := by
  let u := greenAbelTransverseDistance r x
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (greenAbelTransverseDistance_pos r x hx).le)
  rw [← Real.cosh_sub_sinh,greenAbelTransverseDistance_cosh] at h
  linarith [Real.one_le_cosh r]

private theorem green_abel_transverse_image (r : ℝ) (hr : 0 ≤ r) :
    (fun u : ℝ => Real.sqrt (Real.cosh u - Real.cosh r)) '' Ioi r = Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact Real.sqrt_pos.mpr (sub_pos.mpr (Real.cosh_strictMonoOn hr (hr.trans hu.le) hu))
  · intro hx
    have hxp : (0 : ℝ) < x := hx
    let u := greenAbelTransverseDistance r x
    have hu' := greenAbelTransverseDistance_pos r x hx
    have hu : r < u := (Real.cosh_strictMonoOn.lt_iff_lt hr hu'.le).mp (by
      rw [greenAbelTransverseDistance_cosh]
      exact lt_add_of_pos_right _ (sq_pos_of_pos hxp))
    refine ⟨u,hu,?_⟩
    change Real.sqrt (Real.cosh (greenAbelTransverseDistance r x) - Real.cosh r) = x
    rw [greenAbelTransverseDistance_cosh,add_sub_cancel_left,Real.sqrt_sq hxp.le]

/-- The exact physical-distance Abel Green profile equals the exact
transverse integral at every positive radius on the original initial ray. -/
theorem free_hyperbolic_green_profile_abel_transverse (s r : ℝ) (hs : 1 < s) (hr : 0 < r) :
    freeHyperbolicGreenProfile (s : ℂ) r =
      ((((2 * Real.pi * Real.sqrt 2)⁻¹ *
        ∫ x in Ioi (0 : ℝ), greenAbelTransverseIntegrand s r x) : ℝ) : ℂ) := by
  let Y (u : ℝ) := Real.sqrt (Real.cosh u - Real.cosh r)
  let d (u : ℝ) := Real.sinh u / (2 * Y u)
  have hPos (u : ℝ) (hu : u ∈ Ioi r) : 0 < Y u :=
    Real.sqrt_pos.mpr (sub_pos.mpr (Real.cosh_strictMonoOn hr.le (hr.trans hu).le hu))
  have hDiff (u : ℝ) (hu : u ∈ Ioi r) : HasDerivAt Y (d u) u := by
    exact ((Real.hasDerivAt_cosh u).sub_const _).sqrt
      (sub_ne_zero.mpr (Real.cosh_strictMonoOn hr.le (hr.trans hu).le hu).ne')
  have hInj : InjOn Y (Ioi r) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    apply Real.sqrt_lt_sqrt
    · exact sub_nonneg.mpr (Real.cosh_strictMonoOn hr.le (hr.trans hx).le hx).le
    · exact sub_lt_sub_right (Real.cosh_strictMonoOn (hr.trans hx).le (hr.trans hy).le hxy) _
  have hInt := integral_image_eq_integral_abs_deriv_smul (f := Y) (f' := d)
    measurableSet_Ioi (fun u hu => (hDiff u hu).hasDerivWithinAt) hInj
      (greenAbelTransverseIntegrand s r)
  rw [show Y '' Ioi r = Ioi (0 : ℝ) from green_abel_transverse_image r hr.le] at hInt
  have hEq : (∫ x in Ioi (0 : ℝ), greenAbelTransverseIntegrand s r x) =
      ∫ u in Ioi r, greenAbelDistanceIntegrand s r u := by
    rw [hInt]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hSinh := Real.sinh_pos_iff.mpr (hr.trans hu)
    have hD : 0 ≤ d u := (div_pos hSinh (mul_pos (by norm_num) (hPos u hu))).le
    have hBack : greenAbelTransverseDistance r (Y u) = u := by
      unfold greenAbelTransverseDistance
      simp only [Y,Real.sq_sqrt (sub_nonneg.mpr
        (Real.cosh_strictMonoOn hr.le (hr.trans hu).le hu).le),add_sub_cancel]
      exact Real.arcosh_cosh (hr.trans hu).le
    change |d u| • greenAbelTransverseIntegrand s r (Y u) = _
    rw [abs_of_nonneg hD,smul_eq_mul]
    unfold greenAbelTransverseIntegrand greenAbelDistanceIntegrand
    rw [hBack]
    change (Real.sinh u / (2 * Y u)) * (2 * Real.exp (-(s - 1 / 2) * u) / Real.sinh u) =
      Real.exp (-(s - 1 / 2) * u) / Y u
    field_simp [hSinh.ne',(hPos u hu).ne']
  rw [hEq]
  exact free_hyperbolic_green_profile_abel_distance s r hs hr

end WP.V5.Spectral.SchulzeExact
