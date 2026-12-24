import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelDistanceProfile
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicTail

/-! Measurability and positivity of the literal real Green profile. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- The free profile is Borel on the whole physical distance variable. -/
theorem free_hyperbolic_green_profile_measurable (s : ℝ) (hs : 1 < s) :
    Measurable (freeHyperbolicGreenProfile (s : ℂ)) := by
  classical
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let k := (Ioi (0 : ℝ)).piecewise G (fun _ => G 0)
  have hC : ContinuousOn G (Ioi 0) :=
    fun r hr =>
      (free_hyperbolic_green_profile_hasDerivAt s r (zero_lt_one.trans hs) hr
        ).continuousAt.continuousWithinAt
  have hk : Measurable k := hC.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hEven (r : ℝ) : G (-r) = G r := by
    change freeHyperbolicResolventKernel (s : ℂ) (2 * (Real.cosh (-r) - 1)) =
      freeHyperbolicResolventKernel (s : ℂ) (2 * (Real.cosh r - 1))
    rw [Real.cosh_neg]
  have hAbs (r : ℝ) : G |r| = G r := by
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge hr),hEven]
  have hK (r : ℝ) (hr : 0 ≤ r) : k r = G r := by
    rcases hr.eq_or_lt with h | h
    · subst r
      simp [k]
    · simp [k,h]
  have hEq : G = k ∘ fun r : ℝ => |r| := by
    funext r
    change G r = k |r|
    rw [hK _ (abs_nonneg _),hAbs]
  change Measurable G
  rw [hEq]
  exact hk.comp continuous_abs.measurable

/-- On the real negative-resolvent line the actual free Green row has
a nonnegative real value at every strictly positive distance. -/
theorem free_hyperbolic_green_profile_re_nonneg (s r : ℝ) (hs : 1 < s) (hr : 0 < r) :
    0 ≤ (freeHyperbolicGreenProfile (s : ℂ) r).re := by
  rw [free_hyperbolic_green_profile_abel_distance s r hs hr,Complex.ofReal_re]
  apply mul_nonneg (inv_nonneg.mpr (by positivity))
  apply integral_nonneg
  intro u
  exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

end WP.V5.Spectral.SchulzeExact
