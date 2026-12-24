import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCirclePeriodAnalytic
import Papers.WP.Proof.Analysis.Painleve.CCH.NativePicardFuchsExact

/-! The original fixed-fiber exact form is integrated on the actual closed
circle lift. Its primitive, derivative, integrability and coincident endpoint
values are all proved; no contour identity or period equation is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma circleVelocity_ne_zero (z : ℂ) : circleVelocity z ≠ 0 := by
  unfold circleVelocity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (circlePhase_ne_zero z)

/-- The actual time tangent of the cubic lift; gamma' includes the full 2pi phase. -/
lemma circleLiftRoot_time_tangent {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    2 * circleLiftRoot s (t : ℂ) * deriv (circleLiftRoot s) (t : ℂ) =
      ((circleCoordinate (t : ℂ)) ^ 2 + 2 * circleCoordinate (t : ℂ)) *
        circleVelocity (t : ℂ) := by
  have hR := circleLiftRoot_real_hasDerivAt hs t
  have hF := ((nativeCubic_hasDerivAt (circleCoordinate (t : ℂ)) s).comp (t : ℂ)
    (circleCoordinate_hasDerivAt (t : ℂ))).comp_ofReal
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    (hR.pow 2).unique (hF.congr_of_eventuallyEq
      (Eventually.of_forall (fun x : ℝ => circleLiftRoot_square s x)))

def circlePFPrimitive (s : ℂ) (t : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (circleCoordinate (t : ℂ)) s / circleLiftRoot s (t : ℂ)

lemma circlePFPrimitive_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (circlePFPrimitive s)
      ((1 / circleLiftRoot s (t : ℂ) ^ 3 - nativeRho s * circleLiftRoot s (t : ℂ)) *
        circleVelocity (t : ℂ)) t := by
  let u := circleCoordinate (t : ℂ)
  let r := circleLiftRoot s (t : ℂ)
  let v := deriv (circleLiftRoot s) (t : ℂ)
  let g := circleVelocity (t : ℂ)
  have hr : r ≠ 0 := circleLiftRoot_real_ne_zero hs t
  have hg : g ≠ 0 := circleVelocity_ne_zero (t : ℂ)
  have ht : 2 * r * v = (u ^ 2 + 2 * u) * g := circleLiftRoot_time_tangent hs t
  have hu : 2 * r * (v / g) = u ^ 2 + 2 * u := by
    field_simp [hg]
    linear_combination ht
  have hb := (nativeWeierstrass_elliptic_iff s).mp (circleParameter_elliptic hs)
  have htan := nativePF_tangent_identity u s r (v / g) hb.1 hb.2 hr
    (circleLiftRoot_square s t) hu
  have hP := ((nativePFPolynomial_hasDerivAt u s).comp (t : ℂ)
    (circleCoordinate_hasDerivAt (t : ℂ))).comp_ofReal
  have hh := (hP.const_mul (nativeRho s)).div (circleLiftRoot_real_hasDerivAt hs t) hr
  have hcoef : (nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2 =
        (1 / r ^ 3 - nativeRho s * r) * g := by
    calc
      _ = (nativeRho s * (nativePFPolynomialU u s * r -
          nativePFPolynomial u s * (v / g)) / r ^ 2) * g := by
        field_simp [hg, hr]
      _ = _ := by rw [htan]
  change HasDerivAt (circlePFPrimitive s)
    ((nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2) t at hh
  rwa [hcoef] at hh

lemma circlePFPrimitive_closed (s : ℂ) : circlePFPrimitive s 1 = circlePFPrimitive s 0 := by
  unfold circlePFPrimitive
  norm_num only [Complex.ofReal_one, Complex.ofReal_zero]
  rw [circleCoordinate_one, circleCoordinate_zero,
    show circleLiftRoot s 1 = circleLiftRoot s 0 by
      simpa only [zero_add] using circleLiftRoot_periodic s 0]

/-- The actual closed-lift integral of the exact form vanishes by FTC. -/
theorem circlePFPrimitive_integral_zero {s : ℂ} (hs : s ∈ circleParameterDomain) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / circleLiftRoot s (t : ℂ) ^ 3 - nativeRho s * circleLiftRoot s (t : ℂ)) *
        circleVelocity (t : ℂ)) = 0 := by
  have hc : Continuous (fun t : ℝ =>
      (1 / circleLiftRoot s (t : ℂ) ^ 3 - nativeRho s * circleLiftRoot s (t : ℂ)) *
        circleVelocity (t : ℂ)) :=
    ((continuous_const.div ((circleLiftRoot_real_continuous hs).pow 3)
      (fun t => pow_ne_zero 3 (circleLiftRoot_real_ne_zero hs t))).sub
        (continuous_const.mul (circleLiftRoot_real_continuous hs))).mul
          circleVelocity_real_continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ht => circlePFPrimitive_hasDerivAt hs t) (hc.intervalIntegrable 0 1)
  rwa [circlePFPrimitive_closed, sub_self] at he

/-- Original algebraic exact-form relation, now for these actual circle periods. -/
theorem nativeCircleCubicReciprocalPeriod_eq {s : ℂ} (hs : s ∈ circleParameterDomain) :
    nativeCircleCubicReciprocalPeriod s = nativeRho s * nativeCirclePeriod s := by
  have he := circlePFPrimitive_integral_zero hs
  have hfun : (fun t : ℝ =>
      (1 / circleLiftRoot s (t : ℂ) ^ 3 - nativeRho s * circleLiftRoot s (t : ℂ)) *
        circleVelocity (t : ℂ)) =
      (fun t : ℝ => circleVelocity (t : ℂ) / circleLiftRoot s (t : ℂ) ^ 3 -
        nativeRho s * (circleLiftRoot s (t : ℂ) * circleVelocity (t : ℂ))) := by
    funext t
    ring
  rw [hfun, intervalIntegral.integral_sub (nativeCircleCubicReciprocalPeriod_integrable hs)
    ((nativeCirclePeriod_integrable hs).const_mul (nativeRho s)),
    intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp he

end WP.Analysis.PainleveNativeCircle
