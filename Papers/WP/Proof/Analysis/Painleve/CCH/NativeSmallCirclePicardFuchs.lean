import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallCircleValues
import Papers.WP.Proof.Analysis.Painleve.CCH.NativePicardFuchsExact

/-! The original fixed-fiber exact form is integrated on the actual closed
circle lift. Its primitive, derivative, integrability and coincident endpoint
values are all proved; no contour identity or period equation is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeSmallCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeCircle
open scoped Topology

lemma smallCircleVelocity_ne_zero (z : ℂ) : smallCircleVelocity z ≠ 0 := by
  unfold smallCircleVelocity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (circlePhase_ne_zero z)

/-- The actual time tangent of the cubic lift; gamma' includes the full 2pi phase. -/
lemma smallCircleRoot_time_tangent {s : ℂ} (hs : s ∈ smallCircleDomain) (t : ℝ) :
    2 * smallCircleRoot s (t : ℂ) * deriv (smallCircleRoot s) (t : ℂ) =
      ((circlePhase (t : ℂ)) ^ 2 + 2 * circlePhase (t : ℂ)) *
        smallCircleVelocity (t : ℂ) := by
  have hR := (smallCircleRoot_real_analytic hs t).differentiableAt.hasDerivAt.comp_ofReal
  have hF := ((nativeCubic_hasDerivAt (circlePhase (t : ℂ)) s).comp (t : ℂ)
    (circlePhase_hasDerivAt (t : ℂ))).comp_ofReal
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smallCircleVelocity] using
    (hR.pow 2).unique (hF.congr_of_eventuallyEq
      (Eventually.of_forall (fun x : ℝ => smallCircleRoot_square s x)))

def smallCirclePFPrimitive (s : ℂ) (t : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (circlePhase (t : ℂ)) s / smallCircleRoot s (t : ℂ)

lemma smallCirclePFPrimitive_hasDerivAt {s : ℂ} (hs : s ∈ smallCircleDomain) (hs0 : s ≠ 0) (t : ℝ) :
    HasDerivAt (smallCirclePFPrimitive s)
      ((1 / smallCircleRoot s (t : ℂ) ^ 3 - nativeRho s * smallCircleRoot s (t : ℂ)) *
        smallCircleVelocity (t : ℂ)) t := by
  let u := circlePhase (t : ℂ)
  let r := smallCircleRoot s (t : ℂ)
  let v := deriv (smallCircleRoot s) (t : ℂ)
  let g := smallCircleVelocity (t : ℂ)
  have hr : r ≠ 0 := smallCircleRoot_real_ne_zero hs t
  have hg : g ≠ 0 := smallCircleVelocity_ne_zero (t : ℂ)
  have ht : 2 * r * v = (u ^ 2 + 2 * u) * g := smallCircleRoot_time_tangent hs t
  have hu : 2 * r * (v / g) = u ^ 2 + 2 * u := by
    field_simp [hg]
    linear_combination ht
  have hsbad : s ≠ -4 / 3 := by
    intro he
    change ‖s‖ < 1 / 6 at hs
    rw [he] at hs
    norm_num at hs
  have htan := nativePF_tangent_identity u s r (v / g) hs0 hsbad hr
    (smallCircleRoot_square s t) hu
  have hP := ((nativePFPolynomial_hasDerivAt u s).comp (t : ℂ)
    (circlePhase_hasDerivAt (t : ℂ))).comp_ofReal
  have hh := (hP.const_mul (nativeRho s)).div
    ((smallCircleRoot_real_analytic hs t).differentiableAt.hasDerivAt.comp_ofReal) hr
  have hcoef : (nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2 =
        (1 / r ^ 3 - nativeRho s * r) * g := by
    calc
      _ = (nativeRho s * (nativePFPolynomialU u s * r -
          nativePFPolynomial u s * (v / g)) / r ^ 2) * g := by
        field_simp [hg, hr]
      _ = _ := by rw [htan]
  change HasDerivAt (smallCirclePFPrimitive s)
    ((nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2) t at hh
  rwa [hcoef] at hh

lemma smallCirclePFPrimitive_closed (s : ℂ) :
    smallCirclePFPrimitive s 1 = smallCirclePFPrimitive s 0 := by
  unfold smallCirclePFPrimitive
  norm_num only [Complex.ofReal_one, Complex.ofReal_zero]
  rw [show circlePhase 1 = circlePhase 0 by
      simpa only [zero_add] using circlePhase_periodic 0,
    show smallCircleRoot s 1 = smallCircleRoot s 0 by
      simpa only [zero_add] using smallCircleRoot_periodic s 0]

/-- The actual closed-lift integral of the exact form vanishes by FTC. -/
theorem smallCirclePFPrimitive_integral_zero {s : ℂ} (hs : s ∈ smallCircleDomain)
    (hs0 : s ≠ 0) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / smallCircleRoot s (t : ℂ) ^ 3 - nativeRho s * smallCircleRoot s (t : ℂ)) *
        smallCircleVelocity (t : ℂ)) = 0 := by
  have hc : Continuous (fun t : ℝ =>
      (1 / smallCircleRoot s (t : ℂ) ^ 3 - nativeRho s * smallCircleRoot s (t : ℂ)) *
        smallCircleVelocity (t : ℂ)) :=
    ((continuous_const.div ((smallCircleRoot_real_continuous hs).pow 3)
      (fun t => pow_ne_zero 3 (smallCircleRoot_real_ne_zero hs t))).sub
        (continuous_const.mul (smallCircleRoot_real_continuous hs))).mul
          smallCircleVelocity_real_continuous
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ht => smallCirclePFPrimitive_hasDerivAt hs hs0 t) (hc.intervalIntegrable 0 1)
  rwa [smallCirclePFPrimitive_closed, sub_self] at he

/-- Original algebraic exact-form relation, now for these actual circle periods. -/
theorem nativeSmallCircleCubicReciprocalPeriod_eq {s : ℂ} (hs : s ∈ smallCircleDomain)
    (hs0 : s ≠ 0) :
    nativeSmallCircleCubicReciprocalPeriod s = nativeRho s * nativeSmallCirclePeriod s := by
  have he := smallCirclePFPrimitive_integral_zero hs hs0
  have hfun : (fun t : ℝ =>
      (1 / smallCircleRoot s (t : ℂ) ^ 3 - nativeRho s * smallCircleRoot s (t : ℂ)) *
        smallCircleVelocity (t : ℂ)) =
      (fun t : ℝ => smallCircleVelocity (t : ℂ) / smallCircleRoot s (t : ℂ) ^ 3 -
        nativeRho s * (smallCircleRoot s (t : ℂ) * smallCircleVelocity (t : ℂ))) := by
    funext t
    ring
  rw [hfun, intervalIntegral.integral_sub (nativeSmallCircleCubicReciprocalPeriod_integrable hs)
    ((nativeSmallCirclePeriod_integrable hs).const_mul (nativeRho s)),
    intervalIntegral.integral_const_mul] at he
  exact sub_eq_zero.mp he

/-- The first derivative is a locally proved identity on the whole actual domain. -/
lemma nativeSmallCirclePeriod_deriv {s : ℂ} (hs : s ∈ smallCircleDomain) :
    deriv nativeSmallCirclePeriod s = nativeSmallCircleReciprocalPeriod s / 2 :=
  (nativeSmallCirclePeriod_hasDerivAt hs).deriv

theorem nativeSmallCirclePeriod_second_hasDerivAt {s : ℂ} (hs : s ∈ smallCircleDomain)
    (hs0 : s ≠ 0) :
    HasDerivAt (deriv nativeSmallCirclePeriod)
      (-(nativeRho s / 4) * nativeSmallCirclePeriod s) s := by
  have hh := (nativeSmallCircleReciprocalPeriod_hasDerivAt hs).div_const 2
  have hcoef : (-nativeSmallCircleCubicReciprocalPeriod s / 2) / 2 =
      -(nativeRho s / 4) * nativeSmallCirclePeriod s := by
    rw [nativeSmallCircleCubicReciprocalPeriod_eq hs hs0]
    ring
  rw [hcoef] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [smallCircleDomain_open.mem_nhds hs] with q hq
  exact nativeSmallCirclePeriod_deriv hq

/-- Actual integral data, exact original rho/4 coefficient, with no period/PF premise. -/
theorem nativeSmallCirclePeriod_picard_fuchs {s : ℂ} (hs : s ∈ smallCircleDomain)
    (hs0 : s ≠ 0) :
    deriv (deriv nativeSmallCirclePeriod) s +
      (nativeRho s / 4) * nativeSmallCirclePeriod s = 0 := by
  rw [(nativeSmallCirclePeriod_second_hasDerivAt hs hs0).deriv]
  ring

/-- Original coefficient displayed without a hidden rescaling of rho. -/
theorem nativeSmallCirclePeriod_picard_fuchs_explicit {s : ℂ} (hs : s ∈ smallCircleDomain)
    (hs0 : s ≠ 0) :
    deriv (deriv nativeSmallCirclePeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeSmallCirclePeriod s = 0 := by
  have hc : nativeRho s / 4 = 5 / (12 * s * (3 * s + 4)) := by
    unfold nativeRho
    rw [div_div]
    congr 1
    ring
  simpa only [hc] using nativeSmallCirclePeriod_picard_fuchs hs hs0

end WP.Analysis.PainleveNativeSmallCircle
