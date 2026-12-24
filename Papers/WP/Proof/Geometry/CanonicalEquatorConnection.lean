import Papers.WP.Proof.Geometry.CanonicalConnectionTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual equator, its reciprocal orientation, and the genuine connection
integrals. No Stokes or Chern comparison is assumed here. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open MeasureTheory intervalIntegral

def connectionEquator (t : ℝ) : ℂ := (Circle.exp (2 * Real.pi * t) : ℂ)

def connectionEquatorVelocity (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) * Complex.I * connectionEquator t

@[simp] theorem connectionEquator_zero : connectionEquator 0 = 1 := by
  simp [connectionEquator]

@[simp] theorem connectionEquator_one : connectionEquator 1 = 1 := by
  simp [connectionEquator]

theorem connectionEquator_ne_zero (t : ℝ) : connectionEquator t ≠ 0 :=
  (Circle.exp (2 * Real.pi * t)).coe_ne_zero

theorem connectionEquator_norm (t : ℝ) : ‖connectionEquator t‖ = 1 :=
  (Circle.exp (2 * Real.pi * t)).norm_coe

theorem connectionEquator_hasDerivAt (t : ℝ) :
    HasDerivAt connectionEquator (connectionEquatorVelocity t) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (2 * Real.pi : ℂ)).mul_const Complex.I
  convert! h.cexp using 1
  · funext s
    simp [connectionEquator,Circle.coe_exp,mul_comm]
  · simp [connectionEquator,connectionEquatorVelocity,Circle.coe_exp,mul_comm,mul_left_comm]

theorem connectionEquator_deriv (t : ℝ) : deriv connectionEquator t = connectionEquatorVelocity t :=
  (connectionEquator_hasDerivAt t).deriv

theorem connectionEquator_continuous : Continuous connectionEquator :=
  continuous_iff_continuousAt.mpr (fun t => (connectionEquator_hasDerivAt t).continuousAt)

theorem connectionEquatorVelocity_continuous : Continuous connectionEquatorVelocity :=
  continuous_const.mul connectionEquator_continuous

theorem connectionEquator_inverse_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => (connectionEquator s)⁻¹)
      (-connectionEquatorVelocity t / (connectionEquator t)^2) t := by
  convert! (connectionEquator_hasDerivAt t).inv (connectionEquator_ne_zero t) using 1

theorem connectionEquator_reverse (t : ℝ) : connectionEquator (1 - t) = (connectionEquator t)⁻¹ := by
  unfold connectionEquator
  rw [mul_sub,mul_one,Circle.exp_sub,Circle.exp_two_pi]
  simp

theorem connectionEquatorVelocity_reverse (t : ℝ) :
    -connectionEquatorVelocity t / (connectionEquator t)^2 =
      -connectionEquatorVelocity (1 - t) := by
  simp only [connectionEquatorVelocity,connectionEquator_reverse]
  field_simp [connectionEquator_ne_zero t]

theorem connectionEquator_logarithmic_velocity (t : ℝ) :
    connectionEquatorVelocity t / connectionEquator t = (2 * Real.pi : ℂ) * Complex.I := by
  exact mul_div_cancel_right₀ _ (connectionEquator_ne_zero t)

/-- The same true chart forms on the actual equator, with the reciprocal curve's
actual derivative; the minus sign is fixed by the actual frame transition c=z. -/
theorem connection_equator_gauge (D : Connection) (hD : ComplexCompatible D) (t : ℝ) :
    connectionChartLinear D false (connectionEquator t) (connectionEquatorVelocity t) -
      connectionChartLinear D true (connectionEquator t)⁻¹
        (-connectionEquatorVelocity t / (connectionEquator t)^2) =
      -connectionEquatorVelocity t / connectionEquator t := by
  have h := connectionChartLinear_inverse_gauge D hD
    (connectionEquator t) (connectionEquatorVelocity t) (connectionEquator_ne_zero t)
  linear_combination -h

theorem connection_equator_gauge_constant (D : Connection) (hD : ComplexCompatible D) (t : ℝ) :
    connectionChartLinear D false (connectionEquator t) (connectionEquatorVelocity t) -
      connectionChartLinear D true (connectionEquator t)⁻¹
        (-connectionEquatorVelocity t / (connectionEquator t)^2) =
      -((2 * Real.pi : ℂ) * Complex.I) := by
  rw [connection_equator_gauge D hD,neg_div,connectionEquator_logarithmic_velocity]

/-- Reversing the actual reciprocal equator reverses the integral of every
real-linear one-form. No regularity or Stokes premise is needed for this identity. -/
theorem equator_inverse_integral (A : ℂ → ℂ →L[ℝ] ℂ) :
    (∫ t in (0 : ℝ)..1, A (connectionEquator t)⁻¹
      (-connectionEquatorVelocity t / (connectionEquator t)^2)) =
      -(∫ t in (0 : ℝ)..1, A (connectionEquator t) (connectionEquatorVelocity t)) := by
  have h : (fun t => A (connectionEquator t)⁻¹
      (-connectionEquatorVelocity t / (connectionEquator t)^2)) =
      fun t => -(A (connectionEquator (1 - t)) (connectionEquatorVelocity (1 - t))) := by
    funext t
    rw [connectionEquatorVelocity_reverse,← connectionEquator_reverse,map_neg]
  rw [h,intervalIntegral.integral_neg]
  congr 1
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left
      (fun t => A (connectionEquator t) (connectionEquatorVelocity t)) (a := 0) (b := 1) 1)

theorem connection_equator_intervalIntegrable (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) (a b : ℝ) :
    IntervalIntegrable (fun t => connectionChartLinear D i (connectionEquator t)
      (connectionEquatorVelocity t)) volume a b :=
  (((connectionChartLinear_smooth D i).continuous.comp connectionEquator_continuous).clm_apply
    connectionEquatorVelocity_continuous).intervalIntegrable a b

theorem connection_equator_inverse_intervalIntegrable (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) (a b : ℝ) :
    IntervalIntegrable (fun t => connectionChartLinear D i (connectionEquator t)⁻¹
      (-connectionEquatorVelocity t / (connectionEquator t)^2)) volume a b := by
  have h : (fun t => connectionChartLinear D i (connectionEquator t)⁻¹
      (-connectionEquatorVelocity t / (connectionEquator t)^2)) =
      fun t => -(connectionChartLinear D i (connectionEquator (1 - t))
        (connectionEquatorVelocity (1 - t))) := by
    funext t
    rw [connectionEquatorVelocity_reverse,← connectionEquator_reverse,map_neg]
  rw [h]
  exact (((((connectionChartLinear_smooth D i).continuous.comp connectionEquator_continuous).clm_apply
    connectionEquatorVelocity_continuous).comp (continuous_const.sub continuous_id)).neg).intervalIntegrable a b

theorem connection_equator_integral_difference (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    (∫ t in (0 : ℝ)..1, connectionChartLinear D false (connectionEquator t) (connectionEquatorVelocity t)) -
      (∫ t in (0 : ℝ)..1, connectionChartLinear D true (connectionEquator t)⁻¹
        (-connectionEquatorVelocity t / (connectionEquator t)^2)) =
      -((2 * Real.pi : ℂ) * Complex.I) := by
  rw [← intervalIntegral.integral_sub (connection_equator_intervalIntegrable D false 0 1)
    (connection_equator_inverse_intervalIntegrable D true 0 1)]
  simp only [connection_equator_gauge_constant D hD,intervalIntegral.integral_const,
    sub_zero,one_smul]

theorem connection_equator_integral_sum (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    (∫ t in (0 : ℝ)..1, connectionChartLinear D false (connectionEquator t) (connectionEquatorVelocity t)) +
      (∫ t in (0 : ℝ)..1, connectionChartLinear D true (connectionEquator t) (connectionEquatorVelocity t)) =
      -((2 * Real.pi : ℂ) * Complex.I) := by
  have h := connection_equator_integral_difference D hD
  rw [equator_inverse_integral,sub_neg_eq_add] at h
  exact h

end WP.Geometry.LineConnection
