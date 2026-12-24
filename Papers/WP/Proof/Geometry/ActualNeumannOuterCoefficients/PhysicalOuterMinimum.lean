import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualRadialCoefficientEnergy
import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.FinitePhysicalExtension

/-! The outer minimum for an arbitrary ORIGINAL physical-radial C1 profile.
No inverse-coordinate representation or assumed conformal profile is needed.
The weighted Riccati square is completed in the literal ell*cosh(r) metric. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem real_physical_outer_mode_minimum (ell a R : ℝ) (hell : 0 < ell)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    modeLogDerivative a (outerStripConformalLength ell R) * u R ^ 2 ≤
      ∫ r in R..R + 1, ell * Real.cosh r * deriv u r ^ 2 +
        (ell * Real.cosh r)⁻¹ * a ^ 2 * u r ^ 2 := by
  let t := outerConformalCoordinate ell R
  let w : ℝ → ℝ := fun r => modeLogDerivative a (t r)
  have hw : Continuous w := (continuous_modeLogDerivative a).comp
    (contDiff_outerConformalCoordinate ell R hell.ne').continuous
  have hc : Continuous u := hu.continuous
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  let d : ℝ → ℝ := fun r =>
    (a ^ 2 - w r ^ 2) * (-(ell * Real.cosh r)⁻¹) * u r ^ 2 +
      w r * (2 * u r * deriv u r)
  have hdc : Continuous d := by
    dsimp only [d]
    exact (((continuous_const.sub (hw.pow 2)).mul
      (continuous_conformal_density ell hell.ne').neg).mul (hc.pow 2)).add
      (hw.mul ((hc.const_mul 2).mul hd))
  have hD (r : ℝ) : HasDerivAt (fun x => w x * u x ^ 2) (d r) r := by
    have hwr := (hasDerivAt_modeLogDerivative a (t r)).comp r
      (hasDerivAt_outerConformalCoordinate ell R r hell.ne')
    change HasDerivAt w ((a ^ 2 - w r ^ 2) * (-(ell * Real.cosh r)⁻¹)) r at hwr
    have hu2 : HasDerivAt (fun x => u x ^ 2) (2 * u r * deriv u r) r := by
      convert (((hu.differentiable (by norm_num)) r).hasDerivAt.pow 2) using 1
      simp only [pow_one, Nat.cast_ofNat, Nat.reduceSub]
    have hm := hwr.mul hu2
    change HasDerivAt (fun x => w x * u x ^ 2) _ r at hm
    exact hm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ uIcc R (R + 1)) => hD r) (hdc.intervalIntegrable R (R + 1))
  have hwzero : w (R + 1) = 0 := by
    simp only [w, t, outerConformalCoordinate, intervalIntegral.integral_same,
      modeLogDerivative, mul_zero, Real.sinh_zero, zero_div]
  rw [hwzero, zero_mul, zero_sub] at hFTC
  have hE : Continuous (fun r => ell * Real.cosh r * deriv u r ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * u r ^ 2) :=
    (((continuous_const.mul Real.continuous_cosh).mul (hd.pow 2)).add
      (((continuous_conformal_density ell hell.ne').mul continuous_const).mul (hc.pow 2)))
  have hpoint (r : ℝ) : -d r ≤ ell * Real.cosh r * deriv u r ^ 2 +
      (ell * Real.cosh r)⁻¹ * a ^ 2 * u r ^ 2 := by
    have hq : 0 < ell * Real.cosh r := mul_pos hell (Real.cosh_pos r)
    have hs : 0 ≤ ((ell * Real.cosh r) * deriv u r + w r * u r) ^ 2 /
        (ell * Real.cosh r) := div_nonneg (sq_nonneg _) hq.le
    have heq : (ell * Real.cosh r * deriv u r ^ 2 +
        (ell * Real.cosh r)⁻¹ * a ^ 2 * u r ^ 2) + d r =
        ((ell * Real.cosh r) * deriv u r + w r * u r) ^ 2 / (ell * Real.cosh r) := by
      dsimp only [d]
      field_simp
      ring
    linarith
  have hm := intervalIntegral.integral_mono_on (μ := volume) (show R ≤ R + 1 by linarith)
    (hdc.neg.intervalIntegrable R (R + 1)) (hE.intervalIntegrable R (R + 1))
    (fun r _ => hpoint r)
  change (∫ r in R..R + 1, -d r) ≤ _ at hm
  rw [intervalIntegral.integral_neg, hFTC, neg_neg] at hm
  exact hm

end WP.V5.Stage1.FermiCollar
