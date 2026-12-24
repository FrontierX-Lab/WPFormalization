import Papers.WP.Proof.Geometry.ActualFermiCollar.RadialConductance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The source half-collar mass estimate, with a free waist and zero outer trace.
The constant four is proved from integration by parts and a completed square.
-/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def halfCollarMass (ell R : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ r in 0..R, ell * Real.cosh r * u r ^ 2

def halfCollarRadialEnergy (ell R : ℝ) (du : ℝ → ℝ) : ℝ :=
  ∫ r in 0..R, ell * Real.cosh r * du r ^ 2

private theorem halfCollar_square_nonneg (r x y : ℝ) :
    0 ≤ Real.cosh r * x ^ 2 / 4 + Real.sinh r * x * y + Real.cosh r * y ^ 2 := by
  have h := add_nonneg (sq_nonneg (Real.cosh r * x / 2 + Real.sinh r * y))
    (sq_nonneg y)
  have heq : (Real.cosh r * x / 2 + Real.sinh r * y) ^ 2 + y ^ 2 =
      Real.cosh r *
        (Real.cosh r * x ^ 2 / 4 + Real.sinh r * x * y + Real.cosh r * y ^ 2) := by
    nlinarith [show (Real.cosh r ^ 2 - Real.sinh r ^ 2 - 1) * y ^ 2 = 0 by
      rw [Real.cosh_sq_sub_sinh_sq]; ring]
  rw [heq] at h
  exact nonneg_of_mul_nonneg_right h (Real.cosh_pos r)

/-- The original weighted Hardy inequality for a one-dimensional H¹
representative. The sole endpoint condition is its zero outer trace. -/
theorem halfCollar_mass_le_four_energy_of_absolutelyContinuous
    (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R) (u : ℝ → ℝ)
    (hu : AbsolutelyContinuousOnInterval u 0 R) (huR : u R = 0)
    (hdu : IntervalIntegrable (fun r => Real.cosh r * (deriv u r) ^ 2) volume 0 R) :
    halfCollarMass ell R u ≤ 4 * halfCollarRadialEnergy ell R (deriv u) := by
  let m : ℝ → ℝ := fun r => Real.cosh r * u r ^ 2
  let c : ℝ → ℝ := fun r => Real.sinh r * u r * deriv u r
  let e : ℝ → ℝ := fun r => Real.cosh r * (deriv u r) ^ 2
  have hiM : IntervalIntegrable m volume 0 R :=
    (Real.continuous_cosh.continuousOn.mul (hu.continuousOn.pow 2)).intervalIntegrable
  have hiE : IntervalIntegrable e volume 0 R := hdu
  have hiC : IntervalIntegrable c volume 0 R :=
    hu.intervalIntegrable_deriv.continuousOn_mul (Real.continuous_sinh.continuousOn.mul hu.continuousOn)
  have hsin : AbsolutelyContinuousOnInterval Real.sinh 0 R :=
    (Real.contDiff_sinh.contDiffOn : ContDiffOn ℝ 1 Real.sinh (uIcc 0 R)).absolutelyContinuousOnInterval
  have hprod : AbsolutelyContinuousOnInterval (fun r => u r ^ 2 * Real.sinh r) 0 R := by
    simpa only [pow_two] using (hu.fun_mul hu).fun_mul hsin
  have hf : (∫ r in 0..R, deriv (fun t => u t ^ 2 * Real.sinh t) r) =
      ∫ r in 0..R, 2 * c r + m r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hu.ae_differentiableAt] with r hr hr'
    have hd := (((hr (uIoc_subset_uIcc hr')).hasDerivAt).pow 2).mul (Real.hasDerivAt_sinh r)
    change deriv (u ^ 2 * Real.sinh) r = _
    rw [hd.deriv]
    dsimp [c, m]
    ring
  have hftc := hprod.integral_deriv_eq_sub
  rw [hf, huR] at hftc
  norm_num only [zero_pow, Real.sinh_zero, mul_zero, zero_mul, sub_zero] at hftc
  rw [intervalIntegral.integral_add (hiC.const_mul 2) hiM,
    intervalIntegral.integral_const_mul] at hftc
  have hnonneg : 0 ≤ ∫ r in 0..R, m r / 4 + c r + e r := by
    apply intervalIntegral.integral_nonneg hR
    intro r _
    exact halfCollar_square_nonneg r (u r) (deriv u r)
  rw [intervalIntegral.integral_add ((hiM.div_const 4).add hiC) hiE] at hnonneg
  rw [intervalIntegral.integral_add (hiM.div_const 4) hiC,
    intervalIntegral.integral_div] at hnonneg
  have hbase : (∫ r in 0..R, m r) ≤ 4 * ∫ r in 0..R, e r := by linarith
  unfold halfCollarMass halfCollarRadialEnergy
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hs := mul_le_mul_of_nonneg_left hbase hell
  change ell * (∫ r in 0..R, m r) ≤ 4 * (ell * ∫ r in 0..R, e r)
  linarith

/-- No zero condition is imposed at r=0, the actual waist. -/
theorem halfCollar_mass_le_four_energy (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R)
    (u du : ℝ → ℝ) (_huc : Continuous u) (hdc : Continuous du)
    (hdu : ∀ r, HasDerivAt u (du r) r) (huR : u R = 0) :
    halfCollarMass ell R u ≤ 4 * halfCollarRadialEnergy ell R du := by
  have heq : deriv u = du := funext fun r => (hdu r).deriv
  have hcd : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hdu r).differentiableAt, heq.symm ▸ hdc⟩
  rw [← heq]
  exact halfCollar_mass_le_four_energy_of_absolutelyContinuous ell R hell hR u
    hcd.contDiffOn.absolutelyContinuousOnInterval huR
    ((Real.continuous_cosh.mul ((heq.symm ▸ hdc : Continuous (deriv u)).pow 2)).intervalIntegrable 0 R)

end WP.V5.Stage1.FermiCollar
