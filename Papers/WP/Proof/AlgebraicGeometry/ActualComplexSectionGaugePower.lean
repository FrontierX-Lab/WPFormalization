import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionAngular

/-! Logarithmic connection corrections for signed orders in a fibre coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


theorem power_gauge {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    complexLineGaugeForm (fun y : ℂ => y ^ m) z =
      (m : ℝ) • complexLineGaugeForm (fun y : ℂ => y) z := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_smul]
    ext v
    simp [complexLineGaugeForm]
  | succ n ih =>
    simp_rw [pow_succ]
    rw [complexLineGaugeForm_mul (fun y : ℂ => y ^ n) (fun y => y)
      (differentiableAt_id.pow n) differentiableAt_id (pow_ne_zero _ hz) hz,ih,
      Nat.cast_succ,add_smul,one_smul]

theorem order_gauge {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    complexLineGaugeForm (fun y : ℂ => y ^ m) z =
      (m : ℝ) • complexLineGaugeForm (fun y : ℂ => y) z := by
  cases m with
  | ofNat n => simpa using power_gauge hz n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [inverse_gauge (s := fun y : ℂ => y ^ (n+1)) (differentiableAt_id.pow _)
      (pow_ne_zero _ hz),power_gauge hz]
    rw [← neg_smul]
    congr 1
    push_cast
    ring

theorem angular_positive {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R < ‖z‖) :
    realChernCoefficient.compContinuousAlternatingMap
      (complexLineGaugeForm (fun w : ℂ => w) z) = localForm R z := by
  have h := angular_gauge hR hz
  rw [inverse_gauge (s := fun w : ℂ => w) differentiableAt_id
    (norm_pos_iff.mp (hR.trans hz))] at h
  let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ ℂ ℂ ℝ (Fin 1)
    realChernCoefficient
  change A (-_) = _ at h
  rw [map_neg] at h
  exact neg_injective h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
