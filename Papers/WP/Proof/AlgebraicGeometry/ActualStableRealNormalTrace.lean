import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPants

/-! Trace recurrence for two generators, including right multiplication by inverses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

theorem tau_inverse_mul (X Y T : SL(2, ℝ)) :
    tau (X * Y⁻¹ * T) = tau Y * tau (X * T) - tau (X * Y * T) := by
  norm_num [tau, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
  ring

theorem tau_inverse (X Y : SL(2, ℝ)) :
    tau (X * Y⁻¹) = tau Y * tau X - tau (X * Y) := by
  simpa only [mul_one] using tau_inverse_mul X Y 1

theorem tau_repeat (X Y T : SL(2, ℝ)) :
    tau (X * Y * Y * T) = tau Y * tau (X * Y * T) - tau (X * T) := by
  have h := tau_inverse_mul (X * Y) Y T
  rw [mul_inv_cancel_right] at h
  linarith only [h]

theorem tau_square (X Y : SL(2, ℝ)) :
    tau (X * Y * Y) = tau Y * tau (X * Y) - tau X := by
  simpa only [mul_one] using tau_repeat X Y 1

theorem tau_swap (A B : SL(2, ℝ)) : tau (B * A) = tau (A * B) := by
  norm_num [tau, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem tau_bab (X A B : SL(2, ℝ)) :
    tau (X * B * A * B) = tau (A * B) * tau (X * B) - (tau A * tau X - tau (X * A)) := by
  have h := tau_inverse_mul X (B * A) B
  rw [mul_inv_rev, ← mul_assoc X, inv_mul_cancel_right, tau_inverse, tau_swap A B,
    ← mul_assoc X B A] at h
  linarith only [h]

theorem tau_ba (X A B : SL(2, ℝ)) :
    tau (X * B * A) = tau A * tau (X * B) + tau B * tau (X * A) +
      (tau (A * B) - tau A * tau B) * tau X - tau (X * A * B) := by
  norm_num [tau, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end WP.Geometry.HyperbolicGaps.Normal
