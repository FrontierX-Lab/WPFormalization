import Papers.WP.Proof.Local.AngularCyclicMajorant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Integrate a cyclic reciprocal bound in the open angular triangle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


def angularOuterBound (B x : ℝ) :=
  B + B * (Real.log Real.pi - Real.log x) + B * (Real.log Real.pi - Real.log x)

theorem angularOuterBound_integrable (B : ℝ) :
    IntervalIntegrable (angularOuterBound B) volume 0 Real.pi := by
  have h : IntervalIntegrable (fun x => B * (Real.log Real.pi - Real.log x))
      volume 0 Real.pi :=
    ((intervalIntegrable_const (c := Real.log Real.pi)).sub
      intervalIntegral.intervalIntegrable_log').const_mul B
  exact (intervalIntegrable_const.add h).add h

theorem angleMajorant_slice (B : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    IntervalIntegrable (angleMajorant B x) volume 0 (Real.pi-x) ∧
    (∫ y in 0..Real.pi-x, angleMajorant B x y) = angularOuterBound B x := by
  have h₀ : 0 ≤ Real.pi-x := sub_nonneg.mpr hx'.le
  have h₁ : IntervalIntegrable (fun y => B * (Real.pi-y)⁻¹) volume 0 (Real.pi-x) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h₀
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ ?_)
    intro y hy
    exact (sub_pos.mpr (show y < Real.pi by linarith [hy.2])).ne'
  have h₂ : IntervalIntegrable (fun y => B * (x+y)⁻¹) volume 0 (Real.pi-x) := by
    apply ContinuousOn.intervalIntegrable_of_Icc h₀
    refine continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ ?_)
    intro y hy
    exact (add_pos_of_pos_of_nonneg hx hy.1).ne'
  have h₃ : IntervalIntegrable (fun _ => B * (Real.pi-x)⁻¹) volume 0 (Real.pi-x) :=
    intervalIntegrable_const
  have h₄ : (Real.pi-x) * (B * (Real.pi-x)⁻¹) = B := by
    rw [mul_left_comm, mul_inv_cancel₀ (sub_pos.mpr hx').ne', mul_one]
  simp only [angleMajorant, div_eq_mul_inv]
  refine ⟨(h₃.add h₁).add h₂, ?_⟩
  rw [intervalIntegral.integral_add (h₃.add h₁) h₂, intervalIntegral.integral_add h₃ h₁,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, h₄,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z : ℝ => z⁻¹) Real.pi,
    intervalIntegral.integral_comp_add_left (fun z : ℝ => z⁻¹) x, sub_sub_cancel, sub_zero,
    add_zero, add_sub_cancel, integral_inv_of_pos hx Real.pi_pos,
    Real.log_div Real.pi_pos.ne' hx.ne']
  rfl

end WP.V5.Brownian.StationaryAnalytic
