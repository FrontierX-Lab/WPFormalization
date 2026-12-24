import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderTelescope

/-! Transfer the positive moment derivatives onto the polynomial density. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open Physical Physical.Weak Physical.Boundary WP.V5.GenuineChildCut
namespace Drop
namespace MeasuredCut

theorem order_interval {s : ℝ} (hs : 0 < s) (r : ℕ) (p : ℝ → ℝ) :
    (∫ x in s / 2..3 * s, iteratedDeriv (r+1) (rise s) x * p x) =
      ∫ x, iteratedDeriv (r+1) (rise s) x * p x := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have hmem : x ∈ Set.Ioo (s / 2) (3 * s) := by
    by_contra hn
    exact left_ne_zero_of_mul hx (order_rise_off hs hn r)
  exact ⟨hmem.1,hmem.2.le⟩

theorem order_parts {s : ℝ} (hs : 0 < s) (r : ℕ) {p q : ℝ → ℝ}
    (h : ∀ x, HasDerivAt p (q x) x) (hc : Continuous q) :
    (∫ x, iteratedDeriv (r+1+1) (rise s) x * p x) =
      -(∫ x, iteratedDeriv (r+1) (rise s) x * q x) := by
  have hd := order_rise_smooth s (r+1)
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := s / 2) (b := 3 * s) (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => h x) ((hd.continuous_deriv le_rfl).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)
  have hl := order_rise_off (x := s/2) hs (by simp) r
  have hr := order_rise_off (x := 3*s) hs (by simp) r
  rw [← iteratedDeriv_succ,hl,hr,order_interval hs,order_interval hs] at e
  linarith only [e]

theorem order_parts_step {s : ℝ} (hs : 0 < s) (r j : ℕ) :
    (∫ x, iteratedDeriv (r+1+1) (rise s) x * baseWeight (j+1) x) =
      -((j : ℝ)+2) * ∫ x, iteratedDeriv (r+1) (rise s) x * baseWeight j x := by
  have h (x : ℝ) : HasDerivAt (baseWeight (j+1)) (((j : ℝ)+2) * baseWeight j x) x := by
    unfold baseWeight
    convert (((hasDerivAt_id' x).pow (j+1)).const_mul (((j+1 : ℕ) : ℝ)+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    ring
  rw [order_parts hs r h (continuous_const.mul (base_continuous j)),neg_mul]
  simp_rw [mul_left_comm _ ((j : ℝ)+2)]
  rw [integral_const_mul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
