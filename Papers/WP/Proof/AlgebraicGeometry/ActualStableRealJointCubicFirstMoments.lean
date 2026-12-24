import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstParts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendShell

/-! At the endpoint only the matching monomial survives, with its signed factorial. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open Physical Physical.Weak Physical.Boundary WP.V5.GenuineChildCut
namespace Drop
namespace MeasuredCut

theorem order_moment_limit (r j : ℕ) :
    Tendsto (fun s => ∫ x, iteratedDeriv (r+1) (rise s) x * baseWeight j x)
      (𝓝[>] 0) (𝓝 (if j = r then orderWeight r else 0)) := by
  induction r generalizing j with
  | zero =>
    have hv : baseWeight j 0 = if j = 0 then orderWeight 0 else 0 := by
      cases j <;> simp [baseWeight,orderWeight]
    rw [← hv]
    refine (average_limit (base_continuous j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have h : deriv (rise s) x ≠ 0 := left_ne_zero_of_mul hx
    exact ⟨lt_of_not_ge (fun he => h (rise_first hs he)),
      le_of_not_gt (fun he => h (rise_last hs he.le))⟩
  | succ r ih =>
    cases j with
    | zero =>
      rw [ite_eq_right (Nat.succ_ne_zero _).symm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have h (x : ℝ) : HasDerivAt (baseWeight 0) 0 x := by
        unfold baseWeight
        simpa using hasDerivAt_const x (1 : ℝ)
      rw [order_parts hs r (q := fun _ => 0) h continuous_const]
      simp
    | succ j =>
      have e : (if j+1 = r+1 then orderWeight (r+1) else 0) =
          -((j : ℝ)+2) * (if j = r then orderWeight r else 0) := by
        by_cases h : j = r
        · subst j
          rw [ite_eq_left rfl,ite_eq_left rfl]
          simp only [orderWeight,pow_succ,Nat.factorial_succ,Nat.cast_mul,
            Nat.cast_add,Nat.cast_one]
          ring
        simp [h]
      rw [e]
      refine ((ih j).const_mul _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (order_parts_step hs r j).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
