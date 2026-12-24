import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnMean

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {A : RealModel d →L[ℝ] RealModel d}
    {b : RealModel d → RealModel d →L[ℝ] ℝ} {x : RealModel d} {U : Set (RealModel d)}
local notation "Cov" => V →L[ℝ] ℝ


theorem moved_add (h : ∀ v, A (A v) = 0) (b : V → Cov) (x v : V) (r t : ℝ) :
    moved A b (linearTurn A r x) t (linearTurn A r v) = moved A b x (t + r) v := by
  simp only [moved, ContinuousLinearMap.comp_apply, turn_sum h]

theorem mean_invariant (h : ∀ v, A (A v) = 0) (hb : Continuous (moved A b x))
    (hp : Function.Periodic (moved A b x) 1) (s : ℝ) (v : V) :
    mean A b (linearTurn A s x) (linearTurn A s v) = mean A b x v := by
  have hc : Continuous (moved A b (linearTurn A s x)) := by
    have he : moved A b (linearTurn A s x) = fun t =>
        (moved A b x (t + s)).comp (linearTurn A (-s)) := by
      funext t
      refine ContinuousLinearMap.ext fun w => ?_
      rw [ContinuousLinearMap.comp_apply,← moved_add h,turn_sum h]
      simp [turn_read]
    rw [he]
    exact (hb.comp (continuous_id.add continuous_const)).clm_comp continuous_const
  rw [mean_apply hc,mean_apply hb]
  have h₁ : Function.Periodic (fun t => moved A b x t v) 1 :=
    fun t => congrArg (fun f : Cov => f v) (hp t)
  simp_rw [moved_add h,add_comm _ s]
  rw [intervalIntegral.integral_comp_add_left (fun t => moved A b x t v),add_zero]
  simpa only [zero_add] using h₁.intervalIntegral_add_eq s 0

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
