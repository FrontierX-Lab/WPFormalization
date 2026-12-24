import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeSlope

/-! Smooth test functions and the common support of all positive derivatives. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open Physical Physical.Weak Physical.Boundary WP.V5.GenuineChildCut
namespace Drop
namespace MeasuredCut

theorem order_rise_smooth (s : ℝ) (k : ℕ) :
    ContDiff ℝ 1 (iteratedDeriv k (rise s)) := by
  suffices h : ∀ m : ℕ, ContDiff ℝ m (iteratedDeriv k (rise s)) by simpa using h 1
  induction k with
  | zero =>
    intro m
    rw [iteratedDeriv_zero]
    exact (Real.smoothTransition.contDiff (n := m)).comp
      ((contDiff_id.div_const s).sub contDiff_const)
  | succ k ih =>
    intro m
    rw [iteratedDeriv_succ]
    have h := ih (m+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    exact (contDiff_succ_iff_deriv.mp h).2.2

theorem order_rise_off {s x : ℝ} (hs : 0 < s) (hx : x ∉ Set.Ioo (s / 2) (3 * s))
    (k : ℕ) : iteratedDeriv (k+1) (rise s) x = 0 := by
  have ht : x < s ∨ 2 * s < x := by
    by_contra! h
    exact hx ⟨(half_lt_self hs).trans_le h.1,h.2.trans_lt (by linarith)⟩
  clear hx
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact ht.elim (fun h => rise_first hs h.le) (fun h => rise_last hs h.le)
  | succ k ih =>
    have he : iteratedDeriv (k+1) (rise s) =ᶠ[𝓝 x] fun _ => 0 := by
      rcases ht with h|h
      · filter_upwards [gt_mem_nhds h] with y hy using ih (Or.inl hy)
      filter_upwards [lt_mem_nhds h] with y hy using ih (Or.inr hy)
    rw [iteratedDeriv_succ,he.deriv_eq,deriv_const']

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
