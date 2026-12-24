import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnLinear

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


def turnStep (x : ℝ) := Real.smoothTransition (x + 1)
def turnWindow (x : ℝ) := turnStep x - turnStep (x - 1)

theorem turnStep_smooth : ContDiff ℝ ∞ turnStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

theorem turnWindow_smooth : ContDiff ℝ ∞ turnWindow :=
  turnStep_smooth.sub (turnStep_smooth.comp (contDiff_id.sub contDiff_const))

theorem turnWindow_pos {x : ℝ} (h : x ∈ Ioo (-1) 1) : 0 < turnWindow x := by
  rw [turnWindow,turnStep,turnStep,sub_add_cancel]
  rcases le_total x 0 with hx|hx
  · rw [Real.smoothTransition.zero_of_nonpos hx,sub_zero]
    exact Real.smoothTransition.pos_of_pos (by linarith [h.1])
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 1)]
  exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one h.2)

theorem turnWindow_zero {x : ℝ} (h : x ∉ Ioo (-1) 1) : turnWindow x = 0 := by
  rw [turnWindow,turnStep,turnStep,sub_add_cancel]
  by_cases hx : x ≤ -1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),sub_self]
  have h₁ : 1 ≤ x := le_of_not_gt fun he => h ⟨not_le.mp hx,he⟩
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 1),
    Real.smoothTransition.one_of_one_le h₁, sub_self]

theorem turnWindow_nonneg (x : ℝ) : 0 ≤ turnWindow x := by
  by_cases hx : x ∈ Ioo (-1) 1
  · exact (turnWindow_pos hx).le
  exact (turnWindow_zero hx).ge

theorem turnStep_flat {x : ℝ} (h : x ∉ Icc (-1) 0) : deriv turnStep x = 0 := by
  by_cases hx : x < -1
  · have he : turnStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [he.deriv_eq, deriv_const]
  have ht : 0 < x := lt_of_not_ge fun he => h ⟨not_lt.mp hx,he⟩
  have he : turnStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [he.deriv_eq, deriv_const]

theorem turnWindow_deriv (x : ℝ) :
    deriv turnWindow x = deriv turnStep x - deriv turnStep (x - 1) := by
  have hf (t) := (turnStep_smooth.differentiable (by simp) t).hasDerivAt
  rw [show turnWindow = turnStep - (fun x => turnStep (x - 1)) from rfl]
  simpa only [Function.comp_def,mul_one] using
    ((hf x).sub ((hf (x-1)).comp x ((hasDerivAt_id' x).sub_const 1))).deriv

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
