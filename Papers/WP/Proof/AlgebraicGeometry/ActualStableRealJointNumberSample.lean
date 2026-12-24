import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberSlope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume

/-! Interpolate the actual one-mark measures to recover the numerical closed value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)

open Polynomial

local notation "N" => WP.dimension g 1
local notation "α" => (2 * Real.pi ^ 2)

include h in
theorem sample_value (i : ℕ) :
    (continuation P g).divX.eval (ClosedFibre.node i) =
      ClosedFibre.sample g i / ClosedFibre.node i := by
  have hs : WP.Stable g 1 := by unfold WP.Stable at *; omega
  have hm := volume P (Nat.zero_lt_succ 0) hs (fun _ => ClosedFibre.length i)
    (fun _ => (ClosedFibre.length_pos i).le)
  have he := congrArg (Polynomial.eval (ClosedFibre.node i)) (divX_mul_X_add (continuation P g))
  rw [coeff_zero_eq_eval_zero, continuation_zero P h, eval_add, eval_C, add_zero,
    eval_mul, eval_X] at he
  rw [eq_div_iff (by unfold ClosedFibre.node; positivity), he, ClosedFibre.sample,
    hm, ← continuation_point P g, ClosedFibre.node_eq]

include h in
theorem interpolate : (continuation P g).divX = ClosedFibre.interpolated g := by
  apply Lagrange.eq_interpolate_of_eval_eq _ ClosedFibre.node_injective.injOn
  · have hh := Nat.sub_le_sub_right (continuation_degree P g) 1
    rw [dimension_step h, Nat.add_sub_cancel] at hh
    rw [ClosedFibre.points, Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le (natDegree_divX_eq_natDegree_tsub_one.trans_le hh)))
  exact fun i _ => sample_value P h i

include h in
theorem pointedTotal_value :
    ClosedFibre.pointedTotal g = (2*(g:ℝ)-2) * boundaryVolumeModel P g 0 0 := by
  rw [ClosedFibre.pointedTotal_eq, ← interpolate P h, ← coeff_zero_eq_eval_zero, coeff_divX]
  exact first_term P h

include h in
theorem closed_iff :
    ClosedFibre.closedTotal g = boundaryVolumeModel P g 0 0 ↔
      ClosedFibre.pointedTotal g = (2*(g:ℝ)-2) * ClosedFibre.closedTotal g := by
  have hn : 2 * (g : ℝ) - 2 ≠ 0 := by
    have he : 2 ≤ (g : ℝ) := by
      have hg : 2 ≤ g := by unfold WP.Stable at h; omega
      exact_mod_cast hg
    linarith
  rw [pointedTotal_value P h, mul_right_inj' hn, eq_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
