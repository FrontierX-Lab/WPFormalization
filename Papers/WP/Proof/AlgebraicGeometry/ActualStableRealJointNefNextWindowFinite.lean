import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowTransfer

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct

theorem window_finite (a : ℕ → ℝ) (ha : ∀ i, 1 ≤ a i)
    (s : Finset ℕ) {d n : ℕ} {W : ℕ → ℝ}
    (hd : 10 ≤ d) (hn : n + 6 ≤ d) (h : WindowShape d n W) :
    WindowShape d n (poleRow (WP.realCoeff (finiteInverse a s)) W) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : finiteInverse a ∅ = fun _ => 1 := by funext z; simp [finiteInverse]
    have ht : poleRow (WP.realCoeff (finiteInverse a ∅)) W = W := by
      funext m
      rw [poleRow, he, Finset.sum_range_succ']
      simp [WP.realCoeff, ← taylor_coeff, taylor_const]
    rw [ht]
    exact h
  | @insert i s hi ih =>
    have hp (j) : 0 < a j := zero_lt_one.trans_le (ha j)
    apply window_transfer hd hn ih (inv_pos.mpr (hp i)) (inv_le_one_of_one_le₀ (ha i))
    · simp [poleRow, WP.realCoeff, WP.coeff, finiteInverse, inverseFactor, factor_zero]
    intro m _
    unfold poleRow
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ', Finset.mul_sum, add_right_comm]
    have hz (s : Finset ℕ) : WP.realCoeff (finiteInverse a s) 0 = 1 := by
      simp [WP.realCoeff, WP.coeff, finiteInverse, inverseFactor, factor_zero]
    rw [hz, hz, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [finite_weight_rec a hp i s hi j, Nat.add_sub_add_right]
    ring

theorem window_final {d n : ℕ} {W : ℕ → ℝ} (h : WindowShape d n W)
    (hb : 0 ≤ ratioWeight (rowWeightBase d) (n + 1)) :
    ratioWeight (rowWeightBase d) (n + 1) * W (n + 2) * W n ≤
      ratioWeight (rowWeightBase d) n * W (n + 1) ^ 2 := by
  let b := rowWeightBase d
  change ratioWeight b (n + 1) * W (n + 2) * W n ≤ ratioWeight b n * W (n + 1) ^ 2
  rcases le_or_gt (weightRise b n) 0 with hr|hr
  · have hw : ratioWeight b (n + 1) ≤ ratioWeight b n := by rw [weightRise_eq]; linarith
    linear_combination ratioWeight b (n + 1) * h.lc n le_rfl + W (n + 1) ^ 2 * hw
  have ht := (div_le_div_iff₀ (h.pos _ (by omega)) (h.pos _ (by omega))).mp
    (h.scaled n le_rfl hr)
  convert ht using 1
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
