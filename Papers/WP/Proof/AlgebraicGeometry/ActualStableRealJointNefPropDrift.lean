import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropMass

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

variable (P : PsiTheory) {g k m : ℕ}

theorem drift_cut (he : k + m = 3 * g - 2) :
    drift P g k = ∑ j ∈ Finset.range (m + 1),
      (j : ℝ) * realCoeff (barK 0) j * q P g (k + j) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (show m + 1 ≤ 3 * g + 1 by omega))
  intro j _ hj
  rw [q_high P (by simp only [Finset.mem_range] at hj; omega),mul_zero]

theorem drift_eq (he : k + m = 3 * g - 2) :
    (2 * (k : ℝ) + 1) * W P g k + 2 * drift P g k = act (K₀) (R P g) m := by
  rw [W_act P he,drift_cut P he,act,act,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have ht := Finset.mem_range.mp hj
  rw [Bessel.K_base,R,row,show 3 * g - 2 - (m - j) = k + j by omega,Nat.cast_add]
  unfold q
  ring

theorem pair_drift (he : k + m + 1 = 3 * g - 2) {i : ℕ} (hi : i ≤ m) :
    pair P g k (i + 2) =
      2 * G P g k (i + 2) + act (K₀) (R P g) (m - i) := by
  rw [← drift_eq P (k := k + i + 1) (by omega),G,
    show k + (i + 2) - 1 = k + i + 1 by omega]
  push_cast
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
