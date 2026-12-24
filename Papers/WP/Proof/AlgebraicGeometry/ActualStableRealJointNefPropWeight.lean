import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropChild
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropAction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRow

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

variable (P : PsiTheory) {g m k : ℕ}

theorem q_high (hk : 3 * g - 2 < k) : q P g k = 0 :=
  normalized_excess P g _ 0 (by simp [dimension]; omega)

theorem W_nonneg (hg : 2 ≤ g) (hk : k ≤ 3 * g - 2) : 0 ≤ W P g k := by
  rw [W_eq P hg hk]
  exact normalizedChildren_nonneg_step P g k [] (by simp [complexity]; omega)
    (by simp) 0 ⟨le_rfl,y₀_pos.le⟩

theorem W_act (he : k + m = 3 * g - 2) : W P g k = act (K₀) (row P g) m := by
  rw [W,F_cut (l := m) (by omega) _ (fun j hj => q_high P (by omega)),act]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Bessel.K_base,row,show 3 * g - 2 - (m - i) = k + i by omega]
  rfl

theorem W_coeff (hg : 2 ≤ g) (hm : m ≤ 3 * g - 2) :
    0 ≤ cf m ((K₀) * PowerSeries.mk (row P g)) := by
  rw [← act_eq,← W_act P (k := 3 * g - 2 - m) (by omega)]
  exact W_nonneg P hg (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
