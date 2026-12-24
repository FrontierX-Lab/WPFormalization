import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropFixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropDrift

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

def avg (P : PsiTheory) (g k m : ℕ) :=
  ∑ i ∈ Finset.range (m + 1), cf i Bessel.A * G P g k (i + 2)

variable (P : PsiTheory) {g k m : ℕ}

theorem A_mul : Bessel.A * (K₀) = K₂ := by
  rw [Bessel.A,mul_assoc,Bessel.K_inv_mul,mul_one]

theorem weighted_W (he : k + m + 1 = 3 * g - 2) :
    (∑ i ∈ Finset.range (m + 1), cf i Bessel.A * W P g (k + i + 1)) =
      act (K₂) (row P g) m := by
  rw [← A_mul,← act_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [W_act P (m := m - i) (by omega)]

theorem projected_eq (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2) :
    act (K₀) (L P g) m = (C₀) * act (K₂) (R P g) m +
      (Real.pi ^ 2 / 15) * avg P g k m := by
  rw [pair_mass P hg he,← A_mul,← act_mul,avg]
  change _ = (C₀) * (∑ i ∈ Finset.range (m + 1),
    cf i Bessel.A * act (K₀) (R P g) (m - i)) + _
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pair_drift P he (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
