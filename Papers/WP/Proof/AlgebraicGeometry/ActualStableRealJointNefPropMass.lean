import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropCorrection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropWeight

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

def L (P : PsiTheory) (g m : ℕ) :=
  ((m : ℝ) + 1) * row P g (m + 1)

def R (P : PsiTheory) (g m : ℕ) :=
  (2 * ((3 * g - 2 - m : ℕ) : ℝ) + 1) * row P g m

def Y (P : PsiTheory) (g k v : ℕ) :=
  F g (fun b => normalized P g [k,b] 0) v

variable (P : PsiTheory) {g k m : ℕ}

theorem Y_vanish {i : ℕ} (hi : 3 * g - 1 < k + i) : Y P g k i = 0 := by
  unfold Y F
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  rw [normalized_excess P g [k,i+j] 0 (by simp [dimension]; omega),mul_zero]

theorem mass_eq (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2) :
    L P g m = (C₀) * ∑ i ∈ Finset.range (m + 1), cf i Bessel.A * Y P g k (i + 2) := by
  have h := positive_mass P g [k] (by simp [Stable]; omega)
    (by simp [dimension]; omega) (m := m + 1) (by simp [deficit,dimension]; omega)
  rw [L,row,show 3 * g - 2 - (m + 1) = k by omega,← Nat.cast_one (R := ℝ),← Nat.cast_add,h,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [correction,Y,projected P hg (by omega),mul_assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
