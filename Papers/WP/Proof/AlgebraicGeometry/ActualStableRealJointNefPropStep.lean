import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassMerge

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

def ratio (U : ℕ → ℝ) (m : ℕ) := U m / U (m - 1)

def slope (U : ℕ → ℝ) (m : ℕ) := (m : ℝ) * U m / U (m - 1)

def shift (U : ℕ → ℝ) (m j : ℕ) :=
  ((m - j : ℕ) : ℝ) * U (m - j) / U (m - 1)

def series (U D : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m - 1), D (j + 1) * shift U m (j + 1)

def error (U D : ℕ → ℝ) (c : ℝ) (d m : ℕ) :=
  slope U m - c * (2 * ((d - m : ℕ) : ℝ) + 3) - series U D m

variable {U : ℕ → ℝ} {m j : ℕ}

theorem step_bounds (hj : j ≤ m) (h₁ : 0 < U (m - 1)) (h₂ : 0 < U m)
    (h₃ : 0 < U (m - j)) (h₄ : U (m - j) ≤ U (m - 1))
    (hs : slope U (m - j + 1) ≤ slope U m)
    (hr : ratio U m ≤ ratio U (m - j + 1)) :
    0 ≤ shift U (m + 1) j - shift U m j ∧
      shift U (m + 1) j - shift U m j ≤ j := by
  let n := m - j
  have ha : m + 1 - j = n + 1 := by omega
  have hb : (m : ℝ) = n + j := by exact_mod_cast (show m = n + j by omega)
  change 0 < U n at h₃
  change U n ≤ _ at h₄
  change slope U (n + 1) ≤ _ at hs
  change _ ≤ ratio U (n + 1) at hr
  rw [slope,slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    div_le_div_iff₀ h₃ h₁,hb] at hs
  rw [ratio,ratio,Nat.add_sub_cancel,div_le_div_iff₀ h₁ h₃] at hr
  simp only [shift,ha,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change 0 ≤ _ - (n : ℝ) * U n / U (m - 1) ∧
    _ - (n : ℝ) * U n / U (m - 1) ≤ _
  constructor
  · rw [sub_nonneg,div_le_div_iff₀ h₁ h₂]
    nlinarith only [hr,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n),
      mul_pos h₂ h₃]
  rw [sub_le_iff_le_add,div_le_iff₀ h₂]
  field_simp
  nlinarith only [hs,mul_le_mul_of_nonneg_left h₄
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h₂.le)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
