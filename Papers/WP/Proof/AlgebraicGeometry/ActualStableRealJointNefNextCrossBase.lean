import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowOriginal

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def crossU (g : ℕ) : ℝ := (oddFactorial (3 * g - 2) : ℝ) / (24 ^ g * g.factorial)

def crossR (g : ℕ) : ℝ := (6 * g - 1 : ℝ) * crossU g

def crossM (g : ℕ) : ℝ :=
  (∑ h ∈ Finset.Icc 1 (g - 1), (if h ≤ g - h then 3 * h - 1 else 3 * (g - h : ℕ) - 2 : ℝ)
    * crossR h * crossR (g - h)) / crossU g

def crossT (g : ℕ) : ℝ :=
  (∑ h ∈ Finset.Icc 2 (g - 1), (3 * (min h (g + 1 - h) : ℕ) - 3 : ℝ)
    * crossU h * crossU (g + 1 - h)) / crossU g

theorem crossU_pos (g : ℕ) : 0 < crossU g := by
  have ho : 0 < (oddFactorial (3 * g - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  unfold crossU
  positivity

theorem crossR_pos {g : ℕ} (hg : 1 ≤ g) : 0 < crossR g := by
  exact mul_pos (by linarith [show (1 : ℝ) ≤ g by exact_mod_cast hg]) (crossU_pos g)

def crossStep (b : ℝ) (g : ℕ) : ℝ :=
  (6 * g + b) * (6 * g + 1) * (6 - 3 / (g + 1)) / 24

theorem crossU_succ {g : ℕ} (hg : 1 ≤ g) :
    crossU (g + 1) = crossStep (-1) g * crossU g := by
  unfold crossU crossStep
  rw [show 3 * (g + 1) - 2 = 3 * g - 2 + 3 by omega, oddFactorial_succ,
    oddFactorial_succ, oddFactorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

theorem crossR_succ {g : ℕ} (hg : 1 ≤ g) :
    crossR (g + 1) = crossStep 5 g * crossR g := by
  unfold crossR
  rw [crossU_succ hg]
  unfold crossStep
  push_cast
  ring

theorem crossStep_mono {b : ℝ} (hb : -1 ≤ b) {g h : ℕ} (hg : 1 ≤ g) (hh : g ≤ h) :
    crossStep b g ≤ crossStep b h := by
  have h₀ : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h₁ : 0 ≤ 6 * (g : ℝ) + b := by linarith
  have h₃ : 0 ≤ 6 * (h : ℝ) + b := by linarith [show (g : ℝ) ≤ h by exact_mod_cast hh]
  have h₂ : 0 ≤ (6 : ℝ) - 3 / (g + 1) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  unfold crossStep
  gcongr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
