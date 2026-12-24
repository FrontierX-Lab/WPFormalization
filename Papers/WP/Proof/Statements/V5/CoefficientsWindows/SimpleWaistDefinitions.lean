import Mathlib
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows
/-- The two-orientation simple-waist weight, including every repetition. -/
def simpleWaistWeight (H : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∑' m : ℕ, L*H (((m : ℝ)+1)*L)/Real.sinh (((m : ℝ)+1)*L/2)

end WP.Task2.CoefficientsWindows
