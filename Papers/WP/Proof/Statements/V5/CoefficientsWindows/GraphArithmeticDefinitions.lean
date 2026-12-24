import Mathlib
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows
/-- The fixed-genus coefficient exponent from U4. -/
def stableCoefficientExponent (g p : ℕ) : ℝ := (5*(g : ℝ)-5)/2+p

end WP.Task2.CoefficientsWindows
