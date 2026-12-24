import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The two literal scalar hyperbolic-plane quantities used by the Mellin
proof and its statements. -/

noncomputable section
set_option autoImplicit false

namespace WP.Task2.CoefficientsWindows

-- Proposed ID: v5:def:hyperbolic-plane-determinant-density.
/-- The real hyperbolic-plane determinant constant from the paper.
The real part realizes the real derivative of the complex Riemann zeta function. -/
def hyperbolicPlaneDeterminantDensity : ℝ :=
  (4*(deriv riemannZeta (-1 : ℂ)).re-1/2+Real.log (2*Real.pi))/(4*Real.pi)

/-- The hyperbolic-plane heat density. This alone does not supply the missing
actual orbital family G_theta or the full signed spectral law. -/
def hyperbolicPlaneHeatDensity (z : ℂ) : ℂ :=
  (1/(4*(Real.pi : ℂ)))*∫ r : ℝ,
    Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*(r : ℂ)*Complex.tanh (Real.pi*r)

end WP.Task2.CoefficientsWindows
