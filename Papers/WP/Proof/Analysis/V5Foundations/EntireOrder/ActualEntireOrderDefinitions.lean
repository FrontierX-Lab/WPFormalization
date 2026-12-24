import Mathlib
/-! Exact existing ordinary maximum-modulus/order definitions extracted
unchanged to a pure owner, avoiding an import from the future public leaf. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Filter
/-- Maximum modulus on a circle, used only for entire functions. -/
def circleMaximum (f : ℂ → ℂ) (R : ℝ) : ℝ := sSup ((fun z => ‖f z‖) '' Metric.sphere 0 R)

/-- Classical entire-function order through the maximum modulus. The harmless
addition of one gives a total formula, without changing positive orders. -/
def entireOrder (f : ℂ → ℂ) : ℝ :=
  Filter.limsup (fun R : ℝ => Real.log (Real.log (1+circleMaximum f R))/Real.log R) atTop


end WP.V5.Task2.Foundations
