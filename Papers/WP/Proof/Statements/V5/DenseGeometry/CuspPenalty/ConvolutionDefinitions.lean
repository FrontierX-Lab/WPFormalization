import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace WP.V5.DenseGeometry
open scoped BigOperators

/-- Full positive composition sum in R.12, without parity or genus restrictions. -/
def gammaCompositionSum (D w : ℕ) : ℝ :=
  ∑ d : Fin w → Fin (D + 1),
    if (∀ i, 1 ≤ (d i).val) ∧ (∑ i, (d i).val) = D then
      ∏ i, Real.Gamma ((d i).val : ℝ) / Real.sqrt ((d i).val : ℝ)
    else 0

end WP.V5.DenseGeometry
