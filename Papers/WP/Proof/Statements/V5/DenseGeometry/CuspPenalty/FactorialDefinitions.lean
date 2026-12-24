import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

noncomputable section
namespace WP.V5.DenseGeometry

/-- Exact factorial ratio in R.13, including its separate q=1 case. -/
def cuspPenaltyFactorialRatio (l q H w : ℕ) : ℝ :=
  ((l + q - 2).factorial : ℝ) * ((H + 2 - q - w).factorial : ℝ) /
    ((l.factorial : ℝ) * (H.factorial : ℝ))

end WP.V5.DenseGeometry
