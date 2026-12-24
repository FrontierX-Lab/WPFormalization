import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatSpec

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

def bmn (g N : ℕ) :=
  sn (fun h => sn (fun i => min (i + 1) (N - (i + 2) - 1) * bn (h + 1) (i + 2) *
    bn (g - (h + 1)) (N - (i + 2) + 1)) (N - 3)) (g - 1)

def wmn (g N : ℕ) :=
  sn (fun h => sn (fun i => min (i + 1) (N - (i + 2) - 1) * wn (h + 2) (i + 2) *
    wn (g + 1 - (h + 2)) (N - (i + 2))) (N - 3)) (g - 2)

def ok (g N : ℕ) : Prop :=
  45 * bmn g N + 320 * wmn g N ≤ 9 * H * lon g (3 * g - 1 - N) ∧
    25 * bmn g N ≤ 6 * H * lon g (3 * g - 1 - N)

instance okDec (g N : ℕ) : Decidable (ok g N) := by
  unfold ok
  infer_instance

theorem sn_range (f : ℕ → ℕ) (n : ℕ) : sn f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sn]
  | succ n ih => rw [sn, ih, Finset.sum_range_succ]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
