import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.WholeGraph
import Mathlib

/-! The graph low-count claim uses the actual combinatorial Laplacian and
its Hermitian eigenvalues, including algebraic multiplicity. It supplies no
surface discretization or unconstructed geometric Laplacian. -/
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows

-- Proposed ID: v5:prop:graph-cycle-low-count.
/-- Absolute constants precede every finite connected graph. The one-vertex
case has no positive mode, so the bound needs no additive constant. -/
theorem graph_cycle_low_count :
    ∃ C u₀ : ℝ, 0<C ∧ 0<u₀ ∧ ∀ n : ℕ,
      ∀ G : SimpleGraph (Fin n), ∀ (_ : DecidableRel G.Adj), G.Connected →
      ∀ u∈Set.Ioc (0 : ℝ) u₀,
        (graphPositiveEigenvalueCount G u : ℝ)≤C*n*Real.sqrt u := by
  exact WP.V5.CoefficientsVolume.GraphCycleLowCount.graph_cycle_low_count_proof

end WP.Task2.CoefficientsWindows
