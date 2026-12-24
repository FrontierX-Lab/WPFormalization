import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.GraphBound
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.GraphSpectralDefinitions

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open WP.Task2.CoefficientsWindows

/-- The original actual-graph target, with common absolute constants and no additive mode. -/
theorem graph_cycle_low_count_proof :
    ∃ C u₀ : ℝ, 0<C ∧ 0<u₀ ∧ ∀ n : ℕ,
      ∀ G : SimpleGraph (Fin n), ∀ (_ : DecidableRel G.Adj), G.Connected →
      ∀ u∈Set.Ioc (0 : ℝ) u₀,
        (graphPositiveEigenvalueCount G u : ℝ)≤C*n*Real.sqrt u := by
  refine ⟨2,1,by norm_num,by norm_num,?_⟩
  intro n G _ hG u hu
  change (positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u:ℝ)≤2*(n:ℝ)*Real.sqrt u
  by_cases hs : Subsingleton (Fin n)
  · have : Subsingleton (Fin n) := hs
    rw [graph_positive_count_subsingleton G hG u hu.1.le]
    rw [Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (Real.sqrt_nonneg u)
  · have : Nontrivial (Fin n) := not_subsingleton_iff_nontrivial.mp hs
    simpa only [Fintype.card_fin] using graph_positive_count_nontrivial G hG u hu.1.le

end WP.V5.CoefficientsVolume.GraphCycleLowCount
