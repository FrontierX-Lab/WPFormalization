import Papers.WP.Main
import Papers.WP.Challenge.Main
import Papers.WP.Proof.HigherOrder.SmallLinearFloor

/-! The geometric realization of the independent v5 statement of Theorem 1.1.
The original parameterized theorem remains available in GevreyOneStatements. -/

namespace WP

open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

theorem actual_theorem_one_one :
    Papers.WP.Challenge.absoluteExpansion jointTheory jointGeometry :=
  joint_absolute_expansion

/-- The last sentence of v5 Theorem 1.1 at the literal cutoff ⌊t g⌋.
The prefactor and the threshold work for all sufficiently small positive t. -/
theorem actual_theorem_one_one_linear_floor :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ δ →
        ∃ a : ℝ, 0 < a ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |External.cuspVolume jointGeometry g n / leadingVolume g n -
            ∑ j ∈ Finset.range (⌊t * g⌋₊ + 1),
              HigherOrder.absoluteCoefficient jointTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
              C * Real.exp (-a * g) := by
  obtain ⟨C,B,c,hC,hB,hc,g₀,hg₀,herr,_⟩ := actual_theorem_one_one
  obtain ⟨δ,hδ,N,h⟩ := HigherOrder.small_linear_floor C B c hC hB hc
  refine ⟨C,δ,hC,hδ,max g₀ N,hg₀.trans (le_max_left _ _),?_⟩
  intro t ht htδ
  refine ⟨Real.log 2 * t,mul_pos (Real.log_pos (by norm_num)) ht,?_⟩
  intro g hg n
  obtain ⟨hK,he⟩ := h t ht htδ g ((le_max_right _ _).trans hg)
  exact (herr g _ ((le_max_left _ _).trans hg) hK n).trans he

end WP
