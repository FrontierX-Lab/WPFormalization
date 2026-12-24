import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTransport
import Papers.WP.Proof.Coefficients.BracketDifferencesProof

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Only children of strictly smaller complexity occur in this convolution. -/
def childDifference (P : PsiTheory) (g m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), weight 0 l *
    normalizedChildren P g (3 * g - 2 - m + l) [] 0

theorem childDifference_eq (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (m : ℕ)
    (hm : m ≤ 3 * g - 2) :
    childDifference P g m = normalized P g [3 * g - 2 - m] 0 -
      normalized P g [3 * g - 2 - m + 1] 0 := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hdef : deficit g [3 * g - 2 - m] = m := by
    simp only [deficit, dimension, List.length_singleton, List.sum_singleton]
    omega
  have he := normalized_adjacent_degree_difference P g (3 * g - 2 - m) [] 0 h₀
    (by simp only [complexity, List.length_nil]; omega)
    (by simp only [dimension, List.sum_singleton]; omega)
  rw [hdef] at he
  exact he.symm

theorem normalized_prefix_minors (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (hd : DifferenceBounds (2 * ((3 * g - 2 : ℕ) : ℝ) + 1)
      (3 * g - 2) (childDifference P g))
    (j : ℕ) (hj : j + 1 < 3 * g - 2) :
    ratioWeight (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) (j + 1) *
      normalized P g [3 * g - 2 - j] 0 *
      normalized P g [3 * g - 2 - (j + 2)] 0 ≤
    ratioWeight (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) j *
      normalized P g [3 * g - 2 - (j + 1)] 0 ^ 2 := by
  refine weighted_prefix_minors (U := fun m => normalized P g [3 * g - 2 - m] 0)
    (by positivity) hd ?_ ?_ j hj
  · rw [childDifference_eq P hg 0 (by omega), normalized_excess P g [3 * g - 2 - 0 + 1] 0
      (by simp only [dimension, List.length_singleton, List.sum_singleton]; omega), sub_zero]
  intro m hm
  rw [childDifference_eq P hg (m + 1) hm,
    show 3 * g - 2 - (m + 1) + 1 = 3 * g - 2 - m by omega]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
