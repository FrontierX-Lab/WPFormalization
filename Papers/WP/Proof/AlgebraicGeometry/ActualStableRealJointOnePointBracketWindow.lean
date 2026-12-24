import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointWindowBound
import Papers.WP.Proof.Coefficients.BracketDifferencesProof

/-! Independent bracket estimates on indices of order at most the square root of the genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

theorem bracket_window (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g k : ℕ, 2 ≤ g → 1 ≤ k → k < 3*g-2 → A * (k : ℝ)^2 ≤ g →
    (2*(k : ℝ)+1)*((3*g-2-k:ℕ)+1:ℝ)*bracketB P g (k-1)*bracketB P g (k+1) <
      (2*(k:ℝ)+3)*((3*g-2-k:ℕ):ℝ)*bracketB P g k^2 := by
  obtain ⟨C, hc, h⟩ := bracket_differences_proof P
  refine ⟨max 2 (12*C), by positivity, ?_⟩
  intro g k hg hk ht hw
  obtain ⟨hz, hq⟩ := h g (by omega)
  have hm := windowBound (q := fun i => bracketB P g i / volumeModel P g 1)
    hc hg hk ht hw hz hq
  have hv : volumeModel P g 1 ≠ 0 := by
    intro h0
    simp [h0] at hz
  field_simp at hm
  have h' := (div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hv)).mp hm
  rwa [mul_comm ((3*g-2-k:ℕ) : ℝ) (2*(k:ℝ)+3)] at h'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
