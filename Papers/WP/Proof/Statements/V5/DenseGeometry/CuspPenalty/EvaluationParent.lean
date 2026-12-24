import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries
import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.Denominator

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EvaluationBridge
open Set WP.RandomGeometry WP.V5.Stage1.ShortFS3

/-- Uniform same-parent denominator at the exact integer saddle. The positive
index n-1, actual sigma and actual coefficient are all identified here. -/
theorem parent_lower (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g n : ℕ, G ≤ g → 2 ≤ n →
      primitiveSaddleX g n ∈ Ioo (0 : ℝ) xCritical ∧
      0 < parentSigma g n ∧
      c ≤ parentSigma g n * cuspMass P g 1 (n-1) (primitiveSaddleX g n) ∧
      0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
  obtain ⟨c,hc,G,hbound⟩ := marked_saddle_denominator_lower_all_indices P
  refine ⟨c,hc,G+2,by omega,?_⟩
  intro g n hg hn
  have hg2 : 2 ≤ g := by omega
  have hs := source_saddle_spec g n hg2 hn
  have hsig : Real.sqrt ((complexity g 1 : ℝ)*euler Psi (primitiveSaddleX g n)) =
      parentSigma g n := by rw [parentSigma,primitive_complexity g (by omega)]
  have hb := hbound g (by omega) (n-1) (by omega) _ hs.1 hs.2.symm
  rw [hsig] at hb
  have hsig0 : 0 < parentSigma g n := by
    rw [←hsig]
    apply Real.sqrt_pos.mpr
    exact mul_pos (by exact_mod_cast (show 0 < complexity g 1 by unfold complexity;omega))
      (mul_pos hs.1.1 (Analysis.Psi_deriv_pos_interior _ ⟨hs.1.1.le,hs.1.2⟩))
  have hc0 := (marked_coefficients P g 1 (by omega) (n-1)).1
  have hcp : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    by_contra hnot
    have hz := le_antisymm (le_of_not_gt hnot) hc0
    simp only [cuspMass,hz,zero_mul,zero_div,mul_zero] at hb
    exact (not_le_of_gt hc) hb
  exact ⟨hs.1,hsig0,hb,hcp⟩

end WP.V5.DenseGeometry.EvaluationBridge
