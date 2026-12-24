import Papers.WP.Proof.HigherOrder.PainleveMellin
import Papers.WP.Proof.HigherOrder.PainleveLeadingJump
import Papers.WP.Proof.Analysis.GammaContourLeading

/-! The exact first Painlevé large-order estimate follows from the already
registered normalized GIKM jump and coefficient contour. No Borel/CCH datum,
large-order Painlevé estimate, or Stokes multiplier identification is assumed
beyond the explicit fixed multiplier in the original GIKM package. -/
noncomputable section
namespace WP.HigherOrder
open Set MeasureTheory

/-- The original leading Stokes-normalized estimate, with its exact original
actual coefficient sequence, obtained from a genuine GIKM datum. -/
theorem painleve_leading_error_of_gikm (G : External.PainleveAnalytic.GIKMData) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧ ∀ g ≥ g₀,
      |External.normalizedZeroInstanton g - 1| ≤ C / (g : ℝ) := by
  obtain ⟨Cj, R, hCj, hR, hjump⟩ := realNormalizedPainleveJump_leading G
  obtain ⟨ρ, hρ, hRρ⟩ := painleve_contour_radius_above G R
  obtain ⟨C₀, D, hC₀, hD, hcontour⟩ := painleve_real_mellin_contour G ρ hρ
  have hρpos : 0 < ρ := G.contour_radius_pos.trans_le hρ
  have ha : 0 ≤ External.painleveAction * ρ^(5/2 : ℝ) := by
    exact (mul_pos Analysis.painleveAction_positive (Real.rpow_pos_of_pos hρpos _)).le
  obtain ⟨C, hC, he⟩ := Analysis.gamma_contour_leading_transfer
    External.normalizedZeroInstanton (realNormalizedPainleveJump G)
    (External.painleveAction * ρ^(5/2 : ℝ)) C₀ D Cj
    ha hC₀.le hD.le hCj.le
    (painleve_real_jump_aestronglyMeasurable G ρ hρ)
    (fun ξ hξ => hjump ξ (hRρ.trans hξ.le))
    (fun g hg => (hcontour g hg).2)
  exact ⟨C, hC, 2, le_rfl, he⟩

end WP.HigherOrder
