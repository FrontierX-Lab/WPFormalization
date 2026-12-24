import Papers.WP.Proof.V5.ShortCurves.Proofs.PositiveGenus.PositiveFactor

noncomputable section
namespace WP.V5.Stage1.ShortPositiveGenus
open Set

/-- The full relative bound keeps the source's a(Y)*r(Y)^2 factor uniformly
all the way to either parameter endpoint. -/
lemma primitive_series_relative_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      ∀ Y ∈ Ico (0 : ℝ) y₀,
        (RandomGeometry.primitiveSeparatingSeries P g (XR Y : ℂ)).re /
          markedF P g 1 (XR Y) ≤ C * a Y * r Y^2 / (g : ℝ)^2 := by
  obtain ⟨C,hC,G,hbound⟩ := separating_S_all_markings P 1 (by omega)
  refine ⟨C,hC,max G 2,?_⟩
  intro g hg Y hY
  have hg2 : 2 ≤ g := (le_max_right G 2).trans hg
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hcomp : (g : ℝ) ≤ (complexity g 1 : ℝ) := by
    exact_mod_cast (show g ≤ complexity g 1 by unfold complexity; omega)
  have hb := hbound g ((le_max_left G 2).trans hg) Y ⟨hY.1,hY.2.le⟩
  have he : separatingS P g 1 Y ≤ C / (g : ℝ)^2 :=
    (le_abs_self _).trans (hb.trans
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hgR)
        (pow_le_pow_left₀ hgR.le hcomp 2)))
  rw [primitive_series_ratio_eq P g hg2 Y hY]
  convert mul_le_mul_of_nonneg_left he
    (mul_nonneg (a_pos Y hY).le (sq_nonneg (r Y))) using 1
  ring

/-- The complete original FS2 statement on the literal generating functions. -/
theorem positive_genus_separating_series_proved (P : PsiTheory) :
    (∀ g : ℕ, 2 ≤ g → ∃ Q : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < xCritical → AnalyticAt ℂ Q z) ∧
      (∀ j : ℕ, 0 ≤ realCoeff Q j ∧ (WP.coeff Q j).im = 0) ∧
      (∀ z : ℂ, ‖z‖ < xCritical →
        RandomGeometry.primitiveSeparatingSeries P g z =
          universalV P z ^ (2*g-2) * Q z)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      ∀ Y ∈ Ico (0 : ℝ) y₀,
        (RandomGeometry.primitiveSeparatingSeries P g (XR Y : ℂ)).re /
          markedF P g 1 (XR Y) ≤ C * a Y * r Y^2 / (g : ℝ)^2) := by
  refine ⟨?_,primitive_series_relative_bound P⟩
  intro g hg
  exact ⟨separatingPositiveR P g,separatingPositiveR_analyticAt P g,
    (separatingPositiveR_positiveJets P g).coefficient_nonneg,
    primitive_series_positive_factor P g hg⟩

end WP.V5.Stage1.ShortPositiveGenus
