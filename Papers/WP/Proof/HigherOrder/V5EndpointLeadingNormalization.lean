import Papers.WP.Proof.HigherOrder.V5PureXiLeadingError

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5

/-- Source FE-Psi-Xi and the three leading errors, with the original literal
Gamma conversion factor and one common constant/threshold. -/
theorem endpoint_leading_normalization_proved (P : PsiTheory) :
    (∀ g : ℕ, 2 ≤ g →
      External.phiCoefficient g = -(2:ℝ)^g*(zeroInstantonCoefficient g : ℝ) ∧
      Real.pi*pureC P g (List.replicate (3*g-3) 2) =
        External.normalizedZeroInstanton g*actualPureXi g) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |actualPureXi g-1| ≤ C/(g:ℝ) ∧
      |External.normalizedZeroInstanton g-1| ≤ C/(g:ℝ) ∧
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-1| ≤ C/(g:ℝ)) := by
  refine ⟨fun g hg => pureXi_exact_iz_conversion P g hg, ?_⟩
  obtain ⟨Cz,hCz,Gz,hGz,hz⟩ := External.painleve_leading_error
  refine ⟨2*Cz+401, by positivity, max Gz 400, by omega, ?_⟩
  intro g hg
  have hg400 : 400 ≤ g := le_trans (le_max_right _ _) hg
  have hgR : (400 : ℝ) ≤ g := by exact_mod_cast hg400
  have hgp : 0 < (g : ℝ) := by linarith
  have eg := actualPureXi_leading_error g (by omega)
  have ez := hz g (le_trans (le_max_left _ _) hg)
  have eXi : |actualPureXi g| ≤ 2 := by
    have ha := abs_add_le (actualPureXi g-1) 1
    have he : 400/(g : ℝ) ≤ 1 := (div_le_one hgp).mpr hgR
    rw [sub_add_cancel, abs_one] at ha
    linarith
  have eProduct : |External.normalizedZeroInstanton g*actualPureXi g-1| ≤
      (2*Cz+400)/(g : ℝ) := by
    calc
      _ = |(External.normalizedZeroInstanton g-1)*actualPureXi g+(actualPureXi g-1)| := by congr 1; ring
      _ ≤ |(External.normalizedZeroInstanton g-1)*actualPureXi g|+|actualPureXi g-1| := abs_add_le _ _
      _ = |External.normalizedZeroInstanton g-1| * |actualPureXi g|+|actualPureXi g-1| := by rw [abs_mul]
      _ ≤ (Cz/(g : ℝ))*2+400/(g : ℝ) :=
        add_le_add (mul_le_mul ez eXi (abs_nonneg _) (by positivity)) eg
      _ = _ := by ring
  have h400 : (400 : ℝ) ≤ 2*Cz+401 := by linarith
  have hcz : Cz ≤ 2*Cz+401 := by linarith
  have hp : 2*Cz+400 ≤ 2*Cz+401 := by linarith
  refine ⟨eg.trans (div_le_div_of_nonneg_right h400 hgp.le),
    ez.trans (div_le_div_of_nonneg_right hcz hgp.le), ?_⟩
  rw [(pureXi_exact_iz_conversion P g (by omega)).2]
  exact eProduct.trans (div_le_div_of_nonneg_right hp hgp.le)

end WP.HigherOrder.V5
