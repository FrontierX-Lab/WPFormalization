import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.Transfer

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set Task2.ShortCurves

/-- The complete literal FS3 conjunction, retaining the unmarked n=0 first
identity and the all-n uniform bound, and the exact stronger prefactor for n>=2. -/
theorem separating_volume_sum_full_proved (P : PsiTheory) :
    (∀ g n : ℕ, 2 ≤ g →
      RandomGeometry.primitiveSeparatingVolumeSum P g n =
        (2*Real.pi^2)⁻¹ *
          (realCoeff (RandomGeometry.primitiveSeparatingSeries P g) n /
            realCoeff (Phi P g) n)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ G₀ : ℕ,
      ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
        RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₂/g ∧
        (2 ≤ n →
          let x := RandomGeometry.primitiveSaddleX g n
          let Y := inverseY x
          let B := (n : ℝ)*a Y*r Y^2/(x*(g : ℝ)^2)
          RandomGeometry.primitiveSeparatingVolumeSum P g n =
            ((n : ℝ)/((2*Real.pi^2)*x)) *
              ((RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re / markedF P g 1 x) *
              (tiltedCoefficientMass (RandomGeometry.primitiveSeparatingSeries P g) n x /
                tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x) ∧
          RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₁*B ∧
          C₁*B ≤ C₂/g)) := by
  constructor
  · intro g n hg
    simpa only [one_div] using RandomGeometry.primitive_separating_series_volume_identity P g n hg
  · obtain ⟨C₁,hC₁,G₁,hstrong⟩ := primitive_volume_strong_prefactor P
    obtain ⟨K,hK,hscalar⟩ := sourcePrefactor_uniform_upper
    obtain ⟨C₀,hC₀,G₀,hcoarse⟩ := RandomGeometry.primitive_separating_volume_sum_uniform P
    refine ⟨C₁,C₀+C₁*K,hC₁,by positivity,G₀+G₁+2,?_⟩
    intro g hg n
    have hg2 : 2 ≤ g := by omega
    have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hC : C₀ ≤ C₀+C₁*K := le_add_of_nonneg_right (mul_pos hC₁ hK).le
    refine ⟨(hcoarse g (by omega) n).trans
      (div_le_div_of_nonneg_right hC hgR.le),?_⟩
    intro hn
    change _ ∧ RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₁*sourcePrefactor g n ∧
      C₁*sourcePrefactor g n ≤ (C₀+C₁*K)/(g : ℝ)
    refine ⟨primitive_volume_tilt_identity P g n hg2 hn _ (source_saddle_spec g n hg2 hn).1,
      hstrong g (by omega) n hn,?_⟩
    calc
      _ ≤ C₁*(K/(g : ℝ)) := mul_le_mul_of_nonneg_left (hscalar g n hg2 hn) hC₁.le
      _ = C₁*K/(g : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hgR.le

end WP.V5.Stage1.ShortFS3
