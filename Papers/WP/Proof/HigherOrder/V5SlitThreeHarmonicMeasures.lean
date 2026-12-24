import Papers.WP.Proof.HigherOrder.V5SlitHarmonicComparison

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder.Repr2

lemma slit_three_harmonic_measure_bounds :
    (∀ ω : ℂ → ℝ,SlitDirichletWeight 4 1 ω → ∀ w:ℂ,‖w‖ ≤ 1 → 1/2 ≤ ω w) ∧
    (∀ ω : ℂ → ℝ,SlitDirichletWeight 16 1 (fun w=>ω (w+1)) →
      ∀ z:ℂ,‖z‖ ≤ 1 → 1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ≤ ω z) ∧
    (∀ (ρ:ℝ) (ω:ℂ → ℝ),0 < ρ →
      SlitDirichletWeight 4 1 (fun w=>ω ((ρ/2:ℝ)*w+(ρ/2:ℝ))) →
      ∀ z:ℂ,‖z‖ ≤ ρ/4 → 1-Real.log 4/Real.log 7 ≤ ω z) := by
  rcases slit_green_three_geometries with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09⟩
  refine ⟨?_,?_,?_⟩
  · intro ω hω w hw
    have hM : 0 < Real.log (4+Real.sqrt 15) := Real.log_pos (by have ht:=Real.sqrt_nonneg 15;linarith)
    have ht := slit_dirichlet_green_comparison 4 _ hM h02 ω hω w (by linarith)
    have hg := div_le_div_of_nonneg_right (h01 w hw) hM.le
    linarith only [ht,hg,h03]
  · intro ω hω z hz
    have hM : 0 < Real.log (16+Real.sqrt 255) := Real.log_pos (by have ht:=Real.sqrt_nonneg 255;linarith)
    have hw : ‖z-1‖ ≤ 2 := (norm_sub_le z 1).trans (by rw [norm_one];linarith)
    have ht := slit_dirichlet_green_comparison 16 _ hM h05 (fun w=>ω (w+1)) hω (z-1) (by linarith)
    rw [sub_add_cancel] at ht
    have hg := div_le_div_of_nonneg_right (h04 (z-1) hw) hM.le
    linarith only [ht,hg]
  · intro ρ ω hρ hω z hz
    have hhalf : 0 < ρ/2 := half_pos hρ
    let w : ℂ := (z-(ρ/2:ℝ))/(ρ/2:ℝ)
    have hw : ‖w‖ ≤ 3/2 := by
      dsimp only [w]
      rw [norm_div,Complex.norm_of_nonneg hhalf.le]
      apply (div_le_iff₀ hhalf).mpr
      have ht := norm_sub_le z (ρ/2:ℝ)
      rw [Complex.norm_of_nonneg hhalf.le] at ht
      linarith
    have hM : 0 < Real.log (7:ℝ) := Real.log_pos (by norm_num)
    have hOuter : ∀ u:ℂ,‖u‖=4 → Real.log 7 ≤ slitGreen u := fun u hu=>(h08 u hu).le
    have ht := slit_dirichlet_green_comparison 4 _ hM hOuter
      (fun w=>ω ((ρ/2:ℝ)*w+(ρ/2:ℝ))) hω w (by linarith)
    have he : (ρ/2:ℝ)*w+(ρ/2:ℝ)=z := by
      dsimp only [w]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hhalf.ne'),sub_add_cancel]
    rw [he] at ht
    have hg := div_le_div_of_nonneg_right (h07 w hw).le hM.le
    linarith only [ht,hg]

end WP.HigherOrder.V5
