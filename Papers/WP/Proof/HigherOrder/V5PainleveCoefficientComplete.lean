import Papers.WP.Proof.HigherOrder.V5ConditionalFallingGammaWindow
import Papers.WP.Proof.HigherOrder.V5ConditionalEndpointGenus

noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory PowerSeries

theorem painleve_coefficient_complete_proved (G : External.PainleveAnalytic.GIKMData) :
    (∃ ξ₀ C D : ℝ, 0 < ξ₀ ∧ 0 < C ∧ 0 < D ∧ ∀ g : ℕ, 2 ≤ g →
      IntegrableOn (fun ξ : ℝ => ((Real.exp (-ξ)*Real.rpow ξ (2*(g:ℝ)-3/2):ℝ):ℂ)*
        normalizedPainleveJump G ξ) (Ioi ξ₀) ∧
      ‖(External.normalizedZeroInstanton g:ℂ)-
        (∫ ξ in Ioi ξ₀, ((Real.exp (-ξ)*Real.rpow ξ (2*(g:ℝ)-3/2):ℝ):ℂ)*
          normalizedPainleveJump G ξ)/(Real.Gamma (2*(g:ℝ)-1/2):ℂ)‖ ≤
          C*D^g/Real.Gamma (2*(g:ℝ)-1/2)) ∧
    (∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ ∀ g K : ℕ,
      2 ≤ g → (K:ℝ) ≤ c*(g:ℝ) →
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ)*
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ))/Real.Gamma (2*(g:ℝ)-1/2)| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j
          (complexityShift 1 (PowerSeries.rescale (1/2:ℝ) endpointZ))/(g:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1)) := by
  constructor
  · obtain ⟨C,D,hC,hD,herr⟩ := painleve_normalized_mellin_contour G G.contour_radius le_rfl
    refine ⟨External.painleveAction*Real.rpow G.contour_radius (5/2:ℝ),C,D,
      mul_pos Analysis.painleveAction_positive (Real.rpow_pos_of_pos G.contour_radius_pos _),hC,hD,?_⟩
    intro g hg
    have he := herr g (by omega)
    simpa only [Real.rpow_eq_pow,show 2*(g:ℝ)-1/2-1 = 2*(g:ℝ)-3/2 by ring] using he
  · obtain ⟨Cf,Bf,hCf,hBf,hfall⟩ := falling_gamma_endpoint_window_for G
    obtain ⟨Cg,Bg,hCg,hBg,hgenus⟩ := Analysis.GevreyOneSequence.all_orders _ _
      tendsto_natCast_atTop_atTop _ (normalized_zero_instanton_genus_sequence_for G)
    let C : ℝ := Cf+Cg
    let B : ℝ := Bf+Bg
    have hC : 0 < C := by dsimp [C]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hCfC : Cf ≤ C := by dsimp [C]; linarith
    have hCgC : Cg ≤ C := by dsimp [C]; linarith
    have hBfB : Bf ≤ B := by dsimp [B]; linarith
    have hBgB : Bg ≤ B := by dsimp [B]; linarith
    refine ⟨1/16,C,B,by norm_num,hC,hB,?_⟩
    intro g K hg hK
    constructor
    · apply (hfall g K hg hK).trans
      gcongr
    · have hh : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
      apply (hgenus g hh K).trans
      change Cg*Bg^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ≤ _
      gcongr

end WP.HigherOrder.V5
