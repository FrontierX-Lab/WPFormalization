import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualModerateSaddle
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualTiltProbabilityLower
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualModerateChangeOfMeasure
/-! Complete original H20 for the actual harmonic sum distribution. The
saddle, rate function and tilted probability estimate are all produced. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

theorem harmonic_moderate_central_lower_proved :
    ∃ c₀ c C : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀, ∀ Y ∈ Icc (0:ℝ) y₀, ∀ m : ℕ,
        0 ≤ 3*(h:ℝ)/2-(m:ℝ) → 3*(h:ℝ)/2-(m:ℝ) ≤ c₀*h →
          c/Real.sqrt h*Real.exp (-C*(3*(h:ℝ)/2-(m:ℝ))^2/(h:ℝ)) ≤
            WP.harmonicSumMass Y h m := by
  obtain ⟨c₀,B,C,hc₀,hc₀1,hB,hC,hSaddle⟩ := actual_uniform_moderate_saddle
  obtain ⟨c,hc,h₀,hh₀,hLower⟩ := actual_uniform_tilt_probability_lower B hB
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  refine ⟨c₀,c,C,hc₀,hc₀1,hc,hC,h₀,hh₀,?_⟩
  intro h hh Y hY m hu0 hu1
  have hhpos : 0 < h := by omega
  have hhp : (0:ℝ) < h := by exact_mod_cast hhpos
  have hδeq : 3/2-(m:ℝ)/(h:ℝ)=(3*(h:ℝ)/2-(m:ℝ))/(h:ℝ) := by field_simp
  have hδ0 : 0 ≤ 3/2-(m:ℝ)/(h:ℝ) := by rw [hδeq];exact div_nonneg hu0 hhp.le
  have hδ1 : 3/2-(m:ℝ)/(h:ℝ) ≤ c₀ := by rw [hδeq];exact (div_le_iff₀ hhp).mpr hu1
  obtain ⟨ρ,hρ,hMean,hVar,hRate⟩ := hSaddle Y hY ((m:ℝ)/(h:ℝ)) hδ0 hδ1
  have hProbability := hLower h hh Y hY ρ hρ m hMean hVar
  have hExponent := moderate_rate_rescaling h hhpos m C (Real.log (tiltedNormalizer Y ρ)) ρ hRate
  have hChange := actual_sum_mass_change_of_measure hη hzero Y hY ρ
    (by linarith [hρ.1]) (by linarith [hρ.2]) h m
  calc
    _ ≤ c/Real.sqrt h*Real.exp ((h:ℝ)*Real.log (tiltedNormalizer Y ρ)-(m:ℝ)*Real.log ρ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)
    _ ≤ tiltedSumMass Y ρ h m*Real.exp ((h:ℝ)*Real.log (tiltedNormalizer Y ρ)-(m:ℝ)*Real.log ρ) :=
      mul_le_mul_of_nonneg_right hProbability (Real.exp_nonneg _)
    _ = _ := by rw [hChange];ring

end WP.V5.FoundationsModerateCentralProof
