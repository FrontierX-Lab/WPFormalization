import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualModerateMean
/-! The complete true tilted local estimate gives a common positive lower
probability constant on [1/2,1], once its actual variance is bounded. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsModerateCentralProof
open WP WP.Analysis WP.V5.Task2.Foundations WP.V5.FoundationsTiltedSaddleProof Set

lemma actual_uniform_tilt_probability_lower (B:ℝ) (hB:0 < B) :
    ∃ c:ℝ,0 < c ∧ ∃h₀:ℕ,1 ≤ h₀ ∧ ∀h≥h₀,∀Y∈Icc (0:ℝ) y₀,
      ∀ρ∈Icc (1/2:ℝ) 1,∀m:ℕ,harmonicTiltMean Y ρ=(m:ℝ)/(h:ℝ) →
        tiltedVariance Y ρ ≤ B → c/Real.sqrt h ≤ tiltedSumMass Y ρ h m := by
  obtain ⟨R,hR,hProbability⟩ := actual_uniform_tilt_saddle_probability
  obtain ⟨D,hD,hAfter⟩ := hProbability (1/2) (by norm_num)
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  let S := Real.sqrt (2*Real.pi*B)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let c := 1/(2*S)
  have hc : 0 < c := by dsimp [c];positivity
  let h₀ := max 4 (⌈2*D⌉₊+1)
  refine ⟨c,hc,h₀,by dsimp [h₀];omega,?_⟩
  intro h hh Y hY ρ hρ m hSaddle hvB
  have hh4 : 4 ≤ h := (le_max_left _ _).trans hh
  have hhp : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hhD : 2*D ≤ (h:ℝ) := (Nat.le_ceil (2*D)).trans (by exact_mod_cast (show ⌈2*D⌉₊ ≤ h by dsimp [h₀] at hh;omega))
  have hHalf : D/(h:ℝ) ≤ 1/2 := (div_le_iff₀ hhp).mpr (by linarith)
  have hError := (hAfter h hh4 Y hY ρ ⟨hρ.1,hρ.2.trans_lt hR⟩ m hSaddle).trans hHalf
  have hMass := (abs_le.mp hError).1
  have hρp : 0 < ρ := by linarith [hρ.1]
  have hv := actual_tilt_variance_pos hη hzero Y hY ρ hρp (by linarith [hρ.2])
  have hRoot : 0 < Real.sqrt (2*Real.pi*(h:ℝ)*tiltedVariance Y ρ) := Real.sqrt_pos.mpr (by positivity)
  have hMp : 0 < tiltedSumMass Y ρ h m := by nlinarith
  have hrootbound : Real.sqrt (2*Real.pi*(h:ℝ)*tiltedVariance Y ρ) ≤ Real.sqrt h*S := by
    rw [show 2*Real.pi*(h:ℝ)*tiltedVariance Y ρ=(h:ℝ)*(2*Real.pi*tiltedVariance Y ρ) by ring,
      Real.sqrt_mul (Nat.cast_nonneg h)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hvB (by positivity : 0 ≤ 2*Real.pi)])) (Real.sqrt_nonneg _)
  have hProd := mul_le_mul_of_nonneg_right hrootbound hMp.le
  have hLower : 1 ≤ tiltedSumMass Y ρ h m*(2*S*Real.sqrt h) := by nlinarith
  have hNorm := (div_le_iff₀ (by positivity : 0 < 2*S*Real.sqrt h)).mpr hLower
  convert hNorm using 1
  dsimp [c]
  ring

end WP.V5.FoundationsModerateCentralProof
