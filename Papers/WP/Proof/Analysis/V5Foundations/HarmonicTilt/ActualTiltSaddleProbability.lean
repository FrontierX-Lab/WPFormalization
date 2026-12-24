import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltFourierFirstRate
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltCoefficientFourier
/-! The actual centered tilted lattice coefficient has the complete uniform
relative Gaussian estimate at its exact saddle. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter MeasureTheory
open scoped Topology

lemma actual_uniform_tilt_saddle_probability :
    ∃ R:ℝ,1 < R ∧ ∀a:ℝ,0 < a → ∃C:ℝ,0 < C ∧
      ∀h:ℕ,4 ≤ h → ∀Y∈Icc (0:ℝ) y₀,∀ρ∈Ico a R,∀m:ℕ,
        harmonicTiltMean Y ρ=(m:ℝ)/(h:ℝ) →
        |Real.sqrt (2*Real.pi*h*tiltedVariance Y ρ)*tiltedSumMass Y ρ h m-1| ≤ C/(h:ℝ) := by
  obtain ⟨Rf,hRf,hFirst⟩ := actual_tilt_uniform_fourier_first_rate
  obtain ⟨Rp,hRp,hMoments⟩ := actual_tilt_moment_profile
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  let R := min Rf (min Rp (1+η/2))
  refine ⟨R,lt_min hRf (lt_min hRp (by linarith)),?_⟩
  intro a ha
  obtain ⟨D,hD,hRate⟩ := hFirst a ha
  obtain ⟨c,B,M,D3,D4,hc,hB,hM,hD3,hD4,hProfile⟩ := hMoments a ha
  let C := Real.sqrt (2*Real.pi*B)*D/(2*Real.pi)+1
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro h hh Y hY ρ hρ m hS
  have hhpos : 0 < h := by omega
  have hhp : (0:ℝ) < h := by exact_mod_cast hhpos
  have hρpos : 0 < ρ := ha.trans_le hρ.1
  have hρRf : ρ < Rf := hρ.2.trans_le (min_le_left _ _)
  have hρOther : ρ < min Rp (1+η/2) := hρ.2.trans_le (min_le_right _ _)
  have hρRp : ρ < Rp := hρOther.trans_le (min_le_left _ _)
  have hρOuter : ρ < 1+η := by have he := hρOther.trans_le (min_le_right _ _);linarith
  have hData := hProfile Y hY ρ ⟨hρ.1,hρRp⟩
  have hv : 0 < tiltedVariance Y ρ := hc.trans_le hData.2.2.1
  have hvB : tiltedVariance Y ρ ≤ B := hData.2.2.2.1
  let f : ℝ→ℂ := fun u => centeredTilt Y ρ u
  let v := tiltedVariance Y ρ
  let S := Real.sqrt (2*Real.pi*v)
  have hSp : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hfI := scaledRealFourier_integrable f (actual_centered_tilt_continuous_real hη hzero Y hY ρ hρpos hρOuter) h
  have hgI := varianceGaussian_integrable v hv
  have hError := hRate Y hY ρ ⟨hρ.1,hρRf⟩ h hh
  have hIntegral : |∫t:ℝ,scaledRealFourier f h t-varianceGaussian v t| ≤ D/(h:ℝ) := by
    have he := norm_integral_le_integral_norm (μ:=volume) (fun t:ℝ => scaledRealFourier f h t-varianceGaussian v t)
    simp only [Real.norm_eq_abs] at he
    exact he.trans hError.2
  have hMass := actual_tilt_saddle_scaled_fourier hη hzero Y hY ρ hρpos hρOuter h m hhpos hS
  have hGauss := varianceGaussian_normalized_integral v hv
  have hDiff : Real.sqrt (h:ℝ)*tiltedSumMass Y ρ h m-1/S=
      (2*Real.pi)⁻¹*(∫t:ℝ,scaledRealFourier f h t-varianceGaussian v t) := by
    rw [hMass,←hGauss,integral_sub hfI hgI]
    ring
  have hp : 0 < 2*Real.pi := by positivity
  have hAbs : |Real.sqrt (h:ℝ)*tiltedSumMass Y ρ h m-1/S| ≤ D/(2*Real.pi*(h:ℝ)) := by
    rw [hDiff,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    calc
      _ ≤ (2*Real.pi)⁻¹*(D/(h:ℝ)) := mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr hp.le)
      _ = _ := by ring
  have hroot : Real.sqrt (2*Real.pi*(h:ℝ)*v)=Real.sqrt (h:ℝ)*S := by
    rw [show 2*Real.pi*(h:ℝ)*v=(h:ℝ)*(2*Real.pi*v) by ring,Real.sqrt_mul (Nat.cast_nonneg h)]
  have hid : S*(Real.sqrt (h:ℝ)*tiltedSumMass Y ρ h m-1/S)=
      Real.sqrt (2*Real.pi*(h:ℝ)*v)*tiltedSumMass Y ρ h m-1 := by
    rw [hroot]
    field_simp
  have hSbound : S ≤ Real.sqrt (2*Real.pi*B) := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hvB hp.le])
  calc
    _ = S*|Real.sqrt (h:ℝ)*tiltedSumMass Y ρ h m-1/S| := by rw [←hid,abs_mul,abs_of_pos hSp]
    _ ≤ S*(D/(2*Real.pi*(h:ℝ))) := mul_le_mul_of_nonneg_left hAbs hSp.le
    _ ≤ Real.sqrt (2*Real.pi*B)*(D/(2*Real.pi*(h:ℝ))) := mul_le_mul_of_nonneg_right hSbound (by positivity)
    _ = (Real.sqrt (2*Real.pi*B)*D/(2*Real.pi))/(h:ℝ) := by ring
    _ ≤ C/(h:ℝ) := div_le_div_of_nonneg_right (by dsimp [C];linarith) hhp.le

end WP.V5.FoundationsTiltedSaddleProof
