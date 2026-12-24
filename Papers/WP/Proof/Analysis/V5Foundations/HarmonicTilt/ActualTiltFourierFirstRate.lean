import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltFourierGap
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltRealTaylor
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.UniformRealFourierCentral
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.UniformRealFourierL1
/-! The actual tilted family discharges every primitive Fourier bound on
one common radius chosen before every compact family and every power. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter MeasureTheory
open scoped Topology

lemma actual_tilt_uniform_fourier_first_rate :
    ∃ R:ℝ,1 < R ∧ ∀a:ℝ,0 < a → ∃D:ℝ,0 < D ∧
      ∀Y∈Icc (0:ℝ) y₀,∀ρ∈Ico a R,∀h:ℕ,4 ≤ h →
        Integrable (fun t:ℝ => |scaledRealFourier (fun u:ℝ => centeredTilt Y ρ u) h t-
          varianceGaussian (tiltedVariance Y ρ) t|) volume ∧
        (∫t:ℝ,|scaledRealFourier (fun u:ℝ => centeredTilt Y ρ u) h t-
          varianceGaussian (tiltedVariance Y ρ) t|) ≤ D/(h:ℝ) := by
  obtain ⟨Rp,hRp,hMoments⟩ := actual_tilt_moment_profile
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  let R := min Rp (1+η/2)
  refine ⟨R,lt_min hRp (by linarith),?_⟩
  intro a ha
  obtain ⟨c,B,M,D3,D4,hc,hB,hM,hD3,hD4,hprofile⟩ := hMoments a ha
  obtain ⟨δ,C,β,hδ,hC,hβ,hcentral⟩ := uniform_real_central_error c B D3 D4 hc hB hD3 hD4
  let δ0 := min δ Real.pi
  have hδ0 : 0 < δ0 := lt_min hδ Real.pi_pos
  have hδ0π : δ0 ≤ Real.pi := min_le_right _ _
  obtain ⟨q,hq,hq1,hgap⟩ := actual_tilt_uniform_gap hη hzero δ0 c hδ0 hδ0π hc
  obtain ⟨D,hD,hL1⟩ := uniform_real_fourier_l1 δ0 C β c q hδ0 hδ0π hC hβ hc hq hq1
  refine ⟨D,hD,?_⟩
  intro Y hY ρ hρ h hh
  have hρpos : 0 < ρ := ha.trans_le hρ.1
  have hρRp : ρ < Rp := hρ.2.trans_le (min_le_left _ _)
  have hρOuter : ρ < 1+η := by have he := hρ.2.trans_le (min_le_right _ _);linarith
  rcases hprofile Y hY ρ ⟨hρ.1,hρRp⟩ with ⟨h0,h1,hVlo,hVup,hμ,h3,h3b,h4,h4b⟩
  apply hL1 (tiltedVariance Y ρ) (fun u:ℝ => centeredTilt Y ρ u) hVlo
    (actual_centered_tilt_continuous_real hη hzero Y hY ρ hρpos hρOuter) _ _ h hh
  · intro j hj t ht
    apply hcentral (tiltedVariance Y ρ) (fun u:ℝ => centeredTilt Y ρ u) hVlo hVup
      (fun u hu => actual_tilt_gaussian_norm hη hzero Y hY ρ hρpos hρOuter c hc.le h0 h1 u hu)
      (fun u => actual_centered_tilt_cubic hη hzero Y hY ρ hρpos hρOuter D3 h3 h3b u)
      (fun u => actual_centered_tilt_real_fourth hη hzero Y hY ρ hρpos hρOuter D4 h4 h4b u)
      j hj t (ht.trans (min_le_left _ _))
  · exact hgap Y hY ρ hρpos hρOuter h0 h1

end WP.V5.FoundationsTiltedSaddleProof
