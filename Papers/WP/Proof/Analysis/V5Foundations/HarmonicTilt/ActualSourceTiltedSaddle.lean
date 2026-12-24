import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltSaddleProbability
/-! The complete original H19 saddle-point statement for the actual kernel. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter MeasureTheory
open scoped Topology

lemma actual_tilt_coefficient_relative_identity {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (h m:ℕ) (hh:0 < h) :
    harmonicCoeff Y h m/((barH Y ρ).re⁻¹^h*ρ⁻¹^m/Real.sqrt (2*Real.pi*h*tiltedVariance Y ρ))=
      Real.sqrt (2*Real.pi*h*tiltedVariance Y ρ)*tiltedSumMass Y ρ h m := by
  have hH := (actual_barH_tilt_positive hη hzero Y hY ρ hρ hρR).1
  have hv := actual_tilt_variance_pos hη hzero Y hY ρ hρ hρR
  have hhp : (0:ℝ) < h := by exact_mod_cast hh
  have hs : 0 < Real.sqrt (2*Real.pi*h*tiltedVariance Y ρ) := Real.sqrt_pos.mpr (by positivity)
  rw [tiltedSumMass_eq_harmonicCoeff hη hzero Y hY ρ hρ hρR]
  simp only [inv_pow]
  field_simp [hH.ne',hρ.ne',hs.ne']

/-- Exact printed logarithmic-derivative dictionary on the same actual zero-free family. -/
lemma actual_tilt_source_mean_identification {η:ℝ}
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    harmonicTiltMean Y ρ= -ρ*(deriv (barH Y) ρ/barH Y ρ).re := by
  have hH := hzero Y hY (ρ:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ];exact hρR.le)
  have hH1 := barH_zero_free_unit Y hY 1 (by norm_num)
  have hd := ((hasDerivAt_const (ρ:ℂ) (barH Y 1)).div ((barH_differentiable Y) ρ).hasDerivAt hH).deriv
  change deriv (harmonicPGF Y) ρ=(0*barH Y ρ-barH Y 1*deriv (barH Y) ρ)/(barH Y ρ)^2 at hd
  have he : deriv (harmonicPGF Y) ρ/harmonicPGF Y ρ= -(deriv (barH Y) ρ/barH Y ρ) := by
    rw [hd,harmonicPGF]
    field_simp [hH,hH1]
    ring
  unfold harmonicTiltMean
  rw [he,Complex.neg_re]
  ring

theorem harmonic_tilted_saddle_proved :
    ∃ R : ℝ, 1 < R ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b < R →
      ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
        ∀ Y ∈ Icc (0:ℝ) y₀, ∀ ρ ∈ Icc a b, ∀ m : ℕ,
          harmonicTiltMean Y ρ = (m:ℝ)/(h:ℝ) →
          0 < ρ*deriv (harmonicTiltMean Y) ρ ∧
          |harmonicCoeff Y h m /
            (((barH Y ρ).re)⁻¹^h * ρ⁻¹^m /
              Real.sqrt (2*Real.pi*h*ρ*deriv (harmonicTiltMean Y) ρ)) - 1| ≤ C/(h:ℝ) := by
  obtain ⟨Rp,hRp,hProbability⟩ := actual_uniform_tilt_saddle_probability
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  refine ⟨min Rp (1+η/2),lt_min hRp (by linarith),?_⟩
  intro a b ha hab hb
  obtain ⟨C,hC,hAfter⟩ := hProbability a ha
  refine ⟨C,hC,4,by omega,?_⟩
  intro h hh Y hY ρ hρ m hS
  have hhpos : 0 < h := by omega
  have hρpos : 0 < ρ := ha.trans_le hρ.1
  have hρFinal : ρ < min Rp (1+η/2) := hρ.2.trans_lt hb
  have hρRp : ρ < Rp := hρFinal.trans_le (min_le_left _ _)
  have hρOuter : ρ < 1+η := by have he := hρFinal.trans_le (min_le_right _ _);linarith
  have hv := actual_tilt_variance_pos hη hzero Y hY ρ hρpos hρOuter
  have hveq := actual_tilt_variance_eq_slope hη hzero Y hY ρ hρpos hρOuter
  refine ⟨by rw [←hveq];exact hv,?_⟩
  have harg : 2*Real.pi*h*ρ*deriv (harmonicTiltMean Y) ρ=2*Real.pi*h*tiltedVariance Y ρ := by
    rw [hveq]
    ring
  rw [harg,actual_tilt_coefficient_relative_identity hη hzero Y hY ρ hρpos hρOuter h m hhpos]
  exact hAfter h hh Y hY ρ ⟨hρ.1,hρRp⟩ m hS

end WP.V5.FoundationsTiltedSaddleProof
