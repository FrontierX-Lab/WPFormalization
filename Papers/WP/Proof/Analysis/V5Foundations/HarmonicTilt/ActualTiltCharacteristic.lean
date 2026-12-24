import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltMomentProfile
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.RealTrigonometricCubic
/-! The centered characteristic of the same actual tilted law. Every series
and normalization below is derived from the actual analytic harmonic PGF. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

def centeredTilt (Y ρ:ℝ) (u:ℂ) : ℂ :=
  Complex.exp (-(harmonicTiltMean Y ρ:ℂ)*u*Complex.I)*tiltedPGF Y ρ (Complex.exp (u*Complex.I))

lemma actual_centered_tilt_hasSum {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) (t:ℝ) :
    HasSum (fun n:ℕ => (tiltedMass Y ρ n:ℂ)*Complex.exp ((((n:ℝ)-harmonicTiltMean Y ρ)*t:ℝ)*Complex.I))
      (centeredTilt Y ρ t) := by
  have hs := (actual_tilt_hasSum hη hzero Y hY ρ hρ hρR (Complex.exp ((t:ℂ)*Complex.I))
    (by rw [Complex.norm_exp_ofReal_mul_I])).mul_left (Complex.exp (-(harmonicTiltMean Y ρ:ℂ)*(t:ℂ)*Complex.I))
  change HasSum _ (centeredTilt Y ρ t) at hs
  convert hs using 1
  ext n
  rw [←Complex.exp_nat_mul,mul_left_comm,←Complex.exp_add]
  congr 2
  push_cast
  ring

lemma actual_centered_tilt_norm_le_one {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) (t:ℝ) :
    ‖centeredTilt Y ρ t‖ ≤ 1 := by
  have hQ := actual_tilt_law hη hzero Y hY ρ hρ hρR
  apply (actual_centered_tilt_hasSum hη hzero Y hY ρ hρ hρR t).norm_le_of_bounded hQ.2
  intro n
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hQ.1 n),Complex.norm_exp_ofReal_mul_I,mul_one]

lemma actual_centered_tilt_continuous_real {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    Continuous (fun t:ℝ => centeredTilt Y ρ t) := by
  have hmap : Continuous (fun t:ℝ => (ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I)) := by fun_prop
  have hmem (t:ℝ) (_:t∈(univ:Set ℝ)) : (ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I)∈Metric.closedBall 0 (1+η) := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hρR.le
  have hF : Continuous (fun t:ℝ => harmonicPGF Y ((ρ:ℂ)*Complex.exp ((t:ℂ)*Complex.I))) :=
    continuousOn_univ.mp ((harmonicPGF_diffOn hη hzero Y hY).continuousOn.comp hmap.continuousOn hmem)
  have hPhase : Continuous (fun t:ℝ => Complex.exp (-(harmonicTiltMean Y ρ:ℂ)*(t:ℂ)*Complex.I)) := by fun_prop
  exact hPhase.mul (hF.div_const _)

lemma actual_centered_tilt_mean_zero {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) :
    HasSum (fun n:ℕ => ((n:ℝ)-harmonicTiltMean Y ρ)*tiltedMass Y ρ n) 0 := by
  have h0 := (actual_tilt_law hη hzero Y hY ρ hρ hρR).2
  have h1 := actual_tilt_mean_hasSum hη hzero Y hY ρ hρ hρR
  convert h1.sub (h0.mul_left (harmonicTiltMean Y ρ)) using 1
  · ext n;ring
  · ring

end WP.V5.FoundationsTiltedSaddleProof
