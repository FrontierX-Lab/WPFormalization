import Papers.WP.Proof.Analysis.V5Foundations.HarmonicModerate.ActualModerateCentralLower
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualSourceTiltedSaddle
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualSourceHarmonicGaussian
import Papers.WP.Proof.Analysis.HarmonicCentral
import Papers.WP.Proof.Analysis.HarmonicStrongRatio
import Papers.WP.Proof.Analysis.HarmonicLaw

/-! Missing uniform harmonic-law statement components for v5 Task2. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter Asymptotics
open scoped Topology BigOperators

/-- Blueprint v5:eq:H18. This absolute Gaussian normalization is stronger
than the existing ratio of two nearby lattice masses. Displacement is bounded
before the constants, while the parameter remains uniform. -/
theorem harmonic_bounded_displacement_gaussian (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ m : ℕ, |(m:ℝ)-3*(h:ℝ)/2| ≤ B →
        |WP.harmonicSumMass Y h m /
          (Real.exp (-((m:ℝ)-3*(h:ℝ)/2)^2/(2*(h:ℝ)*harmonicVariance Y)) /
            Real.sqrt (2*Real.pi*h*harmonicVariance Y)) - 1| ≤ C/(h:ℝ) := by
  exact WP.V5.FoundationsHarmonicGaussianProof.harmonic_bounded_displacement_gaussian_proved B hB

/-- Blueprint v5:eq:H19. The same analytic tilting interval is chosen first;
constants may depend on a fixed compact subinterval, never on Y,h,m or ρ.
The saddle relation is stated explicitly and no tilted law is assumed. -/
theorem harmonic_tilted_saddle :
    ∃ R : ℝ, 1 < R ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b < R →
      ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
        ∀ Y ∈ Icc (0:ℝ) y₀, ∀ ρ ∈ Icc a b, ∀ m : ℕ,
          harmonicTiltMean Y ρ = (m:ℝ)/(h:ℝ) →
          0 < ρ*deriv (harmonicTiltMean Y) ρ ∧
          |harmonicCoeff Y h m /
            (((barH Y ρ).re)⁻¹^h * ρ⁻¹^m /
              Real.sqrt (2*Real.pi*h*ρ*deriv (harmonicTiltMean Y) ρ)) - 1| ≤ C/(h:ℝ) := by
  exact WP.V5.FoundationsTiltedSaddleProof.harmonic_tilted_saddle_proved

/-- Blueprint v5:eq:H20. A single small proportional displacement interval
and constants work for every parameter and every allowed integer argument. -/
theorem harmonic_moderate_central_lower :
    ∃ c₀ c C : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀, ∀ Y ∈ Icc (0:ℝ) y₀, ∀ m : ℕ,
        0 ≤ 3*(h:ℝ)/2-(m:ℝ) → 3*(h:ℝ)/2-(m:ℝ) ≤ c₀*h →
          c/Real.sqrt h*Real.exp (-C*(3*(h:ℝ)/2-(m:ℝ))^2/(h:ℝ)) ≤
            WP.harmonicSumMass Y h m := by
  exact WP.V5.FoundationsModerateCentralProof.harmonic_moderate_central_lower_proved

end WP.V5.Task2.Foundations
