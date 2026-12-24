import Papers.WP.Proof.Analysis.HarmonicTaylor
/-! Actual exponential tilting of the same harmonic probability weights. -/
noncomputable section
namespace WP.V5.Task2.Foundations
def harmonicTiltMean (Y ρ : ℝ) : ℝ :=
  (ρ:ℝ)*(deriv (harmonicPGF Y) ρ / harmonicPGF Y ρ).re

end WP.V5.Task2.Foundations
namespace WP.V5.FoundationsTiltedSaddleProof
open WP
def tiltedNormalizer (Y ρ:ℝ) : ℝ := (harmonicPGF Y ρ).re
def tiltedMass (Y ρ:ℝ) (m:ℕ) : ℝ := harmonicMass Y m*ρ^m/tiltedNormalizer Y ρ
def tiltedPGF (Y ρ:ℝ) (z:ℂ) : ℂ := harmonicPGF Y ((ρ:ℂ)*z)/harmonicPGF Y ρ
end WP.V5.FoundationsTiltedSaddleProof
