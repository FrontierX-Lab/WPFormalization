import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open MeasureTheory Set Real

def repetitionTerm (f W:ℝ→ℝ)(j:ℕ)(ℓ:ℝ) : ℝ :=
  ℓ^2*f (((j+1:ℕ):ℝ)*ℓ)/(2*sinh (((j+1:ℕ):ℝ)*ℓ/2))*W ℓ

def repetitionSeries (f W:ℝ→ℝ)(ℓ:ℝ) : ℝ := ∑'j:ℕ,repetitionTerm f W j ℓ

def repetitionIntegral (f W:ℝ→ℝ) : ℝ := ∫ℓ in Ioi 0,repetitionSeries f W ℓ

end WP.V5.Spectral.RetainedProof
