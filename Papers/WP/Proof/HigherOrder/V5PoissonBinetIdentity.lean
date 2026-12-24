import Papers.WP.Proof.Analysis.PoissonNormalizer
import Papers.WP.Proof.Analysis.GammaBinetProof

noncomputable section
namespace WP.HigherOrder.V5
open Set MeasureTheory

lemma poisson_integer_log_binet (k : ℕ) (hk : 1 ≤ k) :
    Real.log (Real.sqrt (2*Real.pi*k)*poissonCenter k) =
      -(∫ t in Ioi (0:ℝ), Real.exp (-(k:ℝ)*t)*
        ((1/(Real.exp t-1)-1/t+1/2)/t)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  rw [←Analysis.poissonNormalizer_nat k hk,Analysis.poissonNormalizer,Real.log_exp]
  have he := Analysis.gammaStirlingLogError_eq_binet k hp
  dsimp [Analysis.gammaStirlingLogError,Analysis.gammaBinetLaplace,Analysis.logGammaMain,
    Analysis.gammaBinetKernel] at he
  rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ 2*Real.pi)] at he
  dsimp [Analysis.poissonLogNormalizer]
  linarith

end WP.HigherOrder.V5
