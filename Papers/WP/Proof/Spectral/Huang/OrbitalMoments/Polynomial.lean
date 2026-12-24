import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData
import Papers.WP.Proof.Spectral.Huang.Mean.CorrectionObjects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualOrbitalMoments
open WP WP.External WP.V5.Spectral CriticalMeanSource CriticalMeanProof CriticalCountProof Polynomial

/-- The actual fixed-n characterization already fixes EVERY positive moment
of the second weighted distribution; no selected old coefficient is used. -/
theorem actual_extension_positive_moment {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (E : ActualWeightedExtension G H A b)
    (j : ℕ) (hj : 1 ≤ j) :
    E.functional 3 (fun x => x^(j-1)) - 2 * E.functional 2 (fun x => x^(j-1)) +
      E.functional 1 (fun x => x^(j-1)) = correctionW2 G H A (huangConvolutionTest b j) := by
  have hp : (Polynomial.X : Polynomial ℝ) * Polynomial.X^(j-1) = Polynomial.X^j := by
    rw [← pow_succ']
    congr 1
    omega
  have he (n : ℕ) (hn : 1 ≤ n) : E.functional n (fun x => x^(j-1)) =
      huangCanonicalCoefficients G H A 1 n (huangConvolutionTest b j) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, hp, polynomialTest_X_pow]
      using E.polynomial n hn (Polynomial.X^(j-1))
  rw [he 3 (by decide), he 2 (by decide), he 1 le_rfl]
  rfl

end WP.V5.Spectral.ActualOrbitalMoments
