import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualLimitCoefficients
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialObjects

/-! The canonical expectation coefficients before polynomial transfer. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral
open WP.External Real Polynomial
open CriticalCountProof

/-- Actual same-G inverse-genus limits, defined independently of the former
own unabsorbed theorem. A is kept in the source API; the literal limits only
use the fixed G,H expectations. -/
def huangCanonicalCoefficients {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (_A : HuangCarrierGeometry G H) : HuangCoefficients := actualLimitCoefficients G H

def huangPolynomialRemainder {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry.{u, v, w} G H)
    (b : HuangBump) (g n Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  let f := huangPolynomialTest b (Polynomial.X * p)
  |huangOrbitalExpectation G H g n f ((Q : ℝ) * L) - huangLeadingOrbital f -
    huangCanonicalCoefficients G H A 1 n f / (g : ℝ)|

end WP.V5.Spectral
