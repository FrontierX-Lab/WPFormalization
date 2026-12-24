import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantDefinitions
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.Certificate

noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- The original four-series polynomial majorant. Finiteness of the actual
suprema, the four inequalities and the unique analytic four-series solution
are conclusions. Proved using the actual numerical coefficients and the exact four-series system. -/
theorem polynomial_coefficient_four_majorants (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ) (a star : FourSeries),
      PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B0 M a star := by
  exact WP.V5.PolynomialCertificate.Completion.actual_polynomial_coefficient_four_majorants P


end WP.V5.Task2.HigherOrder.Remaining
