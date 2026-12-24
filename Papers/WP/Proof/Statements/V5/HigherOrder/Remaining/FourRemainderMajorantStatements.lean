import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantDefinitions
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.Certificate

noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- The true polynomial remainder system and the coefficient system share one
actual hierarchy, one complex domain and one weight M. All errors are suprema
over the entire state space, so both weight regions and invalid degrees are
included. No remainder bound is assumed. Proved using the actual polynomial remainder theorem and literal resolvent. -/
theorem polynomial_remainder_four_majorants (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ)
      (coeff star err : FourSeries) (Cex b δ0 A0 Crem Brem : ℝ),
      PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B0 M coeff star ∧
      0 < b ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ B0*δ0 < 1/2 ∧ 0 < A0 ∧
      0 < Crem ∧ 0 < Brem ∧ ExactFactorControl P M δ0 Cex ∧
      RepresentsRemainderSup P M err ∧
      (∀ row, PowerSeries.constantCoeff (err row) = 0) ∧
      let V := knownAndExactMajorant Cex C B0
      let Rstar := scalarErrorMajorant V b δ0 A0
      RemainderFourInequalities err V b δ0 ∧
      PowerSeries.constantCoeff (errorKernelE V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelH V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelG V b) = 0 ∧
      seriesLE (totalErrorSeries err)
        (PowerSeries.C A0*errorForcing V b δ0+
          PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b)*totalErrorSeries err) ∧
      SeriesAnalyticNearZero Rstar ∧
      (∀ L, 0 ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L (totalErrorSeries err) ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L Rstar ≤ Crem*Brem^L) := by
  exact WP.V5.PolynomialRemainder.polynomial_remainder_four_majorants_proof P


end WP.V5.Task2.HigherOrder.Remaining
