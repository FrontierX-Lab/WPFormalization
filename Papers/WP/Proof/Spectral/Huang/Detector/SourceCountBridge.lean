import Papers.WP.Proof.Spectral.Huang.Detector.ActualRawCount
noncomputable section
universe u v w
namespace WP.V5.Spectral
open WP.External Real Polynomial MeasureTheory

def huangSurfaceArea (g n : ℕ) : ℝ := 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))
def huangTruncationHeight (L : ℝ) (Q : ℕ) : ℝ := 3 * exp (L * (Q : ℝ))

/-- Source-shaped complete raw count, adding precisely the ordinary SAME-source
and actual labelled cusp dictionary missing from the numeric-only old template. -/
theorem huang_classical_raw_count_detector_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0 < ε) (hquarter : ε < 1 / 4) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∃ p : ℕ → Polynomial ℝ,
        (∀ Q : ℕ, Q₀ ≤ Q → (Polynomial.X * p Q).natDegree ≤ Q ∧ HuangPolynomialBound b (p Q) C) ∧
        ∀ g n Q : ℕ, 3 ≤ g → 1 ≤ n → Q₀ ≤ Q →
          Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
          huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤
            C * (((g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2) * exp (-κ * Q) +
              (n + 1 : ℝ) ^ 2 / (g : ℝ) +
              huangPolynomialRemainder G H A b g n Q (p Q) d.length +
              (n : ℝ) / (huangSurfaceArea g n * huangTruncationHeight d.length Q)) := by
  exact DetectorProof.huang_raw_count_detector_proved G H A B W S R b d ε hε hquarter
end WP.V5.Spectral
