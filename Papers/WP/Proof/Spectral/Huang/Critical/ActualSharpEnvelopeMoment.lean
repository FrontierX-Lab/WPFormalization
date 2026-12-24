import Papers.WP.Proof.Spectral.Huang.FirstMoment.FirstMomentComplete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Monomial
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w

namespace WP.V5.Spectral.CriticalMeanProof

open WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open SharpFirstMoment DetectorProof Filter MeasureTheory
open scoped _root_.Topology

/-- The actual critical cusp envelope supplies the sharp first moment for
every cutoff degree, including the polynomial and absolute orbital bounds.
The genus threshold is selected independently of the cutoff. -/
theorem actual_critical_envelope_sharp_first_moment {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) :
    ∃ (d : HuangPolynomialData G H A b) (I J bf : ℝ),
      FirstMomentTarget G H A b d I J bf ∧
      ∀ (M : ℝ), 0 < M → ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q)
        (_hcritical : (n + 1 : ℝ) ≤ M * Real.sqrt g),
        ∃ hg : 3 ≤ g,
          (Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega)
            X b Q 1 d.length) (wpProbability G g n) ∧
          (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega)
            X b Q 1 d.length ∂wpProbability G g n) ≤
              firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
          ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
            Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega)
              X b Q p d.length) (wpProbability G g n) ∧
            Integrable (fun X => huangPrimitiveOrbital H X
              (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length))
              (wpProbability G g n) ∧
            (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
              ((Q : ℝ) * d.length)| ∂wpProbability G g n) ≤
                huangPolynomialNorm b p *
                  (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
                    (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I +
                    (n : ℝ) * J * (Q : ℝ) ^ 2) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨I, J, bf, hsharp⟩ := sharp_first_moment_complete G H A b d
  refine ⟨d, I, J, bf, hsharp, ?_⟩
  intro M hM
  have hmoment := hsharp.2.2.2.2.2
  have hbase := NormalSourceMean.critical_actual_base_orbital_bound G H A B W D b d M hM
  have hlarge := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually (eventually_ge_atTop (M ^ 2))
  filter_upwards [hbase, hlarge, eventually_ge_atTop (3 : ℕ)] with g hbaseg hgM hg
  intro n Q hn hQ hcritical
  have hsqrt : M ≤ Real.sqrt (g : ℝ) := by
    by_contra! hl
    have hp := mul_pos (sub_pos.mpr hl)
      (add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg (g : ℝ)))
    nlinarith only [hp, hgM, Real.sq_sqrt (Nat.cast_nonneg g)]
  have hng : n ≤ g := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (g : ℝ))
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg g)] at hmul
    exact_mod_cast (show (n : ℝ) ≤ g by linarith [hcritical.trans hmul])
  have horb : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) := by
    simpa [huangOrbitalRemainder] using hbaseg n hcritical
  exact ⟨hg, hmoment B W g n Q hg hn hng hQ horb⟩

end WP.V5.Spectral.CriticalMeanProof
