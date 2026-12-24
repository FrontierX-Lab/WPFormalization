import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SignedTrace
import Papers.WP.Proof.Spectral.Huang.Mean.ActualTraceMoment
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicBound
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureLinearBound

/-! Ordinary fixed-surface/scalar inputs, Huang arXiv:2611.01477v1:
Proposition5.1 pp38--40 (full signed-measure proof and normalization read),
Theorem5.3 pp42--44 (trace domination (5.29)), and Proposition5.4 pp45--46
(5.38--5.43), read in full. None contains an expectation or genus estimate.
The literal base test has fixed support[-L,L] while Y_Q changes with Q;
this distinction is precisely why its parabolic bound is linear in Q.
-/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Local.WPSource CriticalMeanProof DetectorProof MeasureTheory Polynomial

theorem base_parabolic_linear (b : HuangBump) (L : ℝ) (hL : 1 ≤ L)
    (ht : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ j : ℕ, 1 ≤ j →
      HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z) :
    ∃ bf : ℝ, 0 ≤ bf ∧ ∀ Q : ℕ, 1 ≤ Q →
      |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ) := by
  obtain ⟨Z,hZ,hTests⟩ := ht
  obtain ⟨_,C,_,hC,_,hBase⟩ :=
    ActualTraceDeterministic.original_parabolic_trace_bounds b L Z hL hZ hTests
  exact ⟨C,hC,hBase⟩

theorem leading_base_bound (b : HuangBump) :
    |huangLeadingOrbital (huangConvolutionTest b 1)| ≤ 6 * huangMultiplierA b := by
  have hX : huangPolynomialTest b (Polynomial.X : Polynomial ℝ) =
      huangConvolutionTest b 1 := by
    simpa only [pow_one] using CriticalCountProof.polynomialTest_X_pow b 1
  rw [← hX]
  exact LeadingMeasure.original_huang_leading_linear_bound b

/-- Theorem5.3(5.29) applied to the actual periodized Abel trace on the same
complete source quotient, not an arbitrary sequence of trace numbers. -/
theorem polynomial_trace_domination {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length ∧
      |actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length| ≤
        huangPolynomialNorm b p *
          actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length := by
  exact polynomial_trace_domination_proved G H A B W b d g n Q hg hn hQ p hdeg X

end WP.V5.Spectral.SharpFirstMoment
