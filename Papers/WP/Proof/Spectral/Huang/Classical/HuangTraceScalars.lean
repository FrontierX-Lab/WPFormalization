import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelIdentityBound
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicBound
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.PolynomialRemainderBound

/-! Independently established actual-surface inputs, not the raw expected-count
aggregate. Primary: Huang arXiv:2611.01477v1, printed pp38–47,49–50,57.
The complete §5.1–5.5 text and Proposition6.12 proof were read locally.
Normal source B/W supplies the SAME complete finite-area surface and actual
labelled width-one cusp atlas missing from the older numeric-only template.
No expectation, critical genus estimate, polynomial transfer or spectral law
is assumed below. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.DetectorProof
open WP.External WP.V5.Local.WPSource Set MeasureTheory Real Polynomial
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B)

/-- Huang Theorem5.3, equations5.26/5.44, only: the exact geometric integral
at one common literal cutoff, with the normalized constant eigenfunction removed. -/
theorem exact_removed_trace (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _=>0)) :
    actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length =
      (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
      (n:ℝ)*parabolicTerm b p d.length Q+
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*d.length)-
      (1-(n:ℝ)/(surfaceArea g n*truncationHeight d.length Q))*(Polynomial.X*p).eval (huangMultiplierA b) := by
  unfold actualRemovedTrace
  rw [show actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length =
      WP.V5.AmbientSpectral.geometricCutoffTrace A.ambient B W g n
        (by unfold WP.Stable; omega) X b Q p d.length from rfl,
    WP.V5.AmbientSpectral.actual_original_geometric_trace A.ambient B W g n
      (by unfold WP.Stable; omega) X b d.length d.bound (zero_le_one.trans d.length_ge_one)
        d.bound_nonneg d.convolution_tests Q p hdeg]

/-- Huang Proposition5.1 and Proposition5.4: only the three scalar bounds,
for the literal Abel expressions and real-axis quotient norm. -/
theorem deterministic_trace_scalars (b : HuangBump) (L : ℝ) (hL : 1 ≤ L)
    (ht : ∃ B:ℝ,0 ≤ B ∧ ∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) :
    ∃ I J M : ℝ,0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ M ∧
      ∀(Q:ℕ)(p:Polynomial ℝ),1 ≤ Q → (Polynomial.X*p).natDegree ≤ Q →
        |identityTerm b p| ≤ I*realPolynomialNorm p ∧
        |parabolicTerm b p L Q| ≤ J*(Q:ℝ)^2*realPolynomialNorm p ∧
        |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p))-
          (Polynomial.X*p).eval (huangMultiplierA b)| ≤ M*realPolynomialNorm p := by
  obtain ⟨B₀,hB₀,hTests⟩ := ht
  obtain ⟨I,hI,hIdentity⟩ := ActualTraceDeterministic.original_abel_identity_bound b
  obtain ⟨J,_,hJ,_,hParabolic,_⟩ :=
    ActualTraceDeterministic.original_parabolic_trace_bounds b L B₀ hL hB₀ hTests
  refine ⟨I,J,5,hI,hJ,by norm_num,?_⟩
  intro Q p hQ hDeg
  exact ⟨hIdentity p,hParabolic Q p hQ hDeg,
    LeadingMeasure.original_leading_polynomial_remainder_bound b p⟩

end WP.V5.Spectral.DetectorProof
