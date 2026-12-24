import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureIdentity
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace

/-! The literal J.6(v) removed trace after inserting the now-proved leading measure. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w

namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.LeadingMeasure
open MeasureTheory Set Polynomial

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)

/-- The exact geometric removed-trace decomposition with the original finite
signed leading measure. Its geometric trace premise is precisely J.6(i). -/
theorem original_removed_trace_with_leading_measure
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (Q : ℕ) (q : Polynomial ℝ) (L : ℝ)
    (hGeom : actualTrace A B W g n hs X b Q q L =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b q +
        (n : ℝ) * parabolicTerm b q L Q +
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L)) :
    actualRemovedTrace A B W g n hs X b Q q L =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b q +
        (n : ℝ) * parabolicTerm b q L Q +
        (∫ᵛ s, (Polynomial.X * q).eval (s : ℝ) ∂<•originalLeadingMu₀ b) +
        (huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L) -
          huangLeadingOrbital (huangPolynomialTest b (Polynomial.X * q))) +
        (n : ℝ) * (Polynomial.X * q).eval (huangMultiplierA b) /
          (surfaceArea g n * truncationHeight L Q) := by
  rw [actualRemovedTrace, hGeom, original_huang_leading_mu₀_identity b (Polynomial.X * q) (by simp)]
  ring

/-- The original removed trace on the same surface, with the exact
Fourier identity term and the realized signed leading measure. -/
theorem actual_original_removed_trace_with_leading_measure
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) K)
    (Q : ℕ) (q : Polynomial ℝ) (hDeg : (Polynomial.X * q).natDegree ≤ Q) :
    actualRemovedTrace A B W g n hs X b Q q L =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) *
          ActualTraceDeterministic.realSpectralIdentityTerm b q +
        (n : ℝ) * parabolicTerm b q L Q +
        (∫ᵛ s, (Polynomial.X * q).eval (s : ℝ) ∂<•originalLeadingMu₀ b) +
        (huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L) -
          huangLeadingOrbital (huangPolynomialTest b (Polynomial.X * q))) +
        (n : ℝ) * (Polynomial.X * q).eval (huangMultiplierA b) /
          (surfaceArea g n * truncationHeight L Q) := by
  rw [← ActualTraceDeterministic.original_abel_identity_eq_real_spectral]
  exact original_removed_trace_with_leading_measure A B W g n hs X b Q q L
    (actual_original_geometric_trace A B W g n hs X b L K hL hK hTests Q q hDeg)

end WP.V5.AmbientSpectral
