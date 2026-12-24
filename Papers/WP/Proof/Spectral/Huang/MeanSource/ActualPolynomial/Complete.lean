import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Transfer
import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.External.Classical.HuangActualCoefficientNorm
import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualSourcePolynomial
open WP.External CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- A true source-facing polynomial transfer supplier. All common cutoff,
coefficient constants and the entire transfer estimate are constructed from
the two precise approved priors on SAME normal B/W/D. The existing polynomial
DATA record is a proved conclusion, never an added hypothesis. -/
theorem actual_source_polynomial_data {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    Nonempty (HuangPolynomialData G H A b) := by
  obtain ⟨C,_hC,hExp⟩ := Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨C0,D0,hC0,hD0,hnorm⟩ := Classical.actual_source_coefficient_norm G H A B W D b
  obtain ⟨L,T,hL,hT,ha,ht,C1,D1,hC1,hD1,htransfer⟩ :=
    polynomial_transfer_from_norm G H A (huangCanonicalCoefficients G H A) C hExp b
      C0 D0 hC0 hD0 hnorm
  exact ⟨{
    length := L
    bound := T
    coefficientBase := C1
    degreeExponent := D1
    length_ge_one := hL
    bound_nonneg := hT
    multiplier_gt_one := ha
    convolution_tests := ht
    coefficientBase_pos := hC1
    degreeExponent_pos := hD1
    transfer := htransfer
  }⟩

end WP.V5.Spectral.ActualSourcePolynomial
