import Papers.WP.Proof.Spectral.Huang.RecordSource.FixedCarrierCoefficients
import Papers.WP.Proof.Spectral.Huang.RecordSource.CarrierCoefficientVanishing
import Papers.WP.Proof.Spectral.Huang.Identification.ActualCoefficientIdentification

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.CriticalCountProof
  WP.V5.Spectral.CoefficientIdentification Finset

/-- The entire retained coefficient sum is exactly the independently defined
actual orbital coefficient, for EVERY R>=j and valid support cutoff T. This
uses the proved total all-test expansion/uniqueness, not individual-class WP
identities inferred from a total formula. Carrier coefficients in the sum are
now literal R,T-free functionals. -/
theorem source_retained_coefficient_sum {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (n R j:ℕ)(f:HuangTestSpace)(T B:ℝ)(hj:1≤j)(hjR:j≤R)(hf:HuangTest f T B) :
    actualSimpleCoefficient G n R j f+
        ∑q:HuangCarrierTypes T,fixedCarrierCoefficient G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 n j f=
      huangCanonicalCoefficients G H A j n f := by
  have hc := actual_finite_coefficient_eq_canonical G H A n R j f T B hj hjR hf
  unfold actualFiniteOrbitalCoefficient actualNonsimpleCoefficient at hc
  calc
    _ = actualSimpleCoefficient G n R j f+
        ∑q:HuangCarrierTypes T,actualCarrierCoefficient G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 n R j f T := by
      congr 1
      apply sum_congr rfl
      intro q _hq
      exact (carrier_coefficient_eq_fixed G A q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 n R j f T B hf hj hjR).symm
    _ = _ := hc
end WP.V5.Spectral.RecordsProof
