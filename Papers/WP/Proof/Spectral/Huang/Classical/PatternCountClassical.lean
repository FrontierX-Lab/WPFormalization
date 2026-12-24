import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.Spectral.Huang.Sublinear.CarrierPatternCount

/-! Independent finite combinatorics only. Huang arXiv:2611.01477v1 p21,
complete paragraph before (3.33): record each matched partner or zero, and
then the least label of each remaining exterior block. The resulting two
functions take values in k+1 labels, giving the displayed bound. No volume,
kernel estimate, integral, ambient-genus or spectral conclusion is included. -/
noncomputable section
namespace WP.V5.Spectral.RetainedProof

theorem classical_carrier_pattern_count (k:ℕ) :
    Fintype.card (CarrierPattern k) ≤ (k+1)^(2*k) :=
  sublinear_carrier_pattern_count k

end WP.V5.Spectral.RetainedProof
