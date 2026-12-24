import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.QuadraticRetainedRecords
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalLeadingCoefficient

noncomputable section
universe u v
namespace WP.V5.Spectral.QuadraticCarrierProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.FirstOrderRecordsProof WP.V5.Spectral.LeadingPantsVolumeProof Finset Real

lemma singleton_block_lengths (p:CarrierPattern 1)(B:p.Block)(x:Fin 1→ℝ)(i:Fin B.val.card) :
    blockLengths B x i=x 0 := by
  change x (B.val.orderEmbOfFin rfl i)=x 0
  exact congrArg x (Fin.eq_zero _)

/-- The native leading volume coefficient on the actual giant boundary.
There is no new model-profile assumption in this lemma. -/
lemma quadratic_leading_profile {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {p:CarrierPattern 1}{R:ℕ}(r:RetainedRecord p 0 2 R)
    (n:ℕ)(hn:2 ≤ n)(x:Fin 1→ℝ)(hx:∀i,0 ≤ x i) :
    localShiftedCoefficient G n 0 1 (n-2) r.val.star.val.card (blockLengths r.val.star x) 0=
      boundaryFactor 0 (x 0) := by
  have hb := singleton_block_card p r.val.star
  have hl := local_leading_coefficient_eq_profile G (n-2) r.val.star.val.card
    (by omega) (blockLengths r.val.star x) (by
      intro i
      rw [singleton_block_lengths]
      exact hx 0)
  rw [show n-2+r.val.star.val.card+1=n by omega] at hl
  apply hl.trans
  simp only [singleton_block_lengths,prod_const,card_univ,Fintype.card_fin,hb,pow_one]

/-- Exact source w(s)=sinh(s/2)/(4*pi^2), with the literal carrier volume
still present. This is one actual record term, not an assumed expectation. -/
theorem quadratic_actual_record_term {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {p:CarrierPattern 1}{R:ℕ}(r:RetainedRecord p 0 2 R)
    (n:ℕ)(hn:2 ≤ n)(x:Fin 1→ℝ)(hx0:0 < x 0) :
    retainedRecordCoefficientTerm G r n 1 x=
      (Nat.choose n 2:ℝ)*wpVolume G 0 3 (carrierBoundaryLengths 2 x)*
        (sinh (x 0/2)/(4*Real.pi^2)) := by
  have hx : ∀i,0 ≤ x i := by
    intro i
    rw [Fin.eq_zero i]
    exact hx0.le
  have hp : p.pairs.card=0 := by rw [singleton_pairs_empty,card_empty]
  have ht := first_order_actual_kernel_term G r (by decide) (quadratic_record_deficit r).le n x
  simp only [hp,Nat.reduceAdd,Nat.reduceSub] at ht
  rw [singleton_jacobian,quadratic_leading_profile G r n hn x hx,
    (boundary_factor_endpoints (x 0)).1,ite_eq_right hx0.ne'] at ht
  calc
    _ = ((Nat.choose n 2:ℝ)*wpVolume G 0 3 (carrierBoundaryLengths 2 x))*
        (x 0/(8*Real.pi^2)*(sinh (x 0/2)/(x 0/2))) := by rw [ht];ring
    _ = _ := by rw [first_order_pants_weight (x 0) hx0]

end WP.V5.Spectral.QuadraticCarrierProof
