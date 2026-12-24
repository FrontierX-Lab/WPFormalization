import Papers.WP.Proof.Spectral.Huang.FirstOrderRecords.FirstOrderPrefactor
import Papers.WP.Proof.Spectral.Huang.Nonsimple.RecordCoefficientBounds

noncomputable section
universe u v
namespace WP.V5.Spectral.FirstOrderRecordsProof
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Real

/-- Literal first-order record term, with the exact binomial ambient cusp
label and 1/(8*pi^2) normalization. The remaining leading volume coefficient
is kept ACTUAL: its identification with a pants profile is not presumed. -/
theorem first_order_actual_kernel_term {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)
    (hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1)(n:ℕ)(x:Fin k→ℝ) :
    retainedRecordCoefficientTerm G r n 1 x=
      (Nat.choose n a:ℝ)*p.jacobian x*wpVolume G h (a+k) (carrierBoundaryLengths a x)/
        (8*Real.pi^2)*
      localShiftedCoefficient G n (h+k-(p.pairs.card+1)) 1 (n-a)
        r.val.star.val.card (blockLengths r.val.star x) 0 := by
  have hdelta := (first_order_record_euler r hst hd).2.1
  unfold retainedRecordCoefficientTerm
  rw [hdelta,first_order_record_prefactor G r hst hd,first_order_outside r hst hd,
    first_order_shift r hst hd]
  norm_num only [le_refl,ite_true,pow_one,Nat.sub_self]
  ring

/-- Source model-weight arithmetic on positive physical waists. This does
not claim the still separate Q0/actual-pants identification. -/
theorem first_order_pants_weight (s:ℝ)(hs:0 < s) :
    s/(8*Real.pi^2)*(sinh (s/2)/(s/2))=sinh (s/2)/(4*Real.pi^2) := by
  field_simp [hs.ne',Real.pi_ne_zero]
  ring

end WP.V5.Spectral.FirstOrderRecordsProof
