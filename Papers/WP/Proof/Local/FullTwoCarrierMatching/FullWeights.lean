import Papers.WP.Proof.Local.FullTwoCarrierMatching.FullInventory
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c∨D.edgeVertex (e,b)=d)
 (hc:D.ConnectedWithin Finset.univ)

/-- ALL full patterns, genera, individual cusp assignments, physical edge
orders and orientations, with b=0 retained. This is an arbitrary WEIGHTED
equality, not a domination obtained by counting the matching inventory. -/
theorem full_weighted_matching_NN
    (w:(Σp:FullSlotPattern (k1+k2),FullMatching D c d p)→ℝ≥0∞):
    (∑L:Fin k1≃CarrierSide D c,∑Q:Fin k2≃CarrierSide D d,
      w ((fullPatternMatchingEquiv D c d hcd hCover hc).symm (L,Q)))=∑'M,w M:=by
  have h:=Equiv.tsum_eq (fullPatternMatchingEquiv D c d hcd hCover hc).symm w
  simpa only [tsum_fintype,Fintype.sum_prod_type] using h

/-- Exactly the same complete equality for arbitrary signed real weights. -/
theorem full_weighted_matching_real
    (w:(Σp:FullSlotPattern (k1+k2),FullMatching D c d p)→ℝ):
    (∑L:Fin k1≃CarrierSide D c,∑Q:Fin k2≃CarrierSide D d,
      w ((fullPatternMatchingEquiv D c d hcd hCover hc).symm (L,Q)))=∑'M,w M:=by
  have h:=Equiv.tsum_eq (fullPatternMatchingEquiv D c d hcd hCover hc).symm w
  simpa only [tsum_fintype,Fintype.sum_prod_type] using h

/-- The precise separate factorial normalization at the TWO original roots.
There is no further factor 2 and no large-genus or nonempty-exterior assumption. -/
theorem full_normalized_weighted_NN
    (w:(Σp:FullSlotPattern (k1+k2),FullMatching D c d p)→ℝ≥0∞):
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑L:Fin k1≃CarrierSide D c,∑Q:Fin k2≃CarrierSide D d,
        w ((fullPatternMatchingEquiv D c d hcd hCover hc).symm (L,Q)))=
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*(∑'M,w M):=
  congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
    (full_weighted_matching_NN D c d hcd hCover hc w)

/-- Signed normalization uses the same exact two-factorial denominator. -/
theorem full_normalized_weighted_real
    (w:(Σp:FullSlotPattern (k1+k2),FullMatching D c d p)→ℝ):
    ((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*
      (∑L:Fin k1≃CarrierSide D c,∑Q:Fin k2≃CarrierSide D d,
        w ((fullPatternMatchingEquiv D c d hcd hCover hc).symm (L,Q)))=
    ((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*(∑'M,w M):=
  congrArg (fun z:ℝ=>((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹*z)
    (full_weighted_matching_real D c d hcd hCover hc w)

include hcd hCover hc in
/-- A genuine ordered physical pair has coefficient EXACTLY one after the
full matching normalization, for every connected admissible cut genus. -/
theorem full_matching_constant_NN
    (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d)(v:ℝ≥0∞):
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑'_:Σp:FullSlotPattern (k1+k2),FullMatching D c d p,v)=v:=by
  rw [←full_weighted_matching_NN D c d hcd hCover hc (fun _=>v)]
  have hsum:(∑_:Fin k1≃CarrierSide D c,∑_:Fin k2≃CarrierSide D d,v)=
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))*v := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      physical_labellings_card D c L,physical_labellings_card D d Q,mul_assoc]
  have hn:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))≠0:=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k1) (by exact_mod_cast Nat.factorial_ne_zero k2)
  have ht:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))≠∞:=by finiteness
  rw [hsum,←mul_assoc,ENNReal.inv_mul_cancel hn ht,one_mul]

end WP.V5.Stage1.FullJointMatching
