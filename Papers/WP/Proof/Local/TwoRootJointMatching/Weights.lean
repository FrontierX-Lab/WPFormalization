import Papers.WP.Proof.Local.TwoRootJointMatching.Injection
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Genuine joint matching domination and the TWO separate physical label
factorials. No full-aut/r! or leading-product identity is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.JointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)
  (he : WP.V5.SlotQuotient.HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hConn : D.ConnectedWithin Finset.univ)
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)

include hcd he hConn hCover in
/-- Arbitrary NN weight on the same WHOLE joint matching universe; the
inequality follows from the actual inverse, not an assumed count bound. -/
theorem weighted_joint_matching_sum_le
    (weight : (Σp : SlotPattern (k1+k2),NormalMatching D c d p)→ℝ≥0∞) :
    (∑L : Fin k1≃CarrierSide D c,∑Q : Fin k2≃CarrierSide D d,
      weight (allJointMatchingOfLabs D c d hcd L Q he hConn hCover))≤∑'M,weight M:=by
  have h:=ENNReal.tsum_comp_le_tsum_of_injective
    (actual_joint_matching_injective (k1:=k1) (k2:=k2) D c d hcd he hConn hCover) weight
  simpa only [tsum_fintype,Fintype.sum_prod_type] using h

/-- Exactly the two independent root factorials, with all original loops
and seam germs still present in the labels. Includes either empty slot set. -/
theorem physical_label_pair_value
    (L : Fin k1≃CarrierSide D c) (Q : Fin k2≃CarrierSide D d) (v : ℝ≥0∞) :
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
      (∑_Lc : Fin k1≃CarrierSide D c,∑_Ld : Fin k2≃CarrierSide D d,v)=v:=by
  have hsum : (∑_Lc : Fin k1≃CarrierSide D c,∑_Ld : Fin k2≃CarrierSide D d,v)=
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))*v:=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      physical_labellings_card D c L,physical_labellings_card D d Q,mul_assoc]
  have hn : ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))≠0:=by
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k1) (by exact_mod_cast Nat.factorial_ne_zero k2)
  have ht : ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))≠∞:=by finiteness
  rw [hsum,←mul_assoc,ENNReal.inv_mul_cancel hn ht,one_mul]

include hcd he hConn hCover in
/-- Joint domination retains 1/(k1! k2!) exactly; it does not use the
incorrect combined 1/(k1+k2)! and introduces no seam factor2. -/
theorem normalized_weighted_joint_matching_sum_le
    (weight : (Σp : SlotPattern (k1+k2),NormalMatching D c d p)→ℝ≥0∞) :
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
      (∑L : Fin k1≃CarrierSide D c,∑Q : Fin k2≃CarrierSide D d,
        weight (allJointMatchingOfLabs D c d hcd L Q he hConn hCover))≤
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*(∑'M,weight M):=
by
  gcongr
  exact weighted_joint_matching_sum_le D c d hcd he hConn hCover weight

end WP.V5.Stage1.JointMatching
