import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyWeights

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hRoots:∀v:Fin D.components,v=c∨v=d)

include hRoots in
/-- If the two roots are the whole original vertex set, every genuine
physical labelling has empty exterior; this is proved from incidence. -/
theorem completeJointPattern_empty_of_roots
    (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d):
    (completeJointPattern D c d hcd L Q).blocks=∅ := by
  change blocks (contractedCut D c d hcd) (contractedRoot D c d hcd) (combinedLab D c d hcd L Q)=∅
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨v,hv,_⟩:=Finset.mem_image.mp hb
  obtain ⟨hvne,⟨i,hi⟩⟩:=(mem_outsideVertices _ _ _ v).mp hv
  have hvi:oppositeVertex _ _ _ i=v:=(mem_outerFiber _ _ _ v i).mp hi
  exact hvne (hvi.symm.trans
    ((contractVertex_eq_root_iff D c d hcd (D.edgeVertex _)).mpr (hRoots _)))

/-- Erasing the now-proved empty-branch proposition loses no physical data. -/
def emptyPhysicalAllEquiv:
    EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd≃
      ((Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)) where
  toFun:=Subtype.val
  invFun PQ:=⟨PQ,completeJointPattern_empty_of_roots D c d hcd hRoots PQ.1 PQ.2⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=rfl

variable (hc:D.ConnectedWithin Finset.univ)

/-- Exact complete b=0 inventory versus ALL original ordered physical root
labels; no vertex-count cutoff or extra root interchange is introduced. -/
def emptyCompleteAllMatchingEquiv:
    (Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)≃
      ((Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)):=
  (emptyCompleteMatchingEquiv D c d hcd hc).trans (emptyPhysicalAllEquiv D c d hcd hRoots)

include hcd hRoots hc in
/-- Exactly one physical ordered pair after 1/(k1!k2!), also in b=0. -/
theorem empty_matching_constant_NN
    (L:Fin k1≃CarrierSide D c)(Q:Fin k2≃CarrierSide D d)(v:ℝ≥0∞):
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑'_:Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property,v)=v := by
  have h:=Equiv.tsum_eq (emptyCompleteAllMatchingEquiv (k1:=k1) (k2:=k2) D c d hcd hRoots hc).symm (fun _=>v)
  have hs:(∑_:Fin k1≃CarrierSide D c,∑_:Fin k2≃CarrierSide D d,v)=
      ∑'_:Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property,v:=by
    simpa only [tsum_fintype,Fintype.sum_prod_type] using h
  rw [←hs]
  have hsum:(∑_:Fin k1≃CarrierSide D c,∑_:Fin k2≃CarrierSide D d,v)=
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))*v := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      WP.V5.Local.CutSlot.physical_labellings_card D c L,
      WP.V5.Local.CutSlot.physical_labellings_card D d Q,mul_assoc]
  have hn:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))≠0:=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k1) (by exact_mod_cast Nat.factorial_ne_zero k2)
  have ht:((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))≠∞:=by finiteness
  rw [hsum,←mul_assoc,ENNReal.inv_mul_cancel hn ht,one_mul]

end WP.V5.Stage1.FullJointMatching
