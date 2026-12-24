import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Terms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))







open WP.Critical WP.V5.Stage1.PairSigned WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.PairHistogram

open WP.V5.Stage1.PairUncappedHist WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.TwoRootSkeleton
private theorem normalized_four_parts (C J:ℝ≥0∞)(s:ℝ)(A B D E:ℝ≥0∞)
    (he:s=A.toReal-B.toReal-D.toReal+E.toReal):
    C.toReal*(s*J.toReal)=(C*(A*J)).toReal-(C*(B*J)).toReal-
      (C*(D*J)).toReal+(C*(E*J)).toReal:=by
  simp only [ENNReal.toReal_mul]
  rw [he]
  ring

include hF in
theorem printed_signed_term_parts (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(i:PrintedIndex n k1 k2)(y:PositiveLengths (edgeCount i)):
    printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y=
      (printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y).toReal-
      (printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q) i y).toReal-
      (printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q i y).toReal+
      (printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q) i y).toReal:=by
  cases i with
  | inl t=>
    let p:=t.1
    let h:=t.2.1
    let a:=t.2.2.val
    by_cases ht:ExteriorTypes p h a tg ta
    · by_cases hc:(∀v,WP.Stable (h v) ((twoRootSkeleton p (Equiv.refl _)).degree v+a v)) ∧
          (twoRootSkeleton p (Equiv.refl _)).Connected ∧
          (∑v,h v)+Fintype.card p.Edge+1=g+(Fintype.card (Vertex p)+1)
      · simp only [printedSignedTerm,printedNNTerm,uncappedHistogramKernel,show ExteriorTypes t.1 t.2.1 t.2.2.val tg ta from ht,
          show (∀v,WP.Stable (t.2.1 v) ((twoRootSkeleton t.1 (Equiv.refl _)).degree v+t.2.2.val v)) ∧
            (twoRootSkeleton t.1 (Equiv.refl _)).Connected ∧
            (∑v,t.2.1 v)+Fintype.card t.1.Edge+1=g+(Fintype.card (Vertex t.1)+1) from hc,
          and_self,ite_true,forall_const]
        exact normalized_four_parts _ _ _ _ _ _ _
          (histogram_signed_kernel_parts W0 S0 F hF p (Equiv.refl _) h a y R S hR hS j k hj hk f q)
      · simp only [printedSignedTerm,printedNNTerm,uncappedHistogramKernel,
          show ExteriorTypes t.1 t.2.1 t.2.2.val tg ta from ht,
          show ¬((∀v,WP.Stable (t.2.1 v) ((twoRootSkeleton t.1 (Equiv.refl _)).degree v+t.2.2.val v)) ∧
            (twoRootSkeleton t.1 (Equiv.refl _)).Connected ∧
            (∑v,t.2.1 v)+Fintype.card t.1.Edge+1=g+(Fintype.card (Vertex t.1)+1)) from hc,
          ite_true,true_and,ite_false,mul_zero,zero_mul,ENNReal.toReal_zero,sub_zero,add_zero]
    · simp only [printedSignedTerm,printedNNTerm,uncappedHistogramKernel,
        show ¬ExteriorTypes t.1 t.2.1 t.2.2.val tg ta from ht,
        false_and,ite_false,mul_zero,zero_mul,ENNReal.toReal_zero,sub_zero,add_zero]
  | inr t=>
    let p:=t.1
    let h:Fin 2→ℕ:=fun i=>if i=0 then t.2.1 else t.2.2.1
    let a:=t.2.2.2.val
    by_cases ht:EmptyTypes t.2.1 t.2.2.1 a tg ta
    · by_cases hc:(∀v,WP.Stable (h v) ((emptySkeleton p.val p.property (Equiv.refl _)).degree v+a v)) ∧
          (emptySkeleton p.val p.property (Equiv.refl _)).Connected ∧
          (∑v,h v)+Fintype.card (EmptyPair p.val)+1=g+2
      · simp only [printedSignedTerm,printedNNTerm,uncappedEmptyHistogramKernel,
          show EmptyTypes t.2.1 t.2.2.1 t.2.2.2.val tg ta from ht,
          show (∀v,WP.Stable (if v=0 then t.2.1 else t.2.2.1)
            ((emptySkeleton t.1.val t.1.property (Equiv.refl _)).degree v+t.2.2.2.val v)) ∧
            (emptySkeleton t.1.val t.1.property (Equiv.refl _)).Connected ∧
            (∑v:Fin 2,if v=0 then t.2.1 else t.2.2.1)+Fintype.card (EmptyPair t.1.val)+1=g+2 from hc,
          and_self,ite_true,true_and]
        exact normalized_four_parts _ _ _ _ _ _ _
          (empty_signed_kernel_parts W0 S0 F hF p.val p.property t.2.1 t.2.2.1 (a 0) (a 1) y
            R S hR hS j k hj hk f q)
      · simp only [printedSignedTerm,printedNNTerm,uncappedEmptyHistogramKernel,
          show EmptyTypes t.2.1 t.2.2.1 t.2.2.2.val tg ta from ht,
          show ¬((∀v,WP.Stable (if v=0 then t.2.1 else t.2.2.1)
            ((emptySkeleton t.1.val t.1.property (Equiv.refl _)).degree v+t.2.2.2.val v)) ∧
            (emptySkeleton t.1.val t.1.property (Equiv.refl _)).Connected ∧
            (∑v:Fin 2,if v=0 then t.2.1 else t.2.2.1)+Fintype.card (EmptyPair t.1.val)+1=g+2) from hc,
          ite_true,true_and,ite_false,mul_zero,zero_mul,ENNReal.toReal_zero,sub_zero,add_zero]
    · simp only [printedSignedTerm,printedNNTerm,uncappedEmptyHistogramKernel,
        show ¬EmptyTypes t.2.1 t.2.2.1 t.2.2.2.val tg ta from ht,
        false_and,ite_false,mul_zero,zero_mul,ENNReal.toReal_zero,sub_zero,add_zero]

end WP.V5.Stage1.PairTypedSigned
