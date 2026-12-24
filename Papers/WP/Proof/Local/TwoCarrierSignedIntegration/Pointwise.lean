import Papers.WP.Proof.Local.TwoCarrierSignedIntegration.Terms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSignedIntegral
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

private theorem normalized_four_parts (C J:ℝ≥0∞)(s:ℝ)(A B D E:ℝ≥0∞)
    (he:s=A.toReal-B.toReal-D.toReal+E.toReal):
    C.toReal*(s*J.toReal)=(C*(A*J)).toReal-(C*(B*J)).toReal-
      (C*(D*J)).toReal+(C*(E*J)).toReal:=by
  simp only [ENNReal.toReal_mul]
  rw [he]
  ring

include hF in
/-- The normalized literal signed term has exactly FOUR NN parts.
The common coefficient/Jacobian are multiplied once, including zero
normalizers; there is no clipping of the signed root product. -/
theorem printed_signed_term_parts (g n M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (i:PrintedTermIndex n M)(y:PositiveLengths (termEdgeCount i)):
    printedSignedTerm F g n M R S hR hS j k hj hk f q i y=
      (printedNNTerm F g n M R S hR hS j k hj hk f q i y).toReal-
      (printedNNTerm F g n M R S hR hS j k hj hk f (negWindowTest q) i y).toReal-
      (printedNNTerm F g n M R S hR hS j k hj hk (negWindowTest f) q i y).toReal+
      (printedNNTerm F g n M R S hR hS j k hj hk (negWindowTest f) (negWindowTest q) i y).toReal:=by
  cases i with
  | inl t=>
    exact normalized_four_parts (termCoefficient G g n M (.inl t))
      (∏e,ENNReal.ofReal (y.val e)) _ _ _ _ _
      (histogram_signed_admissible_parts W0 S0 F hF g M t.2.2.1 (Equiv.refl _)
        t.2.2.2.1 t.2.2.2.2.val y R S hR hS j k hj hk f q)
  | inr t=>
    exact normalized_four_parts (termCoefficient G g n M (.inr t))
      (∏e,ENNReal.ofReal (y.val e)) _ _ _ _ _
      (empty_histogram_signed_admissible_parts W0 S0 F hF t.2.2.1.val t.2.2.1.property
        t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.val (Equiv.refl _) g M y R S hR hS j k hj hk f q)

/-- The normalized source expression uses the literal ONE real physical
Jacobian; it is not squared at shared seams. -/
theorem physical_jacobian_toReal {r:ℕ}(y:PositiveLengths r):
    (∏e,ENNReal.ofReal (y.val e)).toReal=∏e,y.val e:=by
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro e _he
  exact ENNReal.toReal_ofReal (y.property e).le

end WP.V5.Stage1.PairSignedIntegral
