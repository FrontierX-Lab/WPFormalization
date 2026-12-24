import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Measurable
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSigned
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairFixedTypes WP.V5.Stage1.PairHistogram WP.V5.Stage1.PairKernelUpper
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.TwoRootSkeleton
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

open WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.PairUncappedHist
open WP.V5.Stage1.TwoRootSkeleton
include hF in
theorem exterior_NN_series (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑'t:ExteriorIndex n k1 k2,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inl t) y
      ∂positiveLengthMeasure)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        wholePrintedExteriorIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q):=by
  simp only [ExteriorIndex,ENNReal.tsum_sigma']
  unfold wholePrintedExteriorIntegral
  rw [←mul_assoc,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h
  rw [Finset.mul_sum,←Finset.tsum_subtype (Finset.finsuppAntidiag Finset.univ n)]
  apply tsum_congr
  intro a
  have hK:=aemeasurable_typed_exterior W0 S0 F hF g n hs h11 h20 p (Equiv.refl _) h a.val
    ((Finset.mem_finsuppAntidiag'.mp a.property).1) tg ta R S hR hS j k hj hk f q
  have hJ:Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>∏e,ENNReal.ofReal (y.val e)):=
    Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
  dsimp only [printedNNTerm,coefficient,edgeCount]
  exact (lintegral_const_mul'' _ (hK.mul hJ.aemeasurable)).trans (mul_assoc _ _ _)

include hF in
theorem empty_NN_series (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑'t:EmptyIndex n k1 k2,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q (.inr t) y
      ∂positiveLengthMeasure)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      (((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        wholePrintedEmptyIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q):=by
  simp only [EmptyIndex,ENNReal.tsum_sigma']
  unfold wholePrintedEmptyIntegral
  rw [←mul_assoc,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h0
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h1
  rw [Finset.mul_sum,←Finset.tsum_subtype (Finset.finsuppAntidiag Finset.univ n)]
  apply tsum_congr
  intro a
  have hK:=aemeasurable_typed_empty W0 S0 F hF g n hs h11 h20 p.val p.property h0 h1 a.val
    ((Finset.mem_finsuppAntidiag'.mp a.property).1) (Equiv.refl _) tg ta R S hR hS j k hj hk f q
  have hJ:Measurable (fun y:PositiveLengths (Fintype.card (EmptyPair p.val))=>∏e,ENNReal.ofReal (y.val e)):=
    Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
  dsimp only [printedNNTerm,coefficient,edgeCount]
  exact (lintegral_const_mul'' _ (hK.mul hJ.aemeasurable)).trans (mul_assoc _ _ _)

include hF in
/-- Exact flattening at the FIXED two ordered types, without any degree,
genus or window cap, retaining both true b=0 genera and all coefficients. -/
theorem complete_NN_series (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑'i:PrintedIndex n k1 k2,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y
      ∂positiveLengthMeasure)=
    (ENNReal.ofReal (cuspVolume G g n))⁻¹*
      wholePrintedAllocationIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q:=by
  rw [ENNReal.summable.tsum_sum ENNReal.summable,
    exterior_NN_series W0 S0 F hF g n hs h11 h20 k1 k2 tg ta,
    empty_NN_series W0 S0 F hF g n hs h11 h20 k1 k2 tg ta]
  unfold wholePrintedAllocationIntegral
  rw [mul_add,mul_add]

end WP.V5.Stage1.PairTypedSigned
