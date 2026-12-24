import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Finite
import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Pointwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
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
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairTypedWP
def polarizedWholeMoment (g n k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*wholePrintedAllocationIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q).toReal-
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*wholePrintedAllocationIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q)).toReal-
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*wholePrintedAllocationIntegral F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q).toReal+
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*wholePrintedAllocationIntegral F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal

include hF in
/-- Four actual finite NN moments justify every Bochner integral and
summation of the literal signed common-edge I_f I_q expression. -/
theorem actual_signed_integral_series
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∀i:PrintedIndex n k1 k2,Integrable (printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i)
      positiveLengthMeasure) ∧
    Summable (fun i:PrintedIndex n k1 k2=>∫y,printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y
      ∂positiveLengthMeasure) ∧
    signedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q=
      polarizedWholeMoment F g n k1 k2 tg ta R S hR hS j k hj hk f q:=by
  let N:Fin 4→∀i:PrintedIndex n k1 k2,PositiveLengths (edgeCount i)→ℝ≥0∞:=
    ![printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q,
      printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q),
      printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q,
      printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)]
  have hN(b:Fin 4)(i:PrintedIndex n k1 k2):AEMeasurable (N b i) positiveLengthMeasure:=by
    fin_cases b
    · exact aemeasurable_printedNNTerm W0 S0 F hF g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q i
    · exact aemeasurable_printedNNTerm W0 S0 F hF g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q) i
    · exact aemeasurable_printedNNTerm W0 S0 F hF g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q i
    · exact aemeasurable_printedNNTerm W0 S0 F hF g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q) i
  have hfinite(b:Fin 4):(∑'i,∫⁻y,N b i y ∂positiveLengthMeasure)≠⊤:=by
    fin_cases b
    · exact actual_NN_series_finite W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
    · exact actual_NN_series_finite W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q)
    · exact actual_NN_series_finite W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q
    · exact actual_NN_series_finite W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)
  have ht:=dependent_four_ae_nn_integral_series
    (fun i:PrintedIndex n k1 k2=>(positiveLengthMeasure:Measure (PositiveLengths (edgeCount i))))
    N hN hfinite (printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q)
    (fun i y=>printed_signed_term_parts W0 S0 F hF g n k1 k2 tg ta R S hR hS j k hj hk f q i y)
  refine ⟨ht.1,ht.2.1,?_⟩
  have he:=ht.2.2
  change signedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q=
    (∑'i,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y ∂positiveLengthMeasure).toReal-
    (∑'i,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q) i y ∂positiveLengthMeasure).toReal-
    (∑'i,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q i y ∂positiveLengthMeasure).toReal+
    (∑'i,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q) i y ∂positiveLengthMeasure).toReal at he
  simpa only [complete_NN_series W0 S0 F hF g n hs h11 h20,polarizedWholeMoment] using he

end WP.V5.Stage1.PairTypedSigned
