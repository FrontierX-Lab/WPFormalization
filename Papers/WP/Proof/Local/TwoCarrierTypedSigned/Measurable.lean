import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Terms
import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Measurable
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
include hF in
theorem aemeasurable_typed_exterior (g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    AEMeasurable (fun x:PositiveLengths r=>if ExteriorTypes p h a tg ta then
      uncappedHistogramKernel F g p e h a x R S hR hS j k hj hk f q else 0) positiveLengthMeasure:=by
  have hm:=(measurable_typed_exterior_histogram W0 S0 F hF g (WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k)
    p e h a ha tg ta R S hR hS j k hj hk f q).aemeasurable (μ:=positiveLengthMeasure)
  apply hm.congr
  filter_upwards [exterior_histogram_guard_ae W0 S0 F hF g hs h11 h20 p e h a ha R S hR hS j k hj hk f q] with x hx
  exact congrArg (fun z:ℝ≥0∞=>if ExteriorTypes p h a tg ta then z else 0) hx.symm

include hF in
theorem aemeasurable_typed_empty (g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){r k1 k2:ℕ}(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))(hp:p.blocks=∅)
    (h0 h1:ℕ)(a:Fin 2→₀ℕ)(ha:a.sum (fun _ m=>m)=n)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    AEMeasurable (fun x:PositiveLengths r=>if EmptyTypes h0 h1 a tg ta then
      uncappedEmptyHistogramKernel F p hp h0 h1 a e g x R S hR hS j k hj hk f q else 0) positiveLengthMeasure:=by
  have hm:=(measurable_typed_empty_histogram W0 S0 F hF p hp h0 h1 a ha e tg ta g
    (WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k) R S hR hS j k hj hk f q).aemeasurable (μ:=positiveLengthMeasure)
  apply hm.congr
  filter_upwards [empty_histogram_guard_ae W0 S0 F hF p hp h0 h1 a ha e g hs h11 h20 R S hR hS j k hj hk f q] with x hx
  exact congrArg (fun z:ℝ≥0∞=>if EmptyTypes h0 h1 a tg ta then z else 0) hx.symm

include hF in
theorem aemeasurable_printedNNTerm (g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (i:PrintedIndex n k1 k2):AEMeasurable (printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i) positiveLengthMeasure:=by
  cases i with
  | inl t=>
    have hK:=aemeasurable_typed_exterior W0 S0 F hF g n hs h11 h20 t.1 (Equiv.refl _) t.2.1 t.2.2.val
      ((Finset.mem_finsuppAntidiag'.mp t.2.2.property).1) tg ta R S hR hS j k hj hk f q
    have hJ:Measurable (fun y:PositiveLengths (Fintype.card t.1.Edge)=>∏e,ENNReal.ofReal (y.val e)):=
      Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
    exact aemeasurable_const.mul (hK.mul hJ.aemeasurable)
  | inr t=>
    have hK:=aemeasurable_typed_empty W0 S0 F hF g n hs h11 h20 t.1.val t.1.property t.2.1 t.2.2.1 t.2.2.2.val
      ((Finset.mem_finsuppAntidiag'.mp t.2.2.2.property).1) (Equiv.refl _) tg ta R S hR hS j k hj hk f q
    have hJ:Measurable (fun y:PositiveLengths (Fintype.card (EmptyPair t.1.val))=>∏e,ENNReal.ofReal (y.val e)):=
      Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
    exact aemeasurable_const.mul (hK.mul hJ.aemeasurable)

end WP.V5.Stage1.PairTypedSigned
