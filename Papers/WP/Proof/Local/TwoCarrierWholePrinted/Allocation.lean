import Papers.WP.Proof.Local.TwoCarrierCoupledUnboxing.PositiveOrthant
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Integrated
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairWhole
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


open WP.V5.Stage1 WP.V5.ActualPairUnbox WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
include hF in
/-- The complete coupled allocation kernel is AE supported in the
original two-source physical box. The proof uses the ACTUAL two-child
cut law, not pullback of independent-slot null sets. -/
theorem actual_full_allocation_outside_zero
    (T:MulticurveTopology.{u,v,w,z} G H)(g n r M:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      (∃e:Fin r,DisjointSourceWindow.pairCurveWindow R S j k<x.val e)→
      fullAllocationSum F g n r M x R S hR hS j k hj hk f q=0:=by
  let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hs
  have hLabels:SourceLabelsAgree A hcA beta W0 hs:=
    fun X i=>WP.V5.RawFibre.sourceCuspEquiv_labels W0 g n hs X i
  have ho(o:T.Orbit g n r):∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      (∃e:Fin r,DisjointSourceWindow.pairCurveWindow R S j k<x.val e)→
      (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)=0:=by
    have hz:=actual_outside_inner_ae_zero A hcA W0 S0 (T.cut o) beta (T.cut_stable o) hs
      hLabels h11 h20 (T.cut_connected o) (T.cut_euler o) M R S hR hS j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
    filter_upwards [hz] with x hx hb
    simpa only [outsideObservable,ite_eq_left hb,Pi.zero_apply] using hx
  have hall:∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,∀o:T.Orbit g n r,
      (∃e:Fin r,DisjointSourceWindow.pairCurveWindow R S j k<x.val e)→
      (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)=0:=ae_all_iff.mpr ho
  filter_upwards [hall] with x hx hb
  change (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),_)=0
  rw [←actual_catalogue_WP_eq_full_kernels W0 S0 F hF T g n r M x R S hR hS j k hj hk f q]
  apply Finset.sum_eq_zero
  intro o _ho
  rw [hx o hb,mul_zero]

end WP.V5.Stage1.PairWhole
