import Papers.WP.Proof.Local.TwoCarrierWholePrinted.WholeExpressions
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




open WP.V5.Stage1 WP.V5.Stage1.PairHistogram WP.Critical WP.V5.Stage1.TwoRootSkeleton
open WP.V5.SourceUnbox WP.V5.Stage1.FullPairPhysical

/-- No null set is pulled through a diagonal: support is assumed on the
ACTUAL common edge measure, and only its measurable box is inserted. -/
theorem whole_kernel_integral_eq_box {r:ℕ}(L:ℝ)(K:PositiveLengths r→ℝ≥0∞)
    (hz:∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,(∃e,L<x.val e)→K x=0):
    (∫⁻x:PositiveLengths r,K x*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=
      ∫⁻x:PositiveLengths r,K x*∏e,ENNReal.ofReal (x.val e)
        ∂positiveLengthMeasure.restrict (physicalBox r L):=by
  let J:PositiveLengths r→ℝ≥0∞:=fun x=>K x*∏e,ENNReal.ofReal (x.val e)
  have hbox:MeasurableSet (physicalBox r L):=by
    change MeasurableSet {x:PositiveLengths r|∀e,x.val e≤L}
    have he:{x:PositiveLengths r|∀e,x.val e≤L}=⋂e:Fin r,{x:PositiveLengths r|x.val e≤L}:=by
      ext x;simp
    rw [he]
    exact MeasurableSet.iInter (fun e=>measurableSet_le
      ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
  have he:J=ᵐ[positiveLengthMeasure] (physicalBox r L).indicator J:=by
    filter_upwards [hz] with x hx
    by_cases hb:x∈physicalBox r L
    · exact (Set.indicator_of_mem hb J).symm
    · have hn:¬∀e,x.val e≤L:=hb
      obtain ⟨e,he⟩:=not_forall.mp hn
      have hk:=hx ⟨e,lt_of_not_ge he⟩
      rw [Set.indicator_of_notMem hb]
      exact mul_eq_zero_of_left hk _
  exact (lintegral_congr_ae he).trans (lintegral_indicator hbox J)

variable (T:MulticurveTopology.{u,v,w,z} G H)(g n M:ℕ)(hs:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){k1 k2:ℕ}
 (hm1:k1∈Finset.range (M+3))(hm2:k2∈Finset.range (M+3))
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)
include hF T hs h11 h20 hm1 hm2 in
/-- The full original exterior histogram integral equals its boxed form
by the actual coupled-kernel support theorem, with exact weights. -/
theorem whole_exterior_eq_box:
    wholePrintedExteriorIntegral F g n M k1 k2 R S hR hS j k hj hk f q=
    printedExteriorIntegral F g n M k1 k2 (DisjointSourceWindow.pairCurveWindow R S j k)
      R S hR hS j k hj hk f q:=by
  unfold wholePrintedExteriorIntegral printedExteriorIntegral
  apply tsum_congr
  intro p
  apply tsum_congr
  intro h
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun z:ℝ≥0∞=>((n.factorial:ℝ≥0∞)/
    (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
      ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*z)
  exact whole_kernel_integral_eq_box (DisjointSourceWindow.pairCurveWindow R S j k) _
    (histogram_exterior_outside_zero W0 S0 F hF T g n M hs h11 h20 hm1 hm2
      R S hR hS j k hj hk f q p h a ((Finset.mem_finsuppAntidiag'.mp ha).1))

include hF T hs h11 h20 hm1 hm2 in
/-- The genuine b=0 branch is unboxed separately on its SAME edge array. -/
theorem whole_empty_eq_box:
    wholePrintedEmptyIntegral F g n M k1 k2 R S hR hS j k hj hk f q=
    printedEmptyIntegral F g n M k1 k2 (DisjointSourceWindow.pairCurveWindow R S j k)
      R S hR hS j k hj hk f q:=by
  unfold wholePrintedEmptyIntegral printedEmptyIntegral
  apply tsum_congr
  intro p
  apply tsum_congr
  intro h0
  apply tsum_congr
  intro h1
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun z:ℝ≥0∞=>((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*z)
  exact whole_kernel_integral_eq_box (DisjointSourceWindow.pairCurveWindow R S j k) _
    (histogram_empty_outside_zero W0 S0 F hF T g n M hs h11 h20 hm1 hm2
      R S hR hS j k hj hk f q p h0 h1 a ((Finset.mem_finsuppAntidiag'.mp ha).1))

end WP.V5.Stage1.PairWhole
