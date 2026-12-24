import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Support

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWhole
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.PairTypedWP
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
open WP.V5.SourceUnbox

variable (T:MulticurveTopology.{u,v,w,z} G H)(g n M:ℕ)(hs:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){k1 k2:ℕ}(tg ta:Fin 2→ℕ)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)
include hF T hs h11 h20 in
/-- The original typed exterior integral has full support on the SAME
common edge measure. No AE statement is pulled through a diagonal. -/
theorem whole_exterior_eq_box:
    wholePrintedExteriorIntegral F g n M k1 k2 tg ta R S hR hS j k hj hk f q=
    printedExteriorIntegral F g n M k1 k2 tg ta (DisjointSourceWindow.pairCurveWindow R S j k)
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
  apply WP.V5.Stage1.PairWhole.whole_kernel_integral_eq_box
  filter_upwards [histogram_exterior_outside_zero W0 S0 F hF T g n M hs h11 h20
    R S hR hS j k hj hk f q p h a ((Finset.mem_finsuppAntidiag'.mp ha).1)] with y hy
  intro hb
  by_cases ht:ExteriorTypes p h a tg ta
  · simp only [ht,ite_true]
    exact hy hb
  · exact ite_eq_right ht

include hF T hs h11 h20 in
/-- The genuine no-complement branch retains two original independent
genera on its SAME common edge array when the box is removed. -/
theorem whole_empty_eq_box:
    wholePrintedEmptyIntegral F g n M k1 k2 tg ta R S hR hS j k hj hk f q=
    printedEmptyIntegral F g n M k1 k2 tg ta (DisjointSourceWindow.pairCurveWindow R S j k)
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
  apply WP.V5.Stage1.PairWhole.whole_kernel_integral_eq_box
  filter_upwards [histogram_empty_outside_zero W0 S0 F hF T g n M hs h11 h20
    R S hR hS j k hj hk f q p h0 h1 a ((Finset.mem_finsuppAntidiag'.mp ha).1)] with y hy
  intro hb
  by_cases ht:EmptyTypes h0 h1 a tg ta
  · simp only [ht,ite_true]
    exact hy hb
  · exact ite_eq_right ht

include hF T hs h11 h20 in
theorem whole_allocation_eq_box:
    wholePrintedAllocationIntegral F g n M k1 k2 tg ta R S hR hS j k hj hk f q=
    printedAllocationIntegral F g n M k1 k2 tg ta (DisjointSourceWindow.pairCurveWindow R S j k)
      R S hR hS j k hj hk f q:=by
  unfold wholePrintedAllocationIntegral printedAllocationIntegral
  apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
  exact congrArg₂ (fun a b:ℝ≥0∞=>a+b)
    (whole_exterior_eq_box W0 S0 F hF T g n M hs h11 h20 tg ta R S hR hS j k hj hk f q)
    (whole_empty_eq_box W0 S0 F hF T g n M hs h11 h20 tg ta R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairTypedWhole
