import Papers.WP.Proof.Local.FullTwoCarrierPhysical.Global
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.HistogramIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairPhysical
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

open WP.V5.Stage1.GlobalPairWP
include hF in
/-- Actual original probability moment in canonical physical coordinates,
with literal cusp multinomial and two slot factorials. Original root-budget
and box guards are retained honestly; no signed/full-orthant claim is made. -/
theorem original_probability_eq_printed_boxed (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hs R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n)=
      (ENNReal.ofReal (cuspVolume G g n))⁻¹*
        printedAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k)
          (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q:=by
  exact (original_disjoint_probability_eq_canonical W0 S0 F hF T g n hs h11 h20
    R S hR hS j k hj hk f q).trans
    (congrArg (fun z:ℝ≥0∞=>(ENNReal.ofReal (cuspVolume G g n))⁻¹*z)
      (canonical_allocation_eq_printed W0 S0 F hF g n (DisjointSourceWindow.pairRootCap R S j k)
        (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q))

end WP.V5.Stage1.FullPairPhysical
