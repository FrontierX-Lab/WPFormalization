import Papers.WP.Proof.Local.TwoCarrierSignedIntegration.Interchange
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









open WP.V5.Stage1 WP.V5.Stage1.PairSigned
include hF in
/-- Original signed WP expectation equals ONE literal signed physical
integral series, not merely a formal polarization. -/
theorem original_signed_probability_eq_single_integral
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Integrable (originalSignedDisjointPairSum (SB:=SB) A hcA hs R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)) (wpProbability G g n) ∧
    (∀i:PrintedTermIndex n (DisjointSourceWindow.pairRootCap R S j k),
      Integrable (printedSignedTerm F g n (DisjointSourceWindow.pairRootCap R S j k)
        R S hR hS j k hj hk f q i) positiveLengthMeasure) ∧
    Summable (fun i:PrintedTermIndex n (DisjointSourceWindow.pairRootCap R S j k)=>
      ∫y,printedSignedTerm F g n (DisjointSourceWindow.pairRootCap R S j k)
        R S hR hS j k hj hk f q i y ∂positiveLengthMeasure) ∧
    (∫X,originalSignedDisjointPairSum (SB:=SB) A hcA hs R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X ∂wpProbability G g n)=
      signedPrintedIntegral F g n (DisjointSourceWindow.pairRootCap R S j k)
        R S hR hS j k hj hk f q:=by
  have he:=original_signed_probability_eq_polarized W0 S0 F hF T g n hs h11 h20
    R S hR hS j k hj hk f q
  have hi:=actual_signed_integral_series W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk f q
  exact ⟨he.1,hi.1,hi.2.1,he.2.trans hi.2.2.symm⟩

end WP.V5.Stage1.PairSignedIntegral
