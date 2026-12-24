import Papers.WP.Proof.Local.TwoCarrierSignedIntegration.Probability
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
open WP.V5.Stage1 WP.V5.Stage1.PairSigned
/-- ONE same-source F before ALL normal data and bounded signed tests.
This is the complete all-genus, b=0-inclusive, literal multinomial and
ordered-slot-factorial signed series; original root guards remain. -/
theorem exists_actual_signed_probability_integral_expansion:
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      (∀(_T:MulticurveTopology.{u,v,w,z} G H)
        (g n:ℕ)(hs:WP.Stable g n)(_h11:(g,n)≠(1,1))(_h20:(g,n)≠(2,0))
        (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
        (f:BorelWindowTest R j)(q:BorelWindowTest S k),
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
        R S hR hS j k hj hk f q):=by
  obtain ⟨F,hRep,_hAll⟩:=WP.V5.Stage1.FullPairAdmissible.exists_actual_all_genus_disjoint_WP_expansion.{u,v,w,z} W0 S0
  refine ⟨F,hRep,?_⟩
  intro T g n hs h11 h20 R S hR hS j k hj hk f q
  exact original_signed_probability_eq_single_integral W0 S0 F hRep T g n hs h11 h20
    R S hR hS j k hj hk f q

end WP.V5.Stage1.PairSignedIntegral
