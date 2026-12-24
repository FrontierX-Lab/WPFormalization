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








open WP.Critical WP.V5.Stage1.PairHistogram WP.V5.Stage1.FullPairPhysical
include hF in
/-- Actual same-F joint Borel producers apply to every original
feasible histogram term on its true common physical edge measure. -/
theorem measurable_printedNNTerm (g n M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (i:PrintedTermIndex n M):Measurable (printedNNTerm F g n M R S hR hS j k hj hk f q i):=by
  cases i with
  | inl t=>
    have hK:=measurable_histogram_admissible_kernel W0 S0 F hF g M t.2.2.1 (Equiv.refl _)
      t.2.2.2.1 t.2.2.2.2.val ((Finset.mem_finsuppAntidiag'.mp t.2.2.2.2.property).1)
      R S hR hS j k hj hk f q
    have hJ:Measurable (fun y:PositiveLengths (Fintype.card t.2.2.1.Edge)=>∏e,ENNReal.ofReal (y.val e)):=
      Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
    exact measurable_const.mul (hK.mul hJ)
  | inr t=>
    have hK:=measurable_empty_histogram_kernel W0 S0 F hF t.2.2.1.val t.2.2.1.property
      t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.val ((Finset.mem_finsuppAntidiag'.mp t.2.2.2.2.2.property).1)
      (Equiv.refl _) g M R S hR hS j k hj hk f q
    have hJ:Measurable (fun y:PositiveLengths (Fintype.card (EmptyPair t.2.2.1.val))=>∏e,ENNReal.ofReal (y.val e)):=
      Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
    exact measurable_const.mul (hK.mul hJ)

end WP.V5.Stage1.PairSignedIntegral
