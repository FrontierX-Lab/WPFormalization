import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Series
import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Actual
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
include hF in
/-- Each complete typed NN series is finite by a genuine actual WP
pair moment; no finite-series or desired integrability premise occurs. -/
theorem actual_NN_series_finite
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑'i:PrintedIndex n k1 k2,∫⁻y,printedNNTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y
      ∂positiveLengthMeasure)≠⊤:=by
  rw [complete_NN_series W0 S0 F hF g n hs h11 h20,
    ←original_typed_probability_eq_uncapped_whole W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q]
  obtain ⟨C,hC,hfC⟩:=f.property.2
  obtain ⟨D,hD,hqD⟩:=q.property.2
  apply ne_top_of_le_ne_top ?_
    (lintegral_mono (original_typed_NN_le_disjoint (SB:=SB) A hcA (sourceCuspEquiv W0 g n hs) hs k1 k2 tg ta
      R S j k (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))))
  apply original_pair_WP_NN_finite (SB:=SB) g n hs R S hR hS j k hj hk
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
    (ENNReal.ofReal C) (ENNReal.ofReal D) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro a
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (extendWindowTest_bound f.val C hC hfC a)
  · intro a
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (extendWindowTest_bound q.val D hD hqD a)

end WP.V5.Stage1.PairTypedSigned
