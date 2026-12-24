import Papers.WP.Proof.Local.TwoCarrierTypedWhole.Expressions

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
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){k1 k2:ℕ}
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)
include hF T hs h11 h20 in
/-- Genuine common-edge support holds for EVERY two fixed degrees:
within the original root range use actual disintegration; outside it
the actual admissible kernel is pointwise zero. -/
theorem histogram_exterior_outside_zero
    (p:SlotPattern (k1+k2))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    ∀ᵐy:PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
      (∃e,DisjointSourceWindow.pairCurveWindow R S j k<y.val e)→
      histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q=0:=by
  by_cases hn:k1∈Finset.range (M+3) ∧ k2∈Finset.range (M+3)
  · exact WP.V5.Stage1.PairWhole.histogram_exterior_outside_zero W0 S0 F hF T g n M hs
      h11 h20 hn.1 hn.2 R S hR hS j k hj hk f q p h a ha
  · exact Filter.Eventually.of_forall (fun y _hy=>
      exterior_histogram_zero_of_large_slots F g M p (Equiv.refl _) h a hn y R S hR hS j k hj hk f q)

include hF T hs h11 h20 in
theorem histogram_empty_outside_zero
    (p:EmptyPatternIndex (k1+k2))(h0 h1:ℕ)(a:Fin 2→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    ∀ᵐy:PositiveLengths (Fintype.card (EmptyPair p.val)) ∂positiveLengthMeasure,
      (∃e,DisjointSourceWindow.pairCurveWindow R S j k<y.val e)→
      emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q=0:=by
  by_cases hn:k1∈Finset.range (M+3) ∧ k2∈Finset.range (M+3)
  · exact WP.V5.Stage1.PairWhole.histogram_empty_outside_zero W0 S0 F hF T g n M hs
      h11 h20 hn.1 hn.2 R S hR hS j k hj hk f q p h0 h1 a ha
  · exact Filter.Eventually.of_forall (fun y _hy=>
      empty_histogram_zero_of_large_slots F p.val p.property h0 h1 a (Equiv.refl _) g M hn y R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairTypedWhole
