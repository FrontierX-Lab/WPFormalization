import Papers.WP.Proof.Local.TwoCarrierWholePrinted.Extract
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.HistogramMeasurable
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
open WP.V5.SourceUnbox
variable (T:MulticurveTopology.{u,v,w,z} G H)(g n M:ℕ)(hs:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0)){k1 k2:ℕ}
 (hm1:k1∈Finset.range (M+3))(hm2:k2∈Finset.range (M+3))
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)
include hF T hs h11 h20 hm1 hm2 in
/-- Each feasible printed exterior histogram has genuine coupled
physical-length support, derived from actual cut disintegration. -/
theorem histogram_exterior_outside_zero
    (p:SlotPattern (k1+k2))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    ∀ᵐy:PositiveLengths (Fintype.card p.Edge) ∂positiveLengthMeasure,
      (∃e,DisjointSourceWindow.pairCurveWindow R S j k<y.val e)→
      histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q=0:=by
  obtain ⟨cs,hcs⟩:=WP.V5.Stage1.FullPairPhysical.exists_original_cusp_labels n _ a ha
  have hz:=actual_full_allocation_outside_zero W0 S0 F hF T g n (Fintype.card p.Edge) M hs
    h11 h20 R S hR hS j k hj hk f q
  filter_upwards [hz] with y hy hb
  have he:=admissible_kernel_eq_histogram F g M p (Equiv.refl _) h y R S hR hS j k hj hk f q cs
  rw [hcs] at he
  rw [←he]
  exact exterior_kernel_zero_of_allocation_zero F y R S hR hS j k hj hk f q hm1 hm2 (hy hb)
    p (h,cs) (Equiv.refl _)

include hF T hs h11 h20 hm1 hm2 in
/-- No-exterior histograms retain BOTH independent genera and the same
actual physical edges; their full-measure support is derived separately. -/
theorem histogram_empty_outside_zero
    (p:EmptyPatternIndex (k1+k2))(h0 h1:ℕ)(a:Fin 2→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    ∀ᵐy:PositiveLengths (Fintype.card (EmptyPair p.val)) ∂positiveLengthMeasure,
      (∃e,DisjointSourceWindow.pairCurveWindow R S j k<y.val e)→
      emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q=0:=by
  obtain ⟨cs,hcs⟩:=WP.V5.Stage1.FullPairPhysical.exists_original_cusp_labels n 2 a ha
  have hz:=actual_full_allocation_outside_zero W0 S0 F hF T g n (Fintype.card (EmptyPair p.val)) M hs
    h11 h20 R S hR hS j k hj hk f q
  filter_upwards [hz] with y hy hb
  have he:=empty_admissible_eq_histogram F p.val p.property h0 h1 (Equiv.refl _) g M y
    R S hR hS j k hj hk f q cs
  rw [hcs] at he
  rw [←he]
  exact empty_kernel_zero_of_allocation_zero F y R S hR hS j k hj hk f q hm1 hm2 (hy hb)
    p h0 h1 cs (Equiv.refl _)

end WP.V5.Stage1.PairWhole
