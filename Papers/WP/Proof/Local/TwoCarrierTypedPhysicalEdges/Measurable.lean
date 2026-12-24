import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Expressions
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.HistogramMeasurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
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

include hF in
/-- Actual filtered exterior kernels remain Borel in the SAME vector. -/
theorem measurable_typed_exterior_kernel (g M:ℕ){n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>
      if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0):=by
  by_cases ht:Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta
  · simp only [ht,ite_true]
    exact measurable_admissible_positive_kernel W0 S0 F hF g M p a e R S hR hS j k hj hk f q
  · simp only [ht,ite_false]
    exact measurable_const

include hF in
theorem measurable_typed_empty_kernel {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(tg ta:Fin 2→ℕ)(g M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>
      if Matches (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
        emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q else 0):=by
  by_cases ht:Matches (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) (fun i:Fin 2=>i) tg ta
  · simp only [ht,ite_true]
    exact WP.V5.Stage1.FullPairPhysical.measurable_empty_admissible_kernel W0 S0 F hF
      p he h0 h1 cs e g M R S hR hS j k hj hk f q
  · simp only [ht,ite_false]
    exact measurable_const

include hF in
theorem measurable_typed_exterior_histogram (g M:ℕ){n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>if ExteriorTypes p h a tg ta then
      histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q else 0):=by
  by_cases ht:ExteriorTypes p h a tg ta
  · simp only [ht,ite_true]
    exact WP.V5.Stage1.FullPairPhysical.measurable_histogram_admissible_kernel W0 S0 F hF
      g M p e h a ha R S hR hS j k hj hk f q
  · simp only [ht,ite_false]
    exact measurable_const

include hF in
theorem measurable_typed_empty_histogram {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(a:Fin 2→₀ℕ)(ha:a.sum (fun _ m=>m)=n)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))
    (tg ta:Fin 2→ℕ)(g M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>if EmptyTypes h0 h1 a tg ta then
      emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q else 0):=by
  by_cases ht:EmptyTypes h0 h1 a tg ta
  · simp only [ht,ite_true]
    exact WP.V5.Stage1.FullPairPhysical.measurable_empty_histogram_kernel W0 S0 F hF
      p he h0 h1 a ha e g M R S hR hS j k hj hk f q
  · simp only [ht,ite_false]
    exact measurable_const

end WP.V5.Stage1.PairTypedEdges
