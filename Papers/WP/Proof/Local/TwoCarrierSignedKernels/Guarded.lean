import Papers.WP.Proof.Local.TwoCarrierSignedKernels.Exterior
import Papers.WP.Proof.Local.TwoCarrierSignedKernels.Empty
import Papers.WP.Proof.Local.TwoCarrierHistogram.Admissible
import Papers.WP.Proof.Local.TwoCarrierHistogram.Empty
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSignedKernel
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








open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairHistogram WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.FullPairSource WP.V5.SourceUnbox

/-- Literal signed exterior kernel with exactly the original
Euler/connectivity/two-root guard; no cutoff equality is a field. -/
def histogramSignedAdmissibleKernel {r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  if ((∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*h (selectedRoots p i)+
        ((twoRootSkeleton p e).degree (selectedRoots p i)+a (selectedRoots p i))≤M+2) ∧
      (twoRootSkeleton p e).Connected then
    histogramSignedKernel F p e h a x R S hR hS j k hj hk f q
  else 0

include hF in
/-- The original zero branches do not alter exact signed polarization. -/
theorem histogram_signed_admissible_parts {r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    histogramSignedAdmissibleKernel F g M p e h a x R S hR hS j k hj hk f q=
      (histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q).toReal-
      (histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f (negWindowTest q)).toReal-
      (histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk (negWindowTest f) q).toReal+
      (histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal:=by
  unfold histogramSignedAdmissibleKernel histogramAdmissiblePositiveKernel
  split_ifs
  · exact histogram_signed_kernel_parts W0 S0 F hF p e h a x R S hR hS j k hj hk f q
  · simp only [ENNReal.toReal_zero,sub_zero,add_zero]

/-- Genuine b=0 signed histogram kernel, with the SAME two genera/cusps,
physical edge vector and original stability/Euler/connectivity/root tests. -/
def emptyHistogramSignedAdmissibleKernel {r k1 k2:ℕ}
    (p:FullSlotPattern (k1+k2))(he:p.blocks=∅)(h0 h1:ℕ)(a:Fin 2→₀ℕ)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g M:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  let S0:=emptySkeleton p he e
  let h:Fin 2→ℕ:=fun v=>if v=0 then h0 else h1
  if ((∀v:Fin 2,WP.Stable (h v) (S0.degree v+a v)) ∧ S0.Connected ∧
      (∑v:Fin 2,h v)+r+1=g+2) ∧
      (∀v:Fin 2,2*h v+(S0.degree v+a v)≤M+2) then
    emptySignedKernel F p he h0 h1 (a 0) (a 1) (positiveLengthEquiv e.symm x)
      R S hR hS j k hj hk f q
  else 0

include hF in
/-- Exact b=0 signed polarization including every original invalid
zero branch; no nonempty complementary block is fabricated. -/
theorem empty_histogram_signed_admissible_parts {r k1 k2:ℕ}
    (p:FullSlotPattern (k1+k2))(he:p.blocks=∅)(h0 h1:ℕ)(a:Fin 2→₀ℕ)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g M:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    emptyHistogramSignedAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q=
      (emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q).toReal-
      (emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f (negWindowTest q)).toReal-
      (emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk (negWindowTest f) q).toReal+
      (emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal:=by
  unfold emptyHistogramSignedAdmissibleKernel emptyHistogramAdmissibleKernel
  dsimp only
  split_ifs
  · exact empty_signed_kernel_parts W0 S0 F hF p he h0 h1 (a 0) (a 1)
      (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q
  · simp only [ENNReal.toReal_zero,sub_zero,add_zero]

end WP.V5.Stage1.PairSignedKernel
