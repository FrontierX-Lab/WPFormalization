import Papers.WP.Proof.Local.TwoCarrierSignedKernels.RootParts
import Papers.WP.Proof.Local.TwoCarrierHistogram.Kernel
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







open WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows
open WP.Critical WP.V5.Stage1.PairHistogram WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PositivePairSource

/-- The literal signed exterior histogram kernel: TWO original I_f
factors and actual complementary WP volumes on one common edge vector. -/
def histogramSignedKernel {r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  if st:∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+a v) then
    (∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
      wpVolume G (h v) ((twoRootSkeleton p e).degree v+a v)
        (extendBoundaryLengths ((twoRootSkeleton p e).degree v+a v)
          (physicalLengths (twoRootSkeleton p e) x.val v)))*
    sourceWPIntegral F (h (selectedRoots p 0)) (a (selectedRoots p 0)) k1
      (first_stable p e h a st) (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
      (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj f*
    sourceWPIntegral F (h (selectedRoots p 1)) (a (selectedRoots p 1)) k2
      (second_stable p e h a st) (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
      (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk q
  else 0

include hF in
/-- Exact per-histogram polarization. The two NN factors are kept
SEPARATE; clipping the product of signed integrals would be incorrect. -/
theorem histogram_signed_kernel_parts {r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    histogramSignedKernel F p e h a x R S hR hS j k hj hk f q=
      (histogramPositiveKernel F p e h a x R S hR hS j k hj hk f q).toReal-
      (histogramPositiveKernel F p e h a x R S hR hS j k hj hk f (negWindowTest q)).toReal-
      (histogramPositiveKernel F p e h a x R S hR hS j k hj hk (negWindowTest f) q).toReal+
      (histogramPositiveKernel F p e h a x R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal:=by
  by_cases st:∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+a v)
  · let L0:=firstSourceLengths p (positiveLengthEquiv e.symm x)
    let L1:=secondSourceLengths p (positiveLengthEquiv e.symm x)
    let I0:BorelWindowTest R j→ℝ:=fun t=>sourceWPIntegral F (h (selectedRoots p 0))
      (a (selectedRoots p 0)) k1 (first_stable p e h a st) L0.val L0.property R hR j hj t
    let I1:BorelWindowTest S k→ℝ:=fun t=>sourceWPIntegral F (h (selectedRoots p 1))
      (a (selectedRoots p 1)) k2 (second_stable p e h a st) L1.val L1.property S hS k hk t
    let V:ℝ:=∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
      wpVolume G (h v) ((twoRootSkeleton p e).degree v+a v)
        (extendBoundaryLengths ((twoRootSkeleton p e).degree v+a v)
          (physicalLengths (twoRootSkeleton p e) x.val v))
    have h0(t:BorelWindowTest R j):0≤I0 (positiveTest t):=
      actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ (first_stable p e h a st)
        L0.val L0.property R hR j hj t
    have h1(t:BorelWindowTest S k):0≤I1 (positiveTest t):=
      actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ (second_stable p e h a st)
        L1.val L1.property S hS k hk t
    have hp0:I0 f=I0 (positiveTest f)-I0 (negativeTest f):=
      source_integral_parts W0 S0 F hF _ _ _ (first_stable p e h a st) L0 R hR j hj f
    have hp1:I1 q=I1 (positiveTest q)-I1 (negativeTest q):=
      source_integral_parts W0 S0 F hF _ _ _ (second_stable p e h a st) L1 S hS k hk q
    have hK(t:BorelWindowTest R j)(s:BorelWindowTest S k):
        (histogramPositiveKernel F p e h a x R S hR hS j k hj hk t s).toReal=
          V*I0 (positiveTest t)*I1 (positiveTest s):=by
      simp only [histogramPositiveKernel,dite_eq_left st,ENNReal.toReal_mul,ENNReal.toReal_prod]
      have hV:(∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),
          (ENNReal.ofReal (wpVolume G (h v) ((twoRootSkeleton p e).degree v+a v)
            (extendBoundaryLengths ((twoRootSkeleton p e).degree v+a v)
              (physicalLengths (twoRootSkeleton p e) x.val v)))).toReal)=V:=by
        apply Finset.prod_congr rfl
        intro v _hv
        exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
      rw [hV,ENNReal.toReal_ofReal (h0 t),ENNReal.toReal_ofReal (h1 s)]
    have hSigned:histogramSignedKernel F p e h a x R S hR hS j k hj hk f q=V*I0 f*I1 q:=by
      rw [histogramSignedKernel,dite_eq_left st]
    rw [hSigned,hK f q,hK f (negWindowTest q),hK (negWindowTest f) q,
      hK (negWindowTest f) (negWindowTest q)]
    simp only [positive_neg_window_eq]
    rw [hp0,hp1]
    ring
  · simp only [histogramSignedKernel,histogramPositiveKernel,dite_eq_right st,ENNReal.toReal_zero,sub_zero,add_zero]

end WP.V5.Stage1.PairSignedKernel
