import Papers.WP.Proof.Local.TwoCarrierSignedKernels.RootParts
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyKernels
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







open WP.V5.Stage1.PairSigned WP.V5.Stage1.PositivePairSource WP.V5.Stage1.FullPairSource
open WP.V5.SourceUnbox

include hF in
/-- The genuine no-exterior signed kernel has the SAME four separate
NN parts, retaining both genera/cusps and the actual shared edge vector. -/
theorem empty_signed_kernel_parts {k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1 a0 a1:ℕ)(y:PositiveLengths (Fintype.card (EmptyPair p)))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    emptySignedKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk f q=
      (emptyPositiveKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk f q).toReal-
      (emptyPositiveKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk f (negWindowTest q)).toReal-
      (emptyPositiveKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk (negWindowTest f) q).toReal+
      (emptyPositiveKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal:=by
  by_cases st:WP.Stable h0 (a0+k1) ∧ WP.Stable h1 (a1+k2)
  · let L0:=emptyFirstSourceLengths p he y
    let L1:=emptySecondSourceLengths p he y
    let I0:BorelWindowTest R j→ℝ:=fun t=>sourceWPIntegral F h0 a0 k1 st.1 L0.val L0.property R hR j hj t
    let I1:BorelWindowTest S k→ℝ:=fun t=>sourceWPIntegral F h1 a1 k2 st.2 L1.val L1.property S hS k hk t
    have h0p(t:BorelWindowTest R j):0≤I0 (positiveTest t):=
      actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ st.1 L0.val L0.property R hR j hj t
    have h1p(t:BorelWindowTest S k):0≤I1 (positiveTest t):=
      actual_sourceWPIntegral_positive_nonneg W0 S0 F hF _ _ _ st.2 L1.val L1.property S hS k hk t
    have hp0:I0 f=I0 (positiveTest f)-I0 (negativeTest f):=
      source_integral_parts W0 S0 F hF _ _ _ st.1 L0 R hR j hj f
    have hp1:I1 q=I1 (positiveTest q)-I1 (negativeTest q):=
      source_integral_parts W0 S0 F hF _ _ _ st.2 L1 S hS k hk q
    have hK(t:BorelWindowTest R j)(s:BorelWindowTest S k):
        (emptyPositiveKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk t s).toReal=
          I0 (positiveTest t)*I1 (positiveTest s):=by
      simp only [emptyPositiveKernel,dite_eq_left st,ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (h0p t),ENNReal.toReal_ofReal (h1p s)]
    have hSigned:emptySignedKernel F p he h0 h1 a0 a1 y R S hR hS j k hj hk f q=I0 f*I1 q:=by
      rw [emptySignedKernel,dite_eq_left st]
    rw [hSigned,hK f q,hK f (negWindowTest q),hK (negWindowTest f) q,
      hK (negWindowTest f) (negWindowTest q)]
    simp only [positive_neg_window_eq]
    rw [hp0,hp1]
    ring
  · simp only [emptySignedKernel,emptyPositiveKernel,dite_eq_right st,ENNReal.toReal_zero,sub_zero,add_zero]

end WP.V5.Stage1.PairSignedKernel
