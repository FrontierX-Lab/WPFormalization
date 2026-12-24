import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Interchange
import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Expectation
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
/-- The SAME actual ordered fixed-type signed WP moment equals the
literal signed I_f I_q complete histogram integral, on the whole common
orthant with no root/window budget guards. -/
theorem original_signed_probability_eq_single_integral
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    let beta:=sourceCuspEquiv W0 g n hs
    Integrable (originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)) (wpProbability G g n) ∧
    (∀i:PrintedIndex n k1 k2,Integrable (printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i)
      positiveLengthMeasure) ∧
    Summable (fun i:PrintedIndex n k1 k2=>∫y,printedSignedTerm F g n k1 k2 tg ta R S hR hS j k hj hk f q i y
      ∂positiveLengthMeasure) ∧
    (∫X,originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X ∂wpProbability G g n)=
      signedPrintedIntegral F g n k1 k2 tg ta R S hR hS j k hj hk f q:=by
  have he:=original_typed_signed_expectation_parts W0 S0 T g n hs (sourceCuspEquiv W0 g n hs)
    (fun X i=>sourceCuspEquiv_labels W0 g n hs X i) k1 k2 tg ta h11 h20 R S hR hS j k hj hk f q
  have hi:=actual_signed_integral_series W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  refine ⟨he.1,hi.1,hi.2.1,?_⟩
  have h00:=original_typed_probability_eq_uncapped_whole W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f q
  have h01:=original_typed_probability_eq_uncapped_whole W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk f (negWindowTest q)
  have h10:=original_typed_probability_eq_uncapped_whole W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) q
  have h11p:=original_typed_probability_eq_uncapped_whole W0 S0 F hF T g n hs h11 h20 k1 k2 tg ta R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)
  simp only [extend_negWindowTest] at h01 h10 h11p
  have hp:=he.2
  rw [h00,h01,h10,h11p] at hp
  exact hp.trans hi.2.2.symm

end WP.V5.Stage1.PairTypedSigned
