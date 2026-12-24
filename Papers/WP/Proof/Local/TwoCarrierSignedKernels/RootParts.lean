import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Printed
import Papers.WP.Proof.Local.SourceSignedCutIntegral.Parts
import Papers.WP.Proof.Local.TwoRootPositiveSource.Integral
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






open WP.V5.Stage1.PairSigned WP.V5.SignedCutIntegral WP.V5.Spectral

include hF in
/-- Reuse of the actual existing signed source-WP calculus on exactly
its original cusp-first boundary vector, without a linearity field. -/
theorem source_integral_parts (h a k:ℕ)(st:WP.Stable h (a+k))
    (L:PositiveLengths k)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
    sourceWPIntegral F h a k st L.val L.property R hR j hj f=
      sourceWPIntegral F h a k st L.val L.property R hR j hj (positiveTest f)-
      sourceWPIntegral F h a k st L.val L.property R hR j hj (negativeTest f):=by
  exact actual_WP_integral_parts W0 S0 F hF h (a+k) st (carrierBoundaryLengths a L.val)
    (carrier_lengths_nonnegative a L.val L.property) R hR j hj f

/-- The normal test negation in the frozen actual expectation packet is
literally the existing original RawFibre test negation. -/
theorem neg_window_eq_original {R:ℝ}{j:ℕ}(f:BorelWindowTest R j):
    negWindowTest f=negateTest f:=rfl

/-- Hence its positive part is the original negative part, with no new
choice of test function, window or factorial order. -/
theorem positive_neg_window_eq {R:ℝ}{j:ℕ}(f:BorelWindowTest R j):
    positiveTest (negWindowTest f)=negativeTest f:=rfl

end WP.V5.Stage1.PairSignedKernel
