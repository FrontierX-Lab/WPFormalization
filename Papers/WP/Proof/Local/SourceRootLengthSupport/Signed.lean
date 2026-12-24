import Papers.WP.Proof.Local.SourceRootLengthSupport.Disintegration
import Papers.WP.Proof.Local.SourceSignedCutIntegral.Parts

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.RootLength
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {g n r:ℕ}(D:MulticurveCutData n r)(W:ℝ)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
  (chosenSourceLift (A.model g n X).surface).group)
 (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral
variable (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

open WP.V5.ExcessTypes
include hF in
/-- Signed root integration vanishes a.e. on the ORIGINAL positive edge
box. Both actual positive parts vanish; actual integrability is preserved. -/
theorem bad_length_child_signed_WP_integral_ae_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (c:Fin D.components)(hc:legitimateRoot D M c)
 (hm:∀x:PositiveLengths r,∀i,i≠c→
  G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ≠0):
 ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
  (∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
  (∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
   (cutLengthFace D x c).nonnegative R hR j hj f Y
    ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))=0:=by
 have hp:=bad_length_component_piece_ae_zero A hcA W0 S D W beta st hg hLabels h11 h20
  hConnected hEuler M R hR j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
   (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal c hc
 have hn:=bad_length_component_piece_ae_zero A hcA W0 S D W beta st hg hLabels h11 h20
  hConnected hEuler M R hR j (fun a=>ENNReal.ofReal (extendWindowTest (negateTest f).val a))
   (measurable_extendWindowTest (negateTest f).val (negateTest f).property.1).ennreal_ofReal c hc
 filter_upwards [hp,hn] with x hpx hnx
 intro hb
 rw [actual_WP_integral_parts W0 S F hF _ _ (st c) _ _ R hR j hj f]
 have hpos:=component_product_zero_positive_integral A hcA W0 S D st F hF x c R hR j hj f (hm x) (hpx hb)
 have hneg:=component_product_zero_positive_integral A hcA W0 S D st F hF x c R hR j hj (negateTest f) (hm x) (hnx hb)
 change (∫Y,F _ _ _ _ _ _ _ _ _ (negativeTest f) Y ∂_)=0 at hneg
 rw [hpos,hneg,sub_self]


end WP.V5.RootLength
