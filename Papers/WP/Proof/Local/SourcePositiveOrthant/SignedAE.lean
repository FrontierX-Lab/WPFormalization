import Papers.WP.Proof.Local.ActualStarCutoff.Unboxed
import Papers.WP.Proof.Local.SourceWPOuterAssembly.Source

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SourceUnbox
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.SignedCutIntegral WP.V5.ActualSlots
open WP.V5.NativeRootBudget WP.V5.ActualStarCutoff WP.V5.Stage1.TrueCutRecording
variable {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
 (g M:ℕ)
include hF in
/-- The SAME signed child-product kernel vanishes AE outside the actual
source box. Both NN parts are genuinely represented and finite by the
existing child-product theorem; no toReal default zero is used. -/
theorem signed_root_WP_ae_zero (hg:WP.Stable g n)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
 (hLabels:SourceLabelsAgree A hc beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)(hLarge:M+2<g)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
   (∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   signedRootWPValue F D st M R hR j hj f x=0:=by
 have hp:=actual_outside_inner_ae_zero A hc W0 S D beta st hg hLabels h11 h20
   hConnected hEuler M R hR j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
   (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
 have hn:=actual_outside_inner_ae_zero A hc W0 S D beta st hg hLabels h11 h20
   hConnected hEuler M R hR j (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
   (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
 filter_upwards [hp,hn] with x hp hn
 intro hBad
 have hp0:(∫⁻Y:PieceTuple (G:=G) D x.val,
   carrierObservable W0 S D st M R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
     (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal ⟨x,Y⟩
       ∂pieceWP (G:=G) D x.val)=0:=by
   simpa only [outsideObservable,ite_eq_left hBad,Pi.zero_apply] using hp
 have hn0:(∫⁻Y:PieceTuple (G:=G) D x.val,
   carrierObservable W0 S D st M R j (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
     (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal ⟨x,Y⟩
       ∂pieceWP (G:=G) D x.val)=0:=by
   simpa only [outsideObservable,ite_eq_left hBad,Pi.zero_apply] using hn
 have hpE:(∫⁻Y:PieceTuple (G:=G) D x.val,
   rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x Y
     ∂pieceWP (G:=G) D x.val)=0:=by
   simpa only [rawSlotValue_positive_eq W0 S F hF,patternCarrierObservable_eq] using hp0
 have hnE:(∫⁻Y:PieceTuple (G:=G) D x.val,
   rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (negativeTest f) x Y
     ∂pieceWP (G:=G) D x.val)=0:=by
   change (∫⁻Y:PieceTuple (G:=G) D x.val,
     rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest (negateTest f)) x Y
       ∂pieceWP (G:=G) D x.val)=0
   simpa only [rawSlotValue_positive_eq W0 S F hF,patternCarrierObservable_eq,extend_negateTest] using hn0
 rw [signed_child_product_NN_parts W0 S F hF D st M g hConnected hEuler hLarge,
   hpE,hnE,ENNReal.toReal_zero,sub_self]

end WP.V5.SourceUnbox
