import Papers.WP.Proof.Local.SourcePositiveOrthant.SignedAE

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
open WP.V5.PatternKernel
open WP.V5.NativeRootBudget WP.V5.ActualStarCutoff WP.V5.Stage1.TrueCutRecording
variable {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
 (g M:ℕ)
/-- Actual large-genus root isolation keeps ALL other child WP volumes.
This is finite algebra after the OWN uniqueness theorem, with no sign or
root-invariance assumption. -/
theorem root_factor_eq_signed_WP
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)(hLarge:M+2<g)
 (c:Fin D.components)(hc:legitimateRoot D M c)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r):
 actualChildSignedFactor F D st c x.val (fun e=>(x.property e).le) R hR j hj f=
   signedRootWPValue F D st M R hR j hj f x:=by
 symm
 change (∑v:Fin D.components,if legitimateRoot D M v then
   actualChildSignedFactor F D st v x.val (fun e=>(x.property e).le) R hR j hj f else 0)=_
 exact sum_legitimateRoot_eq M g hLarge hConnected hEuler c hc _

include hF in
/-- EACH literal actual signed root-times-exterior kernel vanishes AE
outside the source box, not merely their finite signed total. -/
theorem actual_physical_kernel_ae_zero (hg:WP.Stable g n)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
 (hLabels:SourceLabelsAgree A hc beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)(hLarge:M+2<g)
 (c:Fin D.components)(hc:legitimateRoot D M c)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
   (∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   actualPhysicalKernel F D c st x R hR j hj f=0:=by
 have hz:=signed_root_WP_ae_zero W0 S F hF D st g M hg beta hLabels h11 h20
   hConnected hEuler hLarge R hR j hj f
 filter_upwards [hz] with x hx
 intro hBad
 unfold actualPhysicalKernel
 rw [root_factor_eq_signed_WP F D st g M hConnected hEuler hLarge c hc,
   hx hBad,zero_mul]

end WP.V5.SourceUnbox
