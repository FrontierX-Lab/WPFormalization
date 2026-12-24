import Papers.WP.Proof.Local.ActualCompleteKernelMean.ModelBound
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Uniform

/-! Uniform signed mean for one original source pattern, with its ACTUAL
I_f and complete genus/cusp kernel. All numerical convergence is discharged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.RootFunctional WP.V5.NativeRootBudget WP.V5.OuterAssembly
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

include hF in
/-- One original pattern's complete actual signed density, uniformly in
ALL original unit-bounded Borel tests. No desired error or own bound is input. -/
theorem original_pattern_signed_uniform
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j){k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (hBudget:2*h+a+k≤rootCap R j+2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let L:=fun f:BorelWindowTest R j=>fun y:PositiveLengths (Fintype.card p.Edge)=>
   (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
    wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
      fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
 (∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→Integrable (L f) mu) ∧
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
   Integrable (fun y=>literalExteriorKernel (n:=ns m) p F (gs m) h a st y R hR j hj f/(ns m:ℝ)) mu ∧
   |(∫y,literalExteriorKernel (n:=ns m) p F (gs m) h a st y R hR j hj f ∂mu)/(ns m:ℝ)-∫y,L f y ∂mu|≤eps:=by
 dsimp only
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let Kn:=fun (m:ℕ) (y:PositiveLengths (Fintype.card p.Edge))=>
  (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m) y.val/
   cuspVolume G (gs m) (ns m))/(ns m:ℝ)
 let K:=fun y:PositiveLengths (Fintype.card p.Edge)=>
   fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
 have hW:0≤W:=by dsimp [W];positivity
 have hKn:∀m,Measurable (Kn m):=fun m=>
  (measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m)).div_const _ |>.div_const _
 have hK:Measurable K:=measurable_original_fixedModel p h a st gs ns hg lam hlam hd
 have hLim:TendstoUniformlyOn Kn K atTop (physicalBox (Fintype.card p.Edge) W):=
  original_numeric_kernel_uniform p h a st gs ns hg lam hlam hd W hW
 obtain ⟨C0,_hC0,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
 obtain ⟨CK,hCK,hBK⟩:=bounded_original_fixedModel p h a st gs ns hg lam hlam hd W hW
 have hIntK (f:BorelWindowTest R j)(hf:∀t,|f.val t|≤1):=
  (hBound k p h a st hBudget f 1 zero_le_one hf CK K hCK hK hBK).1
 constructor
 · exact hIntK
 · intro eps heps
   obtain ⟨N,hN⟩:=actual_signed_root_uniform_transfer W0 S F hF R hR j hj p h a st hBudget Kn K hKn hK hLim eps heps
   refine ⟨N,?_⟩
   intro m hm f hf
   obtain ⟨CM,hCM,hBM⟩:=bounded_jointKernel_on_box (G:=G) (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m) W
   have hIntN:Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
    (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*Kn m y) mu:=
    (hBound k p h a st hBudget f 1 zero_le_one hf CM (Kn m) hCM (hKn m) hBM).1
   have hEq (y:PositiveLengths (Fintype.card p.Edge)):
    literalExteriorKernel (n:=ns m) p F (gs m) h a st y R hR j hj f/(ns m:ℝ)=
    (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*Kn m y:=by
     simpa only [rootIntegralAt,sourceRootLengths,Kn] using
      original_signed_density_div_cusps p F (gs m) h a st y R hR j hj f
   refine ⟨hIntN.congr (Filter.Eventually.of_forall fun y=>(hEq y).symm),?_⟩
   have herr:=hN m hm f hf
   have hdiff:(fun y:PositiveLengths (Fintype.card p.Edge)=>
    (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*(Kn m y-K y))=
    (fun y=>(sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*Kn m y-
     (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*K y):=by
      funext y;ring
   rw [hdiff,integral_sub hIntN (hIntK f hf)] at herr
   rw [←integral_div]
   have heInt:(∫y,literalExteriorKernel (n:=ns m) p F (gs m) h a st y R hR j hj f/(ns m:ℝ) ∂mu)=
    ∫y,(sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*Kn m y ∂mu:=by
      apply integral_congr_ae;exact Filter.Eventually.of_forall hEq
   rw [heInt]
   exact herr

end WP.V5.CompleteMean
