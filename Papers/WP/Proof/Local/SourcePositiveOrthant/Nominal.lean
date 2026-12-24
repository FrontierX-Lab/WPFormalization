import Papers.WP.Proof.Local.SourcePositiveOrthant.PhysicalAE
import Papers.WP.Proof.Local.SourcePositiveOrthant.Integral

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
open WP.V5.NativeRootBudget WP.V5.Stage1.TrueCutRecording WP.V5.GlobalEdges WP.V5.PatternKernel
variable (T:MulticurveTopology.{u,v,w,z} G H){n k:ℕ}(p:SlotPattern k)(g h0:ℕ)
include hF T in
/-- Each original COMPLETE nominal genus/cusp allocation has a genuine
whole-positive-orthant absolute integral and exactly its original boxed
value. The actual source labels, true-root cutoff and the independent
boxed integrability producer are discharged internally. -/
theorem actual_nominal_integral_unboxed
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j)
 (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
 (hBudget:2*h0+cutCuspHistogram z.val.2 (root p)+k≤rootCap R j+2):
 let K:=fun x:PositiveLengths (Fintype.card p.Edge)=>
   actualPhysicalKernel F ((skeleton p).cutData z.val.1 z.val.2)
     (root p) (Finset.mem_filter.mp z.property).2 x R hR j hj f
 Integrable K positiveLengthMeasure ∧
 (∫x,K x ∂positiveLengthMeasure)=
   (∫x in physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
     K x ∂positiveLengthMeasure):=by
 dsimp only
 let Q:MulticurveCutData n (Fintype.card p.Edge):=(skeleton p).cutData z.val.1 z.val.2
 let e:Fin (Fintype.card p.Edge)≃Fin (Fintype.card p.Edge):=Equiv.refl _
 let E:=edgePullback Q e
 let st:∀v,WP.Stable (E.genus v) (E.boundaryCount v):=allocated_descriptor_stable p g h0 z e
 let mat:NominalMatching E (root p) p:=
   ⟨z.val.1,z.val.2,e,MulticurveCutData.Isomorphism.refl E,rfl⟩
 have hroot:legitimateRoot E (rootCap R j) (root p):=by
   apply (matching_legitimate_iff E (root p) p mat (rootCap R j)).mpr
   change 2*z.val.1 (root p)+cutCuspHistogram z.val.2 (root p)+k≤rootCap R j+2
   rw [complete_root_genus p g h0 z]
   exact hBudget
 let beta:=sourceCuspEquiv W0 g n hg
 have hLabels:SourceLabelsAgree A hc beta W0 hg:=fun X i=>sourceCuspEquiv_labels W0 g n hg X i
 have h11:(g,n)≠(1,1):=by intro h;have:=congrArg Prod.fst h;omega
 have h20:(g,n)≠(2,0):=by intro h;have:=congrArg Prod.fst h;omega
 have hz:=actual_physical_kernel_ae_zero W0 S F hF E st g (rootCap R j) hg beta hLabels
   h11 h20 (allocated_descriptor_connected p g h0 z e)
   (allocated_descriptor_euler p g h0 z e) hLarge (root p) hroot R hR j hj f
 obtain ⟨K,hK,hInt⟩:=exists_actual_family_nominal_outer_integrable W0 S
 have he:K=F:=family_ext W0 S K F hK hF
 cases he
 have hi:=hInt T g n hg h11 h20 R hR j hj hLarge f k p h0 z hBudget
 exact signed_integral_unbox (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) _ hz hi

end WP.V5.SourceUnbox
