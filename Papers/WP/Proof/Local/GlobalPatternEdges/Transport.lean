import Papers.WP.Proof.Local.GlobalPatternAllocation.Descriptors
import Papers.WP.Proof.Local.PatternKernel.SlotIntegral

/-! Full actual complete-allocation WP kernels on EVERY physical edge
order have the same integral. The original physical comap/box is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalEdges
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses
open WP.V5.GlobalAllocation WP.V5.PatternKernel WP.V5.GenuineChildCut
variable {n r k:ℕ}(p:SlotPattern k)(g h0:ℕ)
 (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
 (e:Fin r≃Fin (Fintype.card p.Edge))
local notation "Q"=>CutSkeleton.cutData (skeleton p) (Prod.fst (Subtype.val z)) (Prod.snd (Subtype.val z))
local notation "E"=>edgePullback Q e

/-- Literal identity matching on the actual edge-pulled descriptor.
Every cusp/edge/germ is still in the object, without a choice field. -/
def identityMatching : NominalMatching E (root p) p :=
 ⟨z.val.1,z.val.2,e,MulticurveCutData.Isomorphism.refl E,rfl⟩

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
/-- EVERY actual physical edge order has the SAME canonical pattern
integral and equivalent genuine integrability, on the SAME full WP kernel. -/
theorem allocated_physical_integral
 (W R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (Integrable (fun x=>actualPhysicalKernel F E (root p) (allocated_descriptor_stable p g h0 z e)
     x R hR j hj f) ((positiveLengthMeasure (r:=r)).restrict (physicalBox r W)) ↔
   Integrable (fun y=>actualPhysicalKernel F Q (root p) (Finset.mem_filter.mp z.property).2
     y R hR j hj f) ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W))) ∧
 (∫x,actualPhysicalKernel F E (root p) (allocated_descriptor_stable p g h0 z e)
     x R hR j hj f ∂(positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
   ∫y,actualPhysicalKernel F Q (root p) (Finset.mem_filter.mp z.property).2
     y R hR j hj f ∂(positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W) := by
 let M:=identityMatching p g h0 z e
 have he:(fun x:PositiveLengths r=>nominalSignedKernel E (root p) p
     (allocated_descriptor_stable p g h0 z e) M F x.val (fun i=>(x.property i).le) R hR j hj f)=
   (fun x=>actualPhysicalKernel F E (root p) (allocated_descriptor_stable p g h0 z e)
     x R hR j hj f):=by
   funext x
   exact nominal_signed_kernel_eq E (root p) p (allocated_descriptor_stable p g h0 z e)
     M W0 S F hF x.val (fun i=>(x.property i).le) R hR j hj f
 have hn:nominalPhysicalKernel F E (root p) p (allocated_descriptor_stable p g h0 z e)
     M R hR j hj f=
   (fun y=>actualPhysicalKernel F Q (root p) (Finset.mem_filter.mp z.property).2
     y R hR j hj f):=rfl
 have h:=matching_physical_edge_integral F E (root p) p
   (allocated_descriptor_stable p g h0 z e) M R hR j hj f W
 simpa only [he,hn] using h

end WP.V5.GlobalEdges
