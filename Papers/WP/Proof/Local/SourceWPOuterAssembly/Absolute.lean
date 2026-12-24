import Papers.WP.Proof.Local.SourceWPOuterAssembly.BoundedPhysicalKernel
import Papers.WP.Proof.Local.GlobalPatternEdges.Transport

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
namespace WP.V5.OuterAssembly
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
 (T:MulticurveTopology.{u,v,w,z} G H){n r:ℕ}(g M:ℕ)

open WP.V5.RootType WP.V5.RootCuspClass WP.V5.Local.CutSlot

open WP.V5.GenuineChildCut WP.V5.PatternKernel WP.V5.SignedCutIntegral WP.V5.NativeRootBudget WP.V5.RootType

open WP.V5.GlobalEdges

include hF in
/-- Every actual complete genus/cusp/edge term is absolutely integrable, including finite spheres. -/
theorem actual_allocation_edge_integrable_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)
 (z:RootCuspAssignments p g h0 a (n:=n))
 (e:Fin r≃Fin (Fintype.card p.Edge)) :
 Integrable (fun x=>actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
   (root p) (allocated_descriptor_stable p g h0 z.val e) x R hR j hj f)
   (orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 exact actual_physical_kernel_integrable W0 S F hF _ _ _ _ R (by positivity) hR j hj f

include hF T in
/-- Every original complete genus/cusp/edge term is genuinely integrable
for the SAME actual F. The independently produced nominal family is made
equal by true family_ext; no desired integrability premise is introduced. -/
theorem actual_allocation_edge_integrable
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j)(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)
 (hBudget:2*h0+a+k≤rootCap R j+2)(z:RootCuspAssignments p g h0 a (n:=n))
 (e:Fin r≃Fin (Fintype.card p.Edge)) :
 Integrable (fun x=>actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
   (root p) (allocated_descriptor_stable p g h0 z.val e) x R hR j hj f)
   (orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 exact actual_allocation_edge_integrable_all_signatures W0 S F hF g R hR j hj f k p h0 a z e

/-- Literal full allocation block at one original bounded source type. -/
def physicalAllocationBlock (k h0 a:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) : ℝ :=
 ∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
   actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (root p) (allocated_descriptor_stable p g h0 z.val e) x R hR j hj f

include hF in
theorem physicalAllocationBlock_integrable_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(k h0 a:ℕ) :
 Integrable (physicalAllocationBlock (n:=n) F g k h0 a R hR j hj f)
   (orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 unfold physicalAllocationBlock
 apply integrable_finsetSum
 intro p _hp
 apply integrable_finsetSum
 intro z _hz
 apply integrable_finsetSum
 intro e _he
 exact actual_allocation_edge_integrable_all_signatures W0 S F hF g R hR j hj f k p h0 a z e

include hF T in
/-- Finite true original allocation blocks are absolutely integrable. -/
theorem physicalAllocationBlock_integrable
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j)(k h0 a:ℕ)(hBudget:2*h0+a+k≤rootCap R j+2) :
 Integrable (physicalAllocationBlock (n:=n) F g k h0 a R hR j hj f)
   (orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 exact physicalAllocationBlock_integrable_all_signatures W0 S F hF g R hR j hj f k h0 a

include hF T in
/-- The whole genuine source allocation kernel has an actual absolute
integrability proof. Neither cancellation nor a default integral is used. -/
theorem allocationPhysicalSum_integrable
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j) :
 Integrable (allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f)
   (orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 unfold allocationPhysicalSum
 apply integrable_finsetSum
 intro k _hk
 apply Integrable.const_mul
 apply integrable_finsetSum
 intro h0 _hh0
 apply integrable_finsetSum
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hb]
   exact physicalAllocationBlock_integrable W0 S F hF T g hg R hR j hj hLarge f k.val h0.val a.val hb
 · simp only [ite_eq_right hb]
   exact integrable_zero _ _ _

end WP.V5.OuterAssembly
