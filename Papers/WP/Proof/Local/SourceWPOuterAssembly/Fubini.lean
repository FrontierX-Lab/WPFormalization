import Papers.WP.Proof.Local.SourceWPOuterAssembly.Absolute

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

include hF T in
/-- Literal integral sum for one source allocation block, before any
physical edge-order factorial has been cancelled. -/
def physicalAllocationBlockIntegral (k h0 a:ℕ)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
   ∫x,actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (root p) (allocated_descriptor_stable p g h0 z.val e) x R hR j hj f
     ∂orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

include hF in
theorem integral_physicalAllocationBlock_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(k h0 a:ℕ) :
 (∫x,physicalAllocationBlock (n:=n) F g k h0 a R hR j hj f x
   ∂orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 physicalAllocationBlockIntegral (n:=n) (r:=r) F g k h0 a R hR j hj f := by
 let mu:=orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
 let ker(p:SlotPattern k)(z:RootCuspAssignments p g h0 a (n:=n))
     (e:Fin r≃Fin (Fintype.card p.Edge))(x:PositiveLengths r):ℝ:=
   actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (root p) (allocated_descriptor_stable p g h0 z.val e) x R hR j hj f
 have hE(p:SlotPattern k)(z:RootCuspAssignments p g h0 a (n:=n))(e:Fin r≃Fin (Fintype.card p.Edge)):
     Integrable (ker p z e) mu:=
   actual_allocation_edge_integrable_all_signatures W0 S F hF g R hR j hj f k p h0 a z e
 have hZ(p:SlotPattern k)(z:RootCuspAssignments p g h0 a (n:=n)):
     Integrable (fun x=>∑e:Fin r≃Fin (Fintype.card p.Edge),ker p z e x) mu:=
   integrable_finsetSum Finset.univ (fun e _he=>hE p z e)
 have hP(p:SlotPattern k):Integrable (fun x=>∑z:RootCuspAssignments p g h0 a (n:=n),
     ∑e:Fin r≃Fin (Fintype.card p.Edge),ker p z e x) mu:=
   integrable_finsetSum Finset.univ (fun z _hz=>hZ p z)
 change (∫x,∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),
   ∑e:Fin r≃Fin (Fintype.card p.Edge),ker p z e x ∂mu)=
   ∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),
     ∑e:Fin r≃Fin (Fintype.card p.Edge),∫x,ker p z e x ∂mu
 rw [integral_finsetSum Finset.univ (fun p _hp=>hP p)]
 apply Finset.sum_congr rfl
 intro p _hp
 rw [integral_finsetSum Finset.univ (fun z _hz=>hZ p z)]
 apply Finset.sum_congr rfl
 intro z _hz
 exact integral_finsetSum Finset.univ (fun e _he=>hE p z e)

include hF T in
/-- Original allocation/genus/cusp/edge sums commute with the signed
integral because EACH actual term has its own genuine absolute proof. -/
theorem integral_physicalAllocationBlock
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j)(k h0 a:ℕ)(hBudget:2*h0+a+k≤rootCap R j+2) :
 (∫x,physicalAllocationBlock (n:=n) F g k h0 a R hR j hj f x
   ∂orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 physicalAllocationBlockIntegral (n:=n) (r:=r) F g k h0 a R hR j hj f := by
 exact integral_physicalAllocationBlock_all_signatures W0 S F hF g R hR j hj f k h0 a

/-- Full source root-type sum after genuine signed finite Fubini. -/
def sourceTypeIntegralSum
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       physicalAllocationBlockIntegral (n:=n) (r:=r) F g k.val h0.val a.val R hR j hj f else 0

include hF in
theorem integral_allocationPhysicalSum_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j) :
 (∫x,allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x
   ∂orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 sourceTypeIntegralSum (n:=n) (r:=r) F g R hR j hj f := by
 let mu:=orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
 let block(k h0 a:Fin (rootCap R j+3))(x:PositiveLengths r):ℝ:=
   if 2*h0.val+a.val+k.val≤rootCap R j+2 then
     physicalAllocationBlock (n:=n) F g k.val h0.val a.val R hR j hj f x else 0
 have hA(k h0 a:Fin (rootCap R j+3)):Integrable (block k h0 a) mu:=by
   by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
   · simp only [block,ite_eq_left hb]
     exact physicalAllocationBlock_integrable_all_signatures W0 S F hF g R hR j hj f k.val h0.val a.val
   · simp only [block,ite_eq_right hb]
     exact integrable_zero _ _ _
 have hH(k h0:Fin (rootCap R j+3)):Integrable (fun x=>∑a,block k h0 a x) mu:=
   integrable_finsetSum Finset.univ (fun a _ha=>hA k h0 a)
 have hK(k:Fin (rootCap R j+3)):Integrable (fun x=>(k.val.factorial:ℝ)⁻¹*
     ∑h0,∑a,block k h0 a x) mu:=
   (integrable_finsetSum Finset.univ (fun h0 _hh0=>hH k h0)).const_mul _
 change (∫x,∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*∑h0,∑a,block k h0 a x ∂mu)=_
 rw [integral_finsetSum Finset.univ (fun k _hk=>hK k)]
 unfold sourceTypeIntegralSum
 apply Finset.sum_congr rfl
 intro k _hk
 rw [integral_const_mul]
 congr 1
 rw [integral_finsetSum Finset.univ (fun h0 _hh0=>hH k h0)]
 apply Finset.sum_congr rfl
 intro h0 _hh0
 rw [integral_finsetSum Finset.univ (fun a _ha=>hA k h0 a)]
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [block,ite_eq_left hb]
   exact integral_physicalAllocationBlock_all_signatures W0 S F hF g R hR j hj f k.val h0.val a.val
 · simp only [block,ite_eq_right hb,integral_zero]

include hF T in
/-- The complete finite source root-type sum is interchanged with the
actual outer integral using independently proved termwise integrability. -/
theorem integral_allocationPhysicalSum
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j) :
 (∫x,allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x
   ∂orderedLengthMeasure r (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))=
 sourceTypeIntegralSum (n:=n) (r:=r) F g R hR j hj f := by
 exact integral_allocationPhysicalSum_all_signatures W0 S F hF g R hR j hj f

end WP.V5.OuterAssembly
