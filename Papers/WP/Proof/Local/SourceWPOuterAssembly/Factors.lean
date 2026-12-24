import Papers.WP.Proof.Local.SourceWPOuterAssembly.Pointwise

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

/-- The complete original source allocation sum, retaining every physical
edge order, all cusp labels and ONE physical Jacobian on actual lengths. -/
def allocationPhysicalSum
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) : ℝ :=
 ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (M+3),∑a:Fin (M+3),if 2*h0.val+a.val+k.val≤M+2 then
     ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h0.val a.val (n:=n),
       ∑e:Fin r≃Fin (Fintype.card p.Edge),
         actualPhysicalKernel F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
           (root p) (allocated_descriptor_stable p g h0.val z.val e) x R hR j hj f else 0

/-- The SAME physical Jacobian distributes through the exact finite
source indices. No twist or volume factor is inserted. -/
theorem allocationPhysicalSum_eq
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths r) :
 (∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (M+3),∑a:Fin (M+3),if 2*h0.val+a.val+k.val≤M+2 then
     allocationClassKernel (n:=n) F g k.val h0.val a.val x.val
       (fun i=>(x.property i).le) R hR j hj f else 0)*∏i,x.val i=
 allocationPhysicalSum (n:=n) F g M R hR j hj f x := by
 unfold allocationPhysicalSum allocationClassKernel actualPhysicalKernel
 simp only [Finset.sum_mul,mul_assoc,ite_mul,zero_mul]

/-- Exact original coefficient on the full orbifold volume convention. -/
theorem original_case_coefficient_real
 (R:ℝ)(j:ℕ)(q:CutCase T g n R j) :
 (caseCoefficient T g n R j q).toReal=
   (q.1.val.factorial:ℝ)⁻¹*(T.coefficient q.2).toReal := by
 rw [caseCoefficient,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
 rfl

include hF in
/-- Original actual case sum at a fixed edge count, after the TRUE full
class matching normalization. The original ordered-edge 1/r! is explicit. -/
theorem actual_case_sum_eq_source_allocations
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (rr:Fin (rootCap R j+3))(x:PositiveLengths rr.val) :
 (∑o:T.Orbit g n rr.val,typeExpandedCase F T g n R hR j hj f ⟨rr,o⟩ x)=
   (rr.val.factorial:ℝ)⁻¹*allocationPhysicalSum (n:=n) F g (rootCap R j) R hR j hj f x := by
 unfold typeExpandedCase
 simp_rw [original_case_coefficient_real]
 have hm:(∑o:T.Orbit g n rr.val,
     ((rr.val.factorial:ℝ)⁻¹*(T.coefficient o).toReal*
       rootTypeExpandedValue (T.cut o) g (T.cut_euler o) (T.cut_stable o) (rootCap R j)
         (fun c=>actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x.val
           (fun i=>(x.property i).le) R hR j hj f))*∏i,x.val i)=
     (rr.val.factorial:ℝ)⁻¹*((∑o:T.Orbit g n rr.val,(T.coefficient o).toReal*
       rootTypeExpandedValue (T.cut o) g (T.cut_euler o) (T.cut_stable o) (rootCap R j)
         (fun c=>actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x.val
           (fun i=>(x.property i).le) R hR j hj f))*∏i,x.val i):=by
   simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
 rw [hm,actual_class_root_type_sum W0 S F hF T g (rootCap R j) x.val
   (fun i=>(x.property i).le) R hR j hj f]
 rw [allocationPhysicalSum_eq]

end WP.V5.OuterAssembly
