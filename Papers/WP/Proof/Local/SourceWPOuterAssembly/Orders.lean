import Papers.WP.Proof.Local.SourceWPOuterAssembly.Fubini
import Papers.WP.Proof.Local.GlobalPatternEdges.Orders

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

/-- Original physical edge-count sum commutes with the bounded root-type
indices; this is finite algebra before applying the genuine edge changes. -/
theorem edge_root_indices_commute (B:ℕ)
 (term:Fin (B+1)→Fin (B+1)→Fin (B+1)→Fin (B+1)→ℝ) :
 (∑rr:Fin (B+1),(rr.val.factorial:ℝ)⁻¹*
   ∑k:Fin (B+1),(k.val.factorial:ℝ)⁻¹*∑h0:Fin (B+1),∑a:Fin (B+1),term rr k h0 a)=
 ∑k:Fin (B+1),(k.val.factorial:ℝ)⁻¹*∑h0:Fin (B+1),∑a:Fin (B+1),
   ∑rr:Fin (B+1),(rr.val.factorial:ℝ)⁻¹*term rr k h0 a := by
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k _hk
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro h0 _hh0
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a _ha
 apply Finset.sum_congr rfl
 intro rr _hrr
 ring

/-- Original complete genus/cusp-map formula, after ALL actual edge orders
and their true inverse-r! factor have cancelled. The slot 1/k! remains. -/
def canonicalSourceIntegral
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
     if 2*h0.val+a.val+k.val≤rootCap R j+2 then
       ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h0.val a.val (n:=n),
         ∫y,actualPhysicalKernel F ((skeleton p).cutData z.val.val.1 z.val.val.2)
           (root p) (Finset.mem_filter.mp z.val.property).2 y R hR j hj f
           ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) else 0

include hF in
theorem ordered_source_eq_canonical_all_signatures
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j) :
 orderedSourceIntegral (n:=n) F g R hR j hj f=
 canonicalSourceIntegral (n:=n) F g R hR j hj f := by
 unfold orderedSourceIntegral
 simp_rw [integral_allocationPhysicalSum_all_signatures W0 S F hF g R hR j hj]
 unfold sourceTypeIntegralSum
 rw [edge_root_indices_commute]
 unfold canonicalSourceIntegral
 apply Finset.sum_congr rfl
 intro k _hk
 congr 1
 apply Finset.sum_congr rfl
 intro h0 _hh0
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hb]
   unfold physicalAllocationBlockIntegral
   simp_rw [Finset.mul_sum]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro p _hp
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro z _hz
   have he:Fintype.card p.Edge≤rootCap R j+2:=by
     rw [p.edge_count]
     have hk:=k.isLt
     omega
   simpa only [Finset.mul_sum,orderedLengthMeasure] using
     all_edge_counts_integral W0 S F hF p g h0.val z.val
       (rootCap R j+2) he (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) R hR j hj f
 · simp only [ite_eq_right hb,mul_zero,Finset.sum_const_zero]

include hF T in
/-- The original edge-factorial is eliminated by genuine physical edge
bijections and their measure-preserving changes, after justified signed
Fubini. Impossible edge counts vanish, including all r=0 conventions. -/
theorem ordered_source_eq_canonical
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
 (f:BorelWindowTest R j) :
 orderedSourceIntegral (n:=n) F g R hR j hj f=
 canonicalSourceIntegral (n:=n) F g R hR j hj f := by
 exact ordered_source_eq_canonical_all_signatures W0 S F hF g R hR j hj f

end WP.V5.OuterAssembly
