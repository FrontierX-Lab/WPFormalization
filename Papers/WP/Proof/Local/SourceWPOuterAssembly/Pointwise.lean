import Papers.WP.Proof.Local.SourceRootCuspClasses.Joint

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

/-- The literal actual-root part at one fixed original source type. -/
def typedClassKernel (o:T.Orbit g n r)(k h0 a:ℕ)
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑c:Fin (T.cut o).components,if (T.cut o).genus c=h0 ∧cuspCount (T.cut o) c=a then
   patternRootValue (T.cut o) c g (T.cut_euler o) (T.cut_stable o) k
     (actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f) else 0

/-- SAME actual complete allocations and physical edge orders after full
class normalization. No external genus/cusp label has been discarded. -/
def allocationClassKernel (k h0 a:ℕ)
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
   actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (allocated_descriptor_stable p g h0 z.val e) (root p) x hx R hR j hj f

include hF in
theorem typed_class_kernel_eq_allocations (k h0 a:ℕ)
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*typedClassKernel F T g o k h0 a x hx R hR j hj f)=
 allocationClassKernel (n:=n) F g k h0 a x hx R hR j hj f :=
 actual_flat_class_pattern_sum W0 S F hF T g h0 a x hx R hR j hj f

/-- Reassociate the ORIGINAL budget with its actual type fibre. -/
theorem root_type_budget_reassociate (o:T.Orbit g n r)
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 rootTypeExpandedValue (T.cut o) g (T.cut_euler o) (T.cut_stable o) M
   (fun c=>actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f)=
 ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (M+3),∑a:Fin (M+3),if 2*h0.val+a.val+k.val≤M+2 then
     typedClassKernel F T g o k.val h0.val a.val x hx R hR j hj f else 0 := by
 unfold rootTypeExpandedValue
 apply Finset.sum_congr rfl
 intro k _hk
 congr 1
 apply Finset.sum_congr rfl
 intro h0 _hh0
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤M+2
 · simp only [hb,and_true,ite_true,typedClassKernel]
 · simp only [hb,and_false,ite_false,Finset.sum_const_zero]

/-- A finite Fubini identity ONLY for these actual root-type/class indices;
no infinite signed sum or unproved integrability is used. -/
theorem class_type_indices_commute (term:T.Orbit g n r→Fin (M+3)→Fin (M+3)→Fin (M+3)→ℝ) :
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*∑h0:Fin (M+3),∑a:Fin (M+3),term o k h0 a)=
 ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*∑h0:Fin (M+3),∑a:Fin (M+3),
   ∑o:T.Orbit g n r,(T.coefficient o).toReal*term o k h0 a := by
 simp_rw [Finset.mul_sum]
 have hm(o:T.Orbit g n r)(k h0 a:Fin (M+3)):
     (T.coefficient o).toReal*((k.val.factorial:ℝ)⁻¹*term o k h0 a)=
       (k.val.factorial:ℝ)⁻¹*((T.coefficient o).toReal*term o k h0 a):=mul_left_comm _ _ _
 simp_rw [hm]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k _hk
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro h0 _hh0
 exact Finset.sum_comm

include hF in
/-- Exact original full-class root-type expansion at each physical vector.
The full automorphism coefficient cancels ONLY after ALL whole matchings;
all bounded root types and complete exterior allocations remain explicit. -/
theorem actual_class_root_type_sum
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   rootTypeExpandedValue (T.cut o) g (T.cut_euler o) (T.cut_stable o) M
     (fun c=>actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f))=
 ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
   ∑h0:Fin (M+3),∑a:Fin (M+3),if 2*h0.val+a.val+k.val≤M+2 then
     allocationClassKernel (n:=n) F g k.val h0.val a.val x hx R hR j hj f else 0 := by
 simp_rw [root_type_budget_reassociate F T g M]
 rw [class_type_indices_commute]
 apply Finset.sum_congr rfl
 intro k _hk
 congr 1
 apply Finset.sum_congr rfl
 intro h0 _hh0
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hb:2*h0.val+a.val+k.val≤M+2
 · simp only [ite_eq_left hb]
   exact typed_class_kernel_eq_allocations W0 S F hF T g k.val h0.val a.val x hx R hR j hj f
 · simp only [ite_eq_right hb,mul_zero,Finset.sum_const_zero]

end WP.V5.OuterAssembly
