import Papers.WP.Proof.Local.GlobalPatternAllocation.Descriptors
import Papers.WP.Proof.Local.ConnectedCutIndex.Weights

/-! Finite full-cut groupoid summation to EVERY original stable Euler
allocation. The full index cancels only after all whole matches are counted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.GlobalAllocation
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.Critical
open WP.V5.CutEdgeReindex WP.V5.MatchingNormalization WP.V5.ConnectedIndex
open WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0:ℕ)

/-- Literal finite complete assignment / edge / whole-isomorphism space. -/
@[instance_reducible] def globalAllocatedMatchingFintype :
 Fintype (GlobalAllocatedMatching D p g h0) := by
 let inst (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
   (e:Fin r≃Fin (Fintype.card p.Edge)):
     Fintype (D.Isomorphism (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e)):=
       isomorphismFintype _ _
 unfold GlobalAllocatedMatching
 infer_instance

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Exact full index cancellation across ALL original classes for arbitrary
signed weights on the SAME complete genus/cusp and physical-edge data.
There is no large-genus, star-root, or vertex-rigidity premise. -/
theorem all_class_complete_allocation_sum
 (weight:(z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))→
   (Fin r≃Fin (Fintype.card p.Edge))→ℝ) :
 let _ : ∀o:T.Orbit g n r,Fintype (GlobalAllocatedMatching (T.cut o) p g h0):=
   fun o=>globalAllocatedMatchingFintype (T.cut o) p g h0
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑A:GlobalAllocatedMatching (T.cut o) p g h0,weight A.1 A.2.1)=
   ∑z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n),
     ∑e:Fin r≃Fin (Fintype.card p.Edge),weight z e := by
 dsimp only
 let inst (o:T.Orbit g n r):Fintype (GlobalAllocatedMatching (T.cut o) p g h0):=
   globalAllocatedMatchingFintype (T.cut o) p g h0
 let iso (o:T.Orbit g n r)
   (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
   (e:Fin r≃Fin (Fintype.card p.Edge)):
     Fintype ((T.cut o).Isomorphism (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e)):=
       isomorphismFintype _ _
 change (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑A:Σz:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n),
     Σe:Fin r≃Fin (Fintype.card p.Edge),
       (T.cut o).Isomorphism (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e),
         weight A.1 A.2.1)=_
 simp_rw [Fintype.sum_sigma]
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro z _hz
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro e _he
 simp_rw [←Finset.mul_sum]
 exact connected_class_matching_signed_normalization T _
   (allocated_descriptor_connected p g h0 z e) g
   (allocated_descriptor_euler p g h0 z e) (allocated_descriptor_stable p g h0 z e) _

end WP.V5.GlobalAllocation
