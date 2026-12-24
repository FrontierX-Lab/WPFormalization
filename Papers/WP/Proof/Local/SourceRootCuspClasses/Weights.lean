import Papers.WP.Proof.Local.SourceRootCuspClasses.Filters

/-! Exact whole-class normalization with the ORIGINAL cusp-type filter.
Full cut automorphisms, loops and root exchanges remain in the groupoid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.RootCuspClass
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.Critical
open WP.V5.GlobalAllocation WP.V5.SourceLabels WP.V5.MatchingNormalization WP.V5.ConnectedIndex
open WP.V5.CutEdgeReindex WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0 a:ℕ)

@[instance_reducible] def filteredGlobalMatchingFintype :
 Fintype (FilteredGlobalMatching D p g h0 a) := by
 let : Fintype (GlobalAllocatedMatching D p g h0):=globalAllocatedMatchingFintype D p g h0
 unfold FilteredGlobalMatching
 infer_instance

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Arbitrary signed weights on the SAME original genus/cusp-map and
physical edge data, with exact full orientation-index cancellation. No
large-genus/root-invariance/exterior allocation is assumed as a field. -/
theorem filtered_class_assignment_sum
 (weight:(z:RootCuspAssignments p g h0 a (n:=n))→(Fin r≃Fin (Fintype.card p.Edge))→ℝ) :
 let _ : ∀o:T.Orbit g n r,Fintype (FilteredGlobalMatching (T.cut o) p g h0 a):=
   fun o=>filteredGlobalMatchingFintype (T.cut o) p g h0 a
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑A:FilteredGlobalMatching (T.cut o) p g h0 a,weight ⟨A.val.1,A.property⟩ A.val.2.1)=
 ∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),weight z e := by
 dsimp only
 let inst(o:T.Orbit g n r):Fintype (FilteredGlobalMatching (T.cut o) p g h0 a):=
   filteredGlobalMatchingFintype (T.cut o) p g h0 a
 let iso(o:T.Orbit g n r)(z:RootCuspAssignments p g h0 a (n:=n))
     (e:Fin r≃Fin (Fintype.card p.Edge)):
     Fintype ((T.cut o).Isomorphism (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)):=
   isomorphismFintype _ _
 have hr(o:T.Orbit g n r):
     (∑A:FilteredGlobalMatching (T.cut o) p g h0 a,weight ⟨A.val.1,A.property⟩ A.val.2.1)=
     ∑B:Σz:RootCuspAssignments p g h0 a (n:=n),Σe:Fin r≃Fin (Fintype.card p.Edge),
       (T.cut o).Isomorphism (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e),
       weight B.1 B.2.1:=by
   have h:=Equiv.sum_comp (filteredAssignmentEquiv (T.cut o) p g h0 a).symm
     (fun A:FilteredGlobalMatching (T.cut o) p g h0 a=>weight ⟨A.val.1,A.property⟩ A.val.2.1)
   exact h.symm
 simp_rw [hr,Fintype.sum_sigma,Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro z _hz
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro e _he
 simp_rw [←Finset.mul_sum]
 exact connected_class_matching_signed_normalization T _
   (allocated_descriptor_connected p g h0 z.val e) g
   (allocated_descriptor_euler p g h0 z.val e) (allocated_descriptor_stable p g h0 z.val e) _

end WP.V5.RootCuspClass
