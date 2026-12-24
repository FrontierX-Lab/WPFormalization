import Papers.WP.Proof.Local.GlobalPatternAllocation.Properties
import Papers.WP.Proof.Local.MatchingNormalization.Finite

/-! Reparent the LITERAL whole matching into the ORIGINAL finite complete
allocation family. No genus/cusp model or class-count field is inserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.PatternKernel WP.V5.MatchingNormalization
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)(g:ℕ)

/-- The actual stable Euler/genus/cusp family, EVERY physical edge order
and a complete rooted match. This is literal data, without a desired bound. -/
def AllocatedMatching :=
 Σz:completeAssignments (skeleton p) {root p} (fun _=>D.genus c) (g:=g) (n:=n),
 Σe:Fin r≃Fin (Fintype.card p.Edge),
   {I:D.Isomorphism (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e) |
     I.vertexEquiv c=root p}

instance finiteAllocatedMatching : Finite (AllocatedMatching D c p g) :=by
 unfold AllocatedMatching
 infer_instance

@[instance_reducible] def allocatedMatchingFintype : Fintype (AllocatedMatching D c p g):=
 Fintype.ofFinite _

variable (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

/-- BOTH directions preserve the same original natural genus values,
original cusp map, edge bijection and both loop germs. -/
def allocationMatchingEquiv : NominalMatching D c p≃AllocatedMatching D c p g where
 toFun M:=⟨⟨(M.1,M.2.1),nominal_complete_assignment D c p M g hEuler st⟩,M.2.2⟩
 invFun A:=⟨A.1.val.1,A.1.val.2,A.2⟩
 left_inv M:=by rcases M with ⟨gen,cusps,e,I,hr⟩;rfl
 right_inv A:=by rcases A with ⟨⟨⟨gen,cusps⟩,hz⟩,e,I,hr⟩;rfl

/-- Finiteness from the ORIGINAL complete Euler family, even before
assuming a star/root-exterior representation. -/
@[instance_reducible] def allocationNominalMatchingFintype : Fintype (NominalMatching D c p) :=
 let _:=allocatedMatchingFintype D c p g
 Fintype.ofEquiv (AllocatedMatching D c p g) (allocationMatchingEquiv D c p g hEuler st).symm

/-- Arbitrary weights, including signed actual WP weights, reindex
through the complete allocation correspondence. -/
theorem weighted_complete_allocations {V:Type*}[AddCommMonoid V]
 (weight:AllocatedMatching D c p g→V) :
 let _:=allocatedMatchingFintype D c p g
 let _:=allocationNominalMatchingFintype D c p g hEuler st
 (∑M:NominalMatching D c p,weight (allocationMatchingEquiv D c p g hEuler st M))=
   ∑A:AllocatedMatching D c p g,weight A := by
 let _:=allocatedMatchingFintype D c p g
 let _:=allocationNominalMatchingFintype D c p g hEuler st
 exact Equiv.sum_comp (allocationMatchingEquiv D c p g hEuler st) weight

end WP.V5.GlobalAllocation
