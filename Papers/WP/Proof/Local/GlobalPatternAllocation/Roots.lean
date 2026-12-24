import Papers.WP.Proof.Local.GlobalPatternAllocation.Fibres

/-! Sum EVERY actual root, then retain the full (unrooted) complete
isomorphism. The original root genus is a genuine filter, not a selected root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.PatternKernel WP.V5.MatchingNormalization
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0:ℕ)

/-- Same original complete assignments, all actual edge orders, and
FULL descriptor isomorphisms, with no arbitrary Fin root in the object. -/
def GlobalAllocatedMatching :=
 Σz:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n),
 Σe:Fin r≃Fin (Fintype.card p.Edge),
   D.Isomorphism (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e)

/-- Root genus is specified by the original complete finite family. -/
theorem complete_root_genus
 (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n)) :
 z.val.1 (root p)=h0 := by
 have hz:=(Finset.mem_product.mp (Finset.mem_filter.mp z.property).1).1
 exact ((completeGenusFamily_exact (skeleton p) (skeleton_connected p)
   {root p} (fun _=>h0) g z.val.1).mp hz).1 (root p) (Finset.mem_singleton_self _)

variable (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

/-- TRUE global correspondence at each original pattern and root genus:
all actual roots and complete nominal matches become complete assignments
and FULL isomorphisms. Vertex/root exchanges are retained exactly once. -/
def allRootsAllocationEquiv :
 (Σc:Fin D.components,{_M:NominalMatching D c p //D.genus c=h0})≃
   GlobalAllocatedMatching D p g h0 where
 toFun A:=by
   rcases A with ⟨c,⟨M,hg⟩⟩
   have hm:=nominal_complete_assignment D c p M g hEuler st
   have eq:=congrArg (fun h0:ℕ=>completeAssignments (skeleton p) {root p}
     (fun _=>h0) (g:=g) (n:=n)) hg
   have hz:(M.1,M.2.1)∈completeAssignments (skeleton p) {root p}
       (fun _=>h0) (g:=g) (n:=n):=eq ▸ hm
   exact ⟨⟨(M.1,M.2.1),hz⟩,M.2.2.1,M.2.2.2.val⟩
 invFun A:=by
   let I:=A.2.2
   let c:=I.vertexEquiv.symm (root p)
   let M:NominalMatching D c p:=⟨A.1.val.1,A.1.val.2,A.2.1,I,I.vertexEquiv.apply_symm_apply _⟩
   refine ⟨c,M,?_⟩
   exact (nominal_root_genus D c p M).symm.trans (complete_root_genus p g h0 A.1)
 left_inv A:=by
   rcases A with ⟨c,⟨⟨gen,cusps,e,I,hr⟩,hg⟩⟩
   have hc:I.vertexEquiv.symm (root p)=c:=by
     apply I.vertexEquiv.injective
     exact (I.vertexEquiv.apply_symm_apply _).trans hr.symm
   cases hc
   rfl
 right_inv A:=by
   rcases A with ⟨⟨⟨gen,cusps⟩,hz⟩,e,I⟩
   rfl

end WP.V5.GlobalAllocation
