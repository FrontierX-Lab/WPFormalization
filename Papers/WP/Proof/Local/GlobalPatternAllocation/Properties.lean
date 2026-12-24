import Papers.WP.Proof.Local.PatternKernel.Matching
import Papers.WP.Proof.Combinatorics.RootedClasses.Classes

/-! Actual complete pattern matches lie in the ORIGINAL finite complete
stable genus/cusp allocation family. No numeric assignment field is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.CarrierRecords WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.PatternKernel
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
 (M:NominalMatching D c p)

theorem nominal_root_genus : M.1 (root p)=D.genus c := by
 have h:=M.2.2.2.val.genus_eq c
 change M.1 (M.2.2.2.val.vertexEquiv c)=D.genus c at h
 rw [M.2.2.2.property] at h
 exact h

/-- Each original ambient cusp retains its exact nominal component. -/
theorem nominal_root_cusps : cutCuspHistogram M.2.1 (root p)=cuspCount D c := by
 rw [cutCuspHistogram_eq_card,Fintype.card_subtype]
 unfold cuspCount
 congr 1
 apply Finset.ext
 intro i
 simp only [Finset.mem_filter,Finset.mem_univ,true_and]
 have hi:=M.2.2.2.val.cusp_eq i
 change M.2.2.2.val.vertexEquiv (D.cuspVertex i)=M.2.1 i at hi
 constructor
 · intro h
   exact M.2.2.2.val.vertexEquiv.injective ((hi.trans h).trans M.2.2.2.property.symm)
 · intro h
   exact hi.symm.trans ((congrArg M.2.2.2.val.vertexEquiv h).trans M.2.2.2.property)

/-- ALL component genera, not only the root, keep the true Euler sum. -/
theorem nominal_genus_sum : (∑v:Fin D.components,D.genus v)=
 (∑v:Fin (Fintype.card (Vertex p)),M.1 v) := by
 have h:=M.2.2.2.val.vertexEquiv.sum_comp M.1
 calc
  _=∑v:Fin D.components,M.1 (M.2.2.2.val.vertexEquiv v):=by
    apply Finset.sum_congr rfl
    intro v _hv
    exact (M.2.2.2.val.genus_eq v).symm
  _=_:=h

/-- Original actual Euler gives the nominal Euler equation, including
r=0 and all impossible-prefix conventions of completeGenusFamily. -/
theorem nominal_euler (g:ℕ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components) :
 (∑v:Fin (Fintype.card (Vertex p)),M.1 v)+Fintype.card p.Edge+1=
   g+Fintype.card (Vertex p) := by
 have hsum:=nominal_genus_sum D c p M
 have hv:=Fintype.card_congr M.2.2.2.val.vertexEquiv
 have he:=Fintype.card_congr M.2.2.1
 simp only [Fintype.card_fin] at he hv
 change D.components=Fintype.card (Vertex p) at hv
 omega

/-- No natural genus allocation is discarded: complete family membership
is derived from the actual whole matching and its root/type identities. -/
theorem nominal_complete_assignment (g:ℕ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v)) :
 (M.1,M.2.1)∈completeAssignments (skeleton p) {root p}
   (fun _=>D.genus c) (g:=g) (n:=n) := by
 apply Finset.mem_filter.mpr
 refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
 · apply (completeGenusFamily_exact (skeleton p) (skeleton_connected p)
     {root p} (fun _=>D.genus c) g M.1).mpr
   refine ⟨?_,nominal_euler D c p M g hEuler⟩
   intro i hi
   have he:i=root p:=Finset.mem_singleton.mp hi
   subst i
   exact nominal_root_genus D c p M
 · exact nominal_stable D c p st M

end WP.V5.GlobalAllocation
