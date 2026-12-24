import Papers.WP.Proof.Local.SourceRootCuspClasses.Actual
import Papers.WP.Proof.Local.GlobalPatternEdges.Budgets

/-! The source's literal actual-root type filter equals the complete
matching fibre, with root stability derived from its SAME actual cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.RootCuspClass
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.GlobalAllocation WP.V5.SourceLabels WP.V5.SlotMatching WP.V5.GlobalEdges
variable {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0 a:ℕ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

def typedRootEquiv : TypedMatching D p h0 a≃
 Σc:{c:Fin D.components //D.genus c=h0 ∧cuspCount D c=a},NominalMatching D c.val p where
 toFun A:=⟨⟨A.1,A.2.property⟩,A.2.val⟩
 invFun A:=⟨A.1.val,A.2,A.1.property⟩
 left_inv A:=by rcases A with ⟨c,⟨M,h⟩⟩;rfl
 right_inv A:=by rcases A with ⟨⟨c,h⟩,M⟩;rfl

include st in
/-- Original root genus, original cusp count and all physical slots imply
root stability; no stable-type result is appended as a field. -/
theorem typed_root_stable (A:TypedMatching D p h0 a) : WP.Stable h0 (a+k) := by
 have h:=st A.1
 rw [matching_boundary_count D A.1 p A.2.val,
   nominal_root_cusps D A.1 p A.2.val,A.2.property.1,A.2.property.2] at h
 exact h

/-- The exact flat source filter, with each complete matching once. -/
theorem flat_root_type_matching_sum (weight:Fin D.components→ℝ) :
 let _ : ∀c:Fin D.components,Fintype (NominalMatching D c p):=
   fun c=>allocationNominalMatchingFintype D c p g hEuler st
 let _:=typedMatchingFintype D p g h0 a hEuler st
 (∑c:Fin D.components,if D.genus c=h0 ∧cuspCount D c=a then
   ∑_M:NominalMatching D c p,weight c else 0)=
 ∑A:TypedMatching D p h0 a,weight A.1 := by
 dsimp only
 let inst(c:Fin D.components):Fintype (NominalMatching D c p):=
   allocationNominalMatchingFintype D c p g hEuler st
 let _:=typedMatchingFintype D p g h0 a hEuler st
 let pred(c:Fin D.components):Prop:=D.genus c=h0 ∧cuspCount D c=a
 let f(c:Fin D.components):ℝ:=∑_M:NominalMatching D c p,weight c
 have h1:(∑c:Fin D.components,if pred c then f c else 0)=
     ∑c∈Finset.univ.filter pred,f c:=(Finset.sum_filter pred f).symm
 have h2:(∑c∈Finset.univ.filter pred,f c)=∑c:{c:Fin D.components //pred c},f c.val:=
   Finset.sum_subtype _ (by intro c;simp only [Finset.mem_filter,Finset.mem_univ,true_and]) f
 have h3:(∑c:{c:Fin D.components //pred c},f c.val)=
     ∑A:Σc:{c:Fin D.components //pred c},NominalMatching D c.val p,weight A.1.val:=
   (Fintype.sum_sigma (fun A:Σc:{c:Fin D.components //pred c},NominalMatching D c.val p=>weight A.1.val)).symm
 have h4:(∑A:Σc:{c:Fin D.components //pred c},NominalMatching D c.val p,weight A.1.val)=
     ∑A:TypedMatching D p h0 a,weight A.1:=
   Equiv.sum_comp (typedRootEquiv D p h0 a).symm (fun A:TypedMatching D p h0 a=>weight A.1)
 exact h1.trans (h2.trans (h3.trans h4))

end WP.V5.RootCuspClass
