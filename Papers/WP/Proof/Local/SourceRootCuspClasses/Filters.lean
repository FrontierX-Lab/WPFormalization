import Papers.WP.Proof.Local.SourceCompleteLabels.Kernel
import Papers.WP.Proof.Local.GlobalPatternAllocation.Weights

/-! Exact root genus/cusp filters on actual complete pattern matches.
The full unrooted isomorphism, including root exchanges, is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.RootCuspClass
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.GlobalAllocation WP.V5.SlotMatching WP.V5.SourceLabels WP.V5.MatchingNormalization
open WP.V5.CutEdgeReindex WP.V5.Stage1.RootedClasses
variable {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0 a:ℕ)

/-- ALL actual roots satisfying the original genus/cusp type, and EVERY
complete nominal matching. No arbitrary root is treated as Aut-invariant. -/
def TypedMatching :=
 Σc:Fin D.components,{_M:NominalMatching D c p //D.genus c=h0 ∧cuspCount D c=a}

/-- Same complete assignments and FULL descriptor isomorphisms, filtered
by the actual original cusp histogram at the source root. -/
def FilteredGlobalMatching :=
 {A:GlobalAllocatedMatching D p g h0 //cutCuspHistogram A.1.val.2 (root p)=a}

/-- Regroup the two literal type predicates without any choice. -/
def typedGenusEquiv : TypedMatching D p h0 a≃
 {A:Σc:Fin D.components,{_M:NominalMatching D c p //D.genus c=h0} //cuspCount D A.1=a} where
 toFun A:=⟨⟨A.1,A.2.val,A.2.property.1⟩,A.2.property.2⟩
 invFun A:=⟨A.val.1,A.val.2.val,A.val.2.property,A.property⟩
 left_inv A:=by rcases A with ⟨c,⟨M,hg,hc⟩⟩;rfl
 right_inv A:=by rcases A with ⟨⟨c,⟨M,hg⟩⟩,hc⟩;rfl

variable (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

/-- The actual cusp class at the source root is preserved by the SAME
whole matching. Together with the existing root correspondence this is a
true two-sided original source type correspondence. -/
def typedGlobalEquiv : TypedMatching D p h0 a≃FilteredGlobalMatching D p g h0 a :=
 (typedGenusEquiv D p h0 a).trans
   ((allRootsAllocationEquiv D p g h0 hEuler st).subtypeEquiv (by
     intro A
     rcases A with ⟨c,⟨M,hg⟩⟩
     change cuspCount D c=a ↔cutCuspHistogram M.2.1 (root p)=a
     rw [nominal_root_cusps D c p M]))

/-- Cusp-filtered full matchings can be summed on the ORIGINAL root-cusp
assignment fibre, before any class/groupoid normalization. -/
def filteredAssignmentEquiv : FilteredGlobalMatching D p g h0 a≃
   Σz:RootCuspAssignments p g h0 a (n:=n),
   Σe:Fin r≃Fin (Fintype.card p.Edge),
     D.Isomorphism (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e) where
 toFun A:=⟨⟨A.val.1,A.property⟩,A.val.2⟩
 invFun A:=⟨⟨A.1.val,A.2⟩,A.1.property⟩
 left_inv A:=by rcases A with ⟨⟨z,e,I⟩,ha⟩;rfl
 right_inv A:=by rcases A with ⟨⟨z,ha⟩,e,I⟩;rfl

end WP.V5.RootCuspClass
