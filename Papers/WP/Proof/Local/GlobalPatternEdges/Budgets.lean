import Papers.WP.Proof.Local.GlobalPatternAllocation.Properties
import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Labels
import Papers.WP.Proof.Local.GenuineCutSupport.Objects

/-! Complete matching data derive the SAME actual star, slot count, cusp
count and original root-complexity filter. No geometric/result field is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.GlobalEdges
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.SlotMatching WP.V5.CutEdgeReindex WP.V5.GlobalAllocation WP.V5.ActualSlots WP.V5.CutSupport
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
 (M:NominalMatching D c p)

include M in
/-- ALL formal slots, including both self-pair germs, are actual slots. -/
theorem matching_slot_count : k=slotCount D c := by
 simpa only [slotCount,Fintype.card_fin] using Fintype.card_congr (labOfMatching D c p M)

include M in
/-- The SAME actual root has every actual edge incident on it; this is
proved from the original source pattern and complete isomorphism. -/
theorem matching_actual_star (i:Fin r) : ∃b:Fin 2,D.edgeVertex (i,b)=c := by
 obtain ⟨b,hb⟩:=skeleton_star p (M.2.2.1 i)
 let d:Fin 2:=if M.2.2.2.val.flip i then b.rev else b
 refine ⟨d,?_⟩
 apply M.2.2.2.val.vertexEquiv.injective
 rw [M.2.2.2.val.edge_eq,M.2.2.2.property]
 have hd:(if M.2.2.2.val.flip i then d.rev else d)=b:=by
  cases h:M.2.2.2.val.flip i <;>simp only [d,h,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
 rw [hd]
 exact hb

/-- Cusps and ALL positive physical slots give the original boundary count. -/
theorem matching_boundary_count :
 D.boundaryCount c=cutCuspHistogram M.2.1 (root p)+k := by
 change Fintype.card ({i:Fin n //D.cuspVertex i=c}⊕CarrierSide D c)=_
 rw [Fintype.card_sum,←cuspCount_eq,nominal_root_cusps]
 have hk:=matching_slot_count D c p M
 change k=Fintype.card (CarrierSide D c) at hk
 rw [←hk]

/-- The source root filter is EXACTLY the original 2h+a+k budget on
the SAME matching; neither a budget nor star is an added data field. -/
theorem matching_legitimate_iff (B:ℕ) : legitimateRoot D B c ↔
 2*M.1 (root p)+cutCuspHistogram M.2.1 (root p)+k≤B+2 := by
 unfold legitimateRoot
 have hs:=matching_actual_star D c p M
 have hb:=matching_boundary_count D c p M
 have hg:=nominal_root_genus D c p M
 constructor
 · intro h
   rw [hb,←hg] at h
   omega
 · intro h
   refine ⟨hs,?_⟩
   rw [hb,←hg]
   omega

end WP.V5.GlobalEdges
