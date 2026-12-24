import Papers.WP.Proof.Local.GlobalPatternEdges.Budgets
import Papers.WP.Proof.Local.GlobalPatternAllocation.Fibres
import Papers.WP.Proof.Local.PatternKernel.Source

/-! The original source finite slot range is not an additional condition:
complete actual matches force the same full physical slot count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.RootType
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.SlotQuotient WP.V5.SlotMatching WP.V5.GlobalAllocation WP.V5.GlobalEdges WP.V5.ActualSlots
open WP.V5.CarrierRecords WP.V5.CutSupport WP.V5.NativeRootBudget WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {n r:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(g:ℕ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

/-- Every nominal genus/cusp/edge/full-isomorphism datum, with finiteness
from the ORIGINAL complete Euler family, even for impossible slot counts. -/
def patternRootValue (k:ℕ)(w:ℝ) : ℝ :=
 let _ : ∀p:SlotPattern k,Fintype (NominalMatching D c p):=
   fun p=>allocationNominalMatchingFintype D c p g hEuler st
 ∑p:SlotPattern k,∑_A:NominalMatching D c p,w

/-- Wrong physical slot counts contribute zero because the actual complete
matching universe is empty, not because a model coefficient was set to zero. -/
theorem patternRootValue_wrong_slot (k:ℕ)(hk:k≠slotCount D c)(w:ℝ) :
 patternRootValue D c g hEuler st k w=0 := by
 unfold patternRootValue
 apply Finset.sum_eq_zero
 intro p _hp
 apply Finset.sum_eq_zero
 intro A _hA
 exact False.elim (hk (matching_slot_count D c p A))

/-- All actual full labellings contribute exactly k!, including loops,
all whole isomorphisms and original genus/cusp labels. -/
theorem complete_slot_value (hConnected:D.ConnectedWithin Finset.univ)
 (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)(he:HasExterior D c)(w:ℝ) :
 ((slotCount D c).factorial:ℝ)⁻¹*patternRootValue D c g hEuler st (slotCount D c) w=w := by
 unfold patternRootValue
 dsimp only
 let inst(p:SlotPattern (slotCount D c)):Fintype (NominalMatching D c p):=
   allocationNominalMatchingFintype D c p g hEuler st
 let : ∀p:SlotPattern (slotCount D c),Fintype (NominalMatching D c p):=inst
 have hcard:Fintype.card (Σp:SlotPattern (slotCount D c),NominalMatching D c p)=(slotCount D c).factorial:=by
   rw [←Nat.card_eq_fintype_card]
   exact all_matching_card D c he hConnected hStar (canonicalLab D c)
 have hs:(∑p:SlotPattern (slotCount D c),∑_A:NominalMatching D c p,w)=
     ∑_A:Σp:SlotPattern (slotCount D c),NominalMatching D c p,w:=
   (Fintype.sum_sigma (fun _A:Σp:SlotPattern (slotCount D c),NominalMatching D c p=>w)).symm
 rw [hs]
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
 rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (slotCount D c)),one_mul]

/-- The literal source root budget, retaining every actual matching. -/
def sourceBudgetValue (M k:ℕ)(w:ℝ) : ℝ :=
 let _ : ∀p:SlotPattern k,Fintype (NominalMatching D c p):=
   fun p=>allocationNominalMatchingFintype D c p g hEuler st
 (k.factorial:ℝ)⁻¹*∑p:SlotPattern k,∑_A:NominalMatching D c p,
   if 2*D.genus c+cuspCount D c+k≤M+2 then w else 0

theorem sourceBudgetValue_eq (M k:ℕ)(w:ℝ) :
 sourceBudgetValue D c g hEuler st M k w=
 if 2*D.genus c+cuspCount D c+k≤M+2 then
   (k.factorial:ℝ)⁻¹*patternRootValue D c g hEuler st k w else 0 := by
 unfold sourceBudgetValue patternRootValue
 split_ifs <;>simp only [Finset.sum_const_zero,mul_zero]

theorem sourceBudgetValue_wrong_slot (M k:ℕ)(hk:k≠slotCount D c)(w:ℝ) :
 sourceBudgetValue D c g hEuler st M k w=0 := by
 rw [sourceBudgetValue_eq,patternRootValue_wrong_slot D c g hEuler st k hk,mul_zero]
 split_ifs <;>rfl

/-- A non-legitimate root has no budget-admissible complete source match.
Both actual star incidence and full boundary complexity are derived. -/
theorem sourceBudgetValue_not_legitimate (M k:ℕ)(hc:¬legitimateRoot D M c)(w:ℝ) :
 sourceBudgetValue D c g hEuler st M k w=0 := by
 unfold sourceBudgetValue
 rw [mul_eq_zero]
 right
 apply Finset.sum_eq_zero
 intro p _hp
 apply Finset.sum_eq_zero
 intro A _hA
 have h:=matching_legitimate_iff D c p A M
 rw [nominal_root_genus D c p A,nominal_root_cusps D c p A] at h
 exact ite_eq_right (fun hB=>hc (h.mpr hB))

end WP.V5.RootType
