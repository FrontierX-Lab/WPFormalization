import Papers.WP.Proof.Local.SourceRootTypes.SlotRange

/-! The ALL physical slot-count range contributes exactly the original
root value; impossible counts vanish through genuine empty matching fibres. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.RootType
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.SlotQuotient WP.V5.SlotMatching WP.V5.GlobalAllocation WP.V5.GlobalEdges WP.V5.ActualSlots
open WP.V5.CarrierRecords WP.V5.CutSupport WP.V5.NativeRootBudget WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {n r:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(g:ℕ)
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

def boundedRootPatternValue (M:ℕ)(w:ℝ) : ℝ :=
 ∑k:Fin (M+3),sourceBudgetValue D c g hEuler st M k.val w

include hConnected in
/-- Source uniform large genus is used only for genuine exterior slots.
The outer slot range is ALL 0<=k<=M+2, with exact original 1/k!. -/
theorem boundedRootPatternValue_eq (M:ℕ)(hLarge:M+2<g)(w:ℝ) :
 boundedRootPatternValue D c g hEuler st M w=
   if legitimateRoot D M c then w else 0 := by
 unfold boundedRootPatternValue
 by_cases hc:legitimateRoot D M c
 · rw [ite_eq_left hc]
   have hb:=carrier_boundaryCount D c (canonicalLab D c)
   have hBudget:2*D.genus c+cuspCount D c+slotCount D c≤M+2:=by
     have h:=hc.2
     omega
   have hk:slotCount D c<M+3:=by omega
   let k0:Fin (M+3):=⟨slotCount D c,hk⟩
   rw [Finset.sum_eq_single k0]
   · rw [sourceBudgetValue_eq]
     rw [ite_eq_left hBudget]
     exact complete_slot_value D c g hEuler st hConnected hc.1
       (legitimateExterior D M g hConnected hEuler hLarge c hc) w
   · intro k _hk hne
     apply sourceBudgetValue_wrong_slot D c g hEuler st M k.val
     intro h
     exact hne (Fin.ext h)
   · intro hn
     exact False.elim (hn (Finset.mem_univ k0))
 · rw [ite_eq_right hc]
   apply Finset.sum_eq_zero
   intro k _hk
   exact sourceBudgetValue_not_legitimate D c g hEuler st M k.val hc w

end WP.V5.RootType
