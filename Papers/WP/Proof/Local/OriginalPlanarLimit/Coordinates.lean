import Papers.WP.Proof.Local.OriginalLeadingPattern.Density
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Finite

/-! Actual independent positive edge Lebesgue measure becomes the original
complete slot measure on a loop-free source pattern. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators
namespace WP.V5.PlanarLimit
open WP.V5.Local WP.V5.SourceSlotRealization WP.V5.OriginalLeadingPattern
open WP.V5.RootRegularity WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.OuterAssembly
variable {k:ℕ}(p:SlotPattern k)(hp:p.pairs=∅)
include hp

/-- Every actual edge is its one original labelled exterior slot. -/
def edgeSlotEquiv:p.Edge≃Fin k where
 toFun e:=match e with
  | Sum.inl s=>False.elim (by rw [hp] at s;exact Finset.notMem_empty _ s.property)
  | Sum.inr i=>i.val
 invFun i:=Sum.inr ⟨i,by simp only [SlotPattern.externalSlots,hp,Finset.biUnion_empty,Finset.sdiff_empty,Finset.mem_univ]⟩
 left_inv e:=by
  cases e with
  | inl s=>rw [hp] at s;exact False.elim (Finset.notMem_empty _ s.property)
  | inr i=>rfl
 right_inv i:=rfl

def slotEdgeEquiv:Fin k≃Fin (Fintype.card p.Edge):=
 (edgeSlotEquiv p hp).symm.trans (edgeLab p)

/-- The actual root slot vector equals the TRUE permutation of independent
physical edge coordinates, not a diagonal restriction. -/
theorem sourceRootLengths_eq_positiveEquiv:
 sourceRootLengths p=positiveLengthEquiv (slotEdgeEquiv p hp):=by
 funext y
 apply Subtype.ext
 funext i
 change p.slotLengths (fun e=>y.val (edgeLab p e)) i=y.val (slotEdgeEquiv p hp i)
 unfold SlotPattern.slotLengths
 have hn:¬∃s∈p.pairs,i∈s:=by simp only [hp,Finset.notMem_empty,false_and,exists_const,not_false_eq_true]
 rw [dite_eq_right hn]
 rfl

/-- ONE physical Jacobian in the actual original slots. -/
theorem source_jacobian_slots (y:PositiveLengths (Fintype.card p.Edge)):
 (∏e,y.val e)=∏i,(sourceRootLengths p y).val i:=by
 rw [sourceRootLengths_eq_positiveEquiv p hp]
 exact (Equiv.prod_comp (slotEdgeEquiv p hp) y.val).symm

theorem sourceRootLengths_box_measurePreserving (W:ℝ):
 MeasurePreserving (sourceRootLengths p) (orderedLengthMeasure (Fintype.card p.Edge) W)
  (orderedLengthMeasure k W):=by
 rw [sourceRootLengths_eq_positiveEquiv p hp]
 exact positiveLengthEquiv_box_measurePreserving (slotEdgeEquiv p hp) W

/-- Integrability is transported in BOTH directions along the genuine
physical coordinate equivalence. -/
theorem source_slot_integrable_iff (W:ℝ)(f:PositiveLengths k→ℝ):
 Integrable (fun y=>f (sourceRootLengths p y)) (orderedLengthMeasure (Fintype.card p.Edge) W)↔
 Integrable f (orderedLengthMeasure k W):=by
 exact (sourceRootLengths_box_measurePreserving p hp W).integrable_comp_emb (g:=f)
  (by rw [sourceRootLengths_eq_positiveEquiv p hp];exact (positiveLengthEquiv (slotEdgeEquiv p hp)).measurableEmbedding)

/-- Exact signed change of variables with the ORIGINAL unnormalized
positive product Lebesgue measure and complete physical box. -/
theorem source_slot_integral (W:ℝ)(f:PositiveLengths k→ℝ):
 (∫y,f (sourceRootLengths p y) ∂orderedLengthMeasure (Fintype.card p.Edge) W)=
  ∫L,f L ∂orderedLengthMeasure k W:=by
 have h:=sourceRootLengths_box_measurePreserving p hp W
 exact h.integral_comp
  (by rw [sourceRootLengths_eq_positiveEquiv p hp];exact (positiveLengthEquiv (slotEdgeEquiv p hp)).measurableEmbedding) f

end WP.V5.PlanarLimit
