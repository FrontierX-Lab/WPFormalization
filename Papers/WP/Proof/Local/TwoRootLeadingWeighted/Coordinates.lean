import Papers.WP.Proof.Combinatorics.TwoRootLeading.Injection
import Papers.WP.Proof.Local.TwoRootSourceWeights.Vectors
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex

variable {k1 k2 : ℕ} (p : SlotPattern (k1+k2))

private def originalSlots (hp : p.pairs=∅) : Fin (k1+k2) ≃ Fin (Fintype.card p.Edge) :=
  Equiv.ofBijective
    (fun i => edgeLab p (Sum.inr ⟨i,by simp [SlotPattern.externalSlots,hp]⟩))
    ⟨by
      intro i j he
      have hh := (edgeLab p).injective he
      exact congrArg Subtype.val (Sum.inr.inj hh),by
      intro e
      obtain ⟨a,rfl⟩ := (edgeLab p).surjective e
      rcases a with s|i
      · exact ((Finset.eq_empty_iff_forall_notMem.mp hp) s.val s.property).elim
      · exact ⟨i.val,rfl⟩⟩

private theorem complete_vector_permutation (hp : p.pairs=∅) :
    sourceRootLengths p = positiveLengthEquiv (originalSlots p hp) := by
  funext y
  apply Subtype.ext
  funext i
  change p.slotLengths (fun e=>y.val (edgeLab p e)) i = _
  unfold SlotPattern.slotLengths
  have hn : ¬∃s∈p.pairs,i∈s := by simp [hp]
  rw [dite_eq_right hn]
  rfl

theorem actual_slot_box_measurePreserving (hp : p.pairs=∅) (W : ℝ) :
    MeasurePreserving (sourceRootLengths p)
      ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
        (physicalBox (Fintype.card p.Edge) W))
      ((positiveLengthMeasure (r:=k1+k2)).restrict (physicalBox (k1+k2) W)) := by
  rw [complete_vector_permutation p hp]
  exact positiveLengthEquiv_box_measurePreserving (originalSlots p hp) W

theorem actual_first_source_vector (y : PositiveLengths (Fintype.card p.Edge)) :
    (firstSourceLengths p y).val = fun i => (sourceRootLengths p y).val (Fin.castAdd k2 i) := rfl

theorem actual_second_source_vector (y : PositiveLengths (Fintype.card p.Edge)) :
    (secondSourceLengths p y).val = fun i => (sourceRootLengths p y).val (Fin.natAdd k1 i) := rfl

theorem actual_slot_measurableEmbedding (hp : p.pairs=∅) :
    MeasurableEmbedding (sourceRootLengths p) := by
  rw [complete_vector_permutation p hp]
  exact (positiveLengthEquiv (originalSlots p hp)).measurableEmbedding

theorem actual_jacobian_split (hp : p.pairs=∅)
    (y : PositiveLengths (Fintype.card p.Edge)) :
    (∏e, ENNReal.ofReal (y.val e)) =
      (∏i, ENNReal.ofReal ((firstSourceLengths p y).val i))*
      (∏i, ENNReal.ofReal ((secondSourceLengths p y).val i)) := by
  have h : (∏e, ENNReal.ofReal (y.val e)) =
      ∏s, ENNReal.ofReal ((sourceRootLengths p y).val s) := by
    rw [complete_vector_permutation p hp]
    exact (Equiv.prod_comp (originalSlots p hp) (fun e=>ENNReal.ofReal (y.val e))).symm
  rw [h,Fin.prod_univ_add]
  rfl

end WP.V5.Stage1.TwoRootWeighted
