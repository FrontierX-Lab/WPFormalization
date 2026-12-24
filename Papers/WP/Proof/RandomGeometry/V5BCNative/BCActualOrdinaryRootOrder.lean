import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootMarginal
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMeasurableWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRoot
import Mathlib.Data.List.NodupEquivFin

/-! The root order enumerates the actual black offspring exactly once.
Reindexing the physical subtrees in this order preserves the product law. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

theorem ordinaryRootBlackOrder_nodup (p : OrdinaryRootTag) :
    (ordinaryRootBlackOrder p).Nodup := by
  classical
  let f (i : LeafNodeIndex p.1) : Option (OrdinaryRootBlackSlot p.1 p.2) :=
    if h : p.2 ≠ some i then some ⟨i, h⟩ else none
  change (((List.finRange p.1.numLeaves).map (leafNodeOrder p.1).symm).filterMap f).Nodup
  apply List.Nodup.filterMap _ ((List.nodup_finRange _).map (leafNodeOrder p.1).symm.injective)
  intro a b j ha hb
  have hRead (i : LeafNodeIndex p.1) (hj : j ∈ f i) : j.val = i := by
    by_cases hi : p.2 ≠ some i
    · have hq : (⟨i, hi⟩ : OrdinaryRootBlackSlot p.1 p.2) = j := by
        simpa [f, hi] using hj
      exact congrArg Subtype.val hq.symm
    · simp [f, hi] at hj
  exact (hRead a ha).symm.trans (hRead b hb)

theorem mem_ordinaryRootBlackOrder (p : OrdinaryRootTag) (j : OrdinaryRootBlackSlot p.1 p.2) :
    j ∈ ordinaryRootBlackOrder p := by
  classical
  unfold ordinaryRootBlackOrder
  apply List.mem_filterMap.mpr
  refine ⟨j.val, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨leafNodeOrder p.1 j.val, List.mem_finRange _, (leafNodeOrder p.1).symm_apply_apply _⟩
  · exact dite_eq_left j.property

/-- The genuine black boundary enumeration, as an equivalence with the
finite ordered positions used by the exploration. -/
def ordinaryRootBlackOrderEquiv (p : OrdinaryRootTag) :
    Fin (ordinaryRootBlackOrder p).length ≃ OrdinaryRootBlackSlot p.1 p.2 := by
  classical
  exact List.Nodup.getEquivOfForallMemList (ordinaryRootBlackOrder p)
    (ordinaryRootBlackOrder_nodup p) (mem_ordinaryRootBlackOrder p)

theorem ordinaryRootBlackOrderEquiv_apply (p : OrdinaryRootTag)
    (j : Fin (ordinaryRootBlackOrder p).length) :
    ordinaryRootBlackOrderEquiv p j = (ordinaryRootBlackOrder p).get j := rfl

private theorem outgoing_slot_port_iff (p : OrdinaryRootTag) (i : LeafNodeIndex p.1) :
    ((ordinaryRootTagPatch p).redLeaf ≠ some (Sum.inr i)) ↔ p.2 ≠ some i := by
  obtain ⟨s, r⟩ := p
  cases r <;> simp [ordinaryRootTagPatch]

private def ordinaryRootBlackSlots_to_offspring (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) : BlackOffspringPort (ordinaryRootTagPatch p) :=
  ⟨⟨Sum.inr j.val, (outgoing_slot_port_iff p j.val).mpr j.property⟩, Sum.inr_ne_inl⟩

private theorem ordinaryRootBlackSlots_to_offspring_bijective (p : OrdinaryRootTag) :
    Function.Bijective (ordinaryRootBlackSlots_to_offspring p) := by
  constructor
  · intro i j h
    apply Subtype.ext
    exact Sum.inr.inj (congrArg (fun a : BlackOffspringPort (ordinaryRootTagPatch p) =>
      a.val.val) h)
  · intro j
    obtain ⟨⟨i, hBlack⟩, hOut⟩ := j
    cases i with
    | inl i =>
      cases i
      exact (hOut rfl).elim
    | inr i =>
      let k : OrdinaryRootBlackSlot p.1 p.2 := ⟨i, (outgoing_slot_port_iff p i).mp hBlack⟩
      exact ⟨k, Subtype.ext (Subtype.ext rfl)⟩

/-- The number of listed original children is exactly one less than the
actual number of black ports, with the incoming side omitted. -/
theorem ordinaryRootBlackOrder_length (p : OrdinaryRootTag) :
    (ordinaryRootBlackOrder p).length = blackPorts (ordinaryRootTagPatch p) - 1 := by
  let right := Equiv.ofBijective _ (ordinaryRootBlackSlots_to_offspring_bijective p)
  have h := Fintype.card_congr ((ordinaryRootBlackOrderEquiv p).trans right)
  rw [Fintype.card_fin] at h
  refine h.trans (card_blackOffspringPort _ ?_)
  obtain ⟨s, r⟩ := p
  cases r <;> simp [ordinaryRootTagPatch, RootPortRed]

/-- The unchanged critical child law is a product also in the actual
finite boundary order used by the exploration. -/
theorem ordinaryRootBlackOrder_product_law (p : OrdinaryRootTag) :
    (Measure.pi (fun _ : OrdinaryRootBlackSlot p.1 p.2 => criticalTreeMeasure (Real.pi / 2))).map
      (fun y (i : Fin (ordinaryRootBlackOrder p).length) =>
        y (ordinaryRootBlackOrderEquiv p i)) =
      Measure.pi (fun _ : Fin (ordinaryRootBlackOrder p).length =>
        criticalTreeMeasure (Real.pi / 2)) := by
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have h := Measure.pi_map_piCongrLeft (ordinaryRootBlackOrderEquiv p).symm
    (fun _ => criticalTreeMeasure (Real.pi / 2))
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (ordinaryRootBlackOrder p).length =>
      FiniteTree) (ordinaryRootBlackOrderEquiv p).symm)) = fun y i =>
        y (ordinaryRootBlackOrderEquiv p i) := by
    funext y i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rwa [he] at h

/-- Match each actual outgoing child slot with its original marked black port. -/
def ordinaryRootOutgoingBlackPortEquiv (p : OrdinaryRootTag) :
    OrdinaryRootBlackSlot p.1 p.2 ≃ BlackOffspringPort (ordinaryRootTagPatch p) :=
  Equiv.ofBijective _ (ordinaryRootBlackSlots_to_offspring_bijective p)

theorem ordinaryRootOutgoingBlackPortEquiv_apply_val (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) :
    (ordinaryRootOutgoingBlackPortEquiv p j).val.val = Sum.inr j.val := rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
