import Papers.WP.Proof.Local.CutSlot.Edges

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c)

lemma pairFiber_of_pair (s : {s // s ∈ (toSlotPattern D c lab hExterior).pairs}) :
    pairFiber D c lab (edgeKey D c lab hExterior (Sum.inl s))=s.val := by
  exact congrArg Subtype.val ((selfPairEquiv D c lab).apply_symm_apply s)

/-- The one physical length of each actual edge is assigned to BOTH of its
self-paired slots; all other slots receive their own actual exterior edge. -/
lemma slotLengths_eq (x : Fin r → ℝ) (i : Fin k) :
    (toSlotPattern D c lab hExterior).slotLengths (fun e => x (edgeKey D c lab hExterior e)) i=
      x (edgeOf D c lab i) := by
  classical
  unfold SlotPattern.slotLengths
  split
  next h =>
    let s : {s // s ∈ (toSlotPattern D c lab hExterior).pairs} := ⟨h.choose,h.choose_spec.1⟩
    have hi : i ∈ pairFiber D c lab (edgeKey D c lab hExterior (Sum.inl s)) := by
      rw [pairFiber_of_pair]
      exact h.choose_spec.2
    exact congrArg x ((mem_pairFiber D c lab _ i).mp hi).symm
  next h => rfl

end WP.V5.Local.CutSlot
