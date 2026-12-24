import Papers.WP.Proof.Local.GenuineCutModuli.PantsSpanningTreeCut

/-! A finite A-move chain can be reversed or expressed in another exact
vertex and slot labelling. The two signed sides remain paired at every step. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 480000

open Function

namespace WP.V5.BoundaryRelabelProposal

variable {n r m s : ℕ} {V V' : Type*}

/-- An original A-move is reversed by exchanging the same two exterior slots. -/
theorem pantsGraphAMove_symm {a b : Incidence n r V} (h : pantsGraphAMove a b) :
    pantsGraphAMove b a := by
  classical
  obtain ⟨e,p,q,hNe,hP,hQ,hOffP,hOffQ,rfl⟩ := h
  let e' : HalfEdge r := (e.1,e.2.rev)
  let swap := Equiv.swap p q
  have hL : q ≠ .inr e := fun h => hNe ((congrArg a h).symm.trans hQ)
  have hR : p ≠ .inr e' := fun h => hNe (hP.symm.trans (congrArg a h))
  have hLP : (a ∘ swap) (.inr e) = a (.inr e) := by
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hOffP.symm hL.symm]
  have hRP : (a ∘ swap) (.inr e') = a (.inr e') := by
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hR.symm hOffQ.symm]
  refine ⟨e,q,p,?_,?_,?_,hL,hR,?_⟩
  · rw [hLP,hRP]
    exact hNe
  · rw [hLP,Function.comp_apply,Equiv.swap_apply_right]
    exact hP
  · rw [hRP,Function.comp_apply,Equiv.swap_apply_left]
    exact hQ
  · funext x
    simp [Function.comp_apply,Equiv.swap_comm q p]

/-- The reverse order realizes the reverse finite original chain. -/
theorem pantsGraphAMoves_reverse {a b : Incidence n r V}
    (h : Relation.ReflTransGen pantsGraphAMove a b) :
    Relation.ReflTransGen pantsGraphAMove b a := by
  induction h with
  | refl => exact .refl
  | tail _ hMove ih => exact (Relation.ReflTransGen.single (pantsGraphAMove_symm hMove)).trans ih

/-- A change of incidence labels preserves A-moves when it takes each
original pair of signed cuff slots to the corresponding opposite pair. -/
theorem pantsGraphAMove_transport
    (vertex : V ≃ V') (slot : Slot n r ≃ Slot m s) (edge : HalfEdge r → HalfEdge s)
    (hSlot : ∀ e, slot (.inr e) = .inr (edge e))
    (hOpp : ∀ e, edge (e.1,e.2.rev) = ((edge e).1,(edge e).2.rev))
    {a b : Incidence n r V} (h : pantsGraphAMove a b) :
    pantsGraphAMove (vertex ∘ a ∘ slot.symm) (vertex ∘ b ∘ slot.symm) := by
  classical
  obtain ⟨e,p,q,hNe,hP,hQ,hOffP,hOffQ,rfl⟩ := h
  let e' : HalfEdge r := (e.1,e.2.rev)
  have hL : slot.symm (.inr (edge e)) = .inr e := by
    rw [← hSlot,Equiv.symm_apply_apply]
  have hR : slot.symm (.inr ((edge e).1,(edge e).2.rev)) = .inr e' := by
    rw [← hOpp,← hSlot,Equiv.symm_apply_apply]
  refine ⟨edge e,slot p,slot q,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,hL,hR] using vertex.injective.ne hNe
  · simpa only [Function.comp_apply,hL,Equiv.symm_apply_apply] using congrArg vertex hP
  · simpa only [Function.comp_apply,hR,Equiv.symm_apply_apply] using congrArg vertex hQ
  · exact fun k => hOffP (slot.injective (k.trans (hSlot e).symm))
  · exact fun k => hOffQ (slot.injective (k.trans ((hSlot e').trans (congrArg Sum.inr (hOpp e))).symm))
  · funext x
    have hSwap := congrArg (fun e : Slot m s ≃ Slot m s => e x)
      (Equiv.symm_trans_swap_trans p q slot)
    have hSwap' : Equiv.swap p q (slot.symm x) =
        slot.symm (Equiv.swap (slot p) (slot q) x) := by
      simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg slot.symm hSwap
    simp only [Function.comp_apply,hSwap']

/-- The same exact relabelling transports a whole finite move chain. -/
theorem pantsGraphAMoves_transport
    (vertex : V ≃ V') (slot : Slot n r ≃ Slot m s) (edge : HalfEdge r → HalfEdge s)
    (hSlot : ∀ e, slot (.inr e) = .inr (edge e))
    (hOpp : ∀ e, edge (e.1,e.2.rev) = ((edge e).1,(edge e).2.rev))
    {a b : Incidence n r V} (h : Relation.ReflTransGen pantsGraphAMove a b) :
    Relation.ReflTransGen pantsGraphAMove (vertex ∘ a ∘ slot.symm) (vertex ∘ b ∘ slot.symm) :=
  h.lift (fun x : Incidence n r V => vertex ∘ x ∘ slot.symm)
    (fun _ _ => pantsGraphAMove_transport vertex slot edge hSlot hOpp)

end WP.V5.BoundaryRelabelProposal
