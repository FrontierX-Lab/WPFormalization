import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Labels

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.PairSlots
open WP.External WP.V5.Local.CutSlot WP.V5.SlotQuotient
open scoped Classical

/-- A connected actual finite cut with another selected component has a
TRUE physical side leaving this root. No allIncident, stability, Euler,
large-genus or desired-exterior premise is used. -/
theorem connected_distinct_root_has_exterior {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (c d : Fin D.components) (hdc : d≠c) :
    HasExterior D c:=by
  by_contra hNo
  have hAdjacent (v : Fin D.components) (ha : D.AdjacentWithin Finset.univ c v) : v=c:=by
    obtain ⟨_hc,_hv,e,he|he⟩:=ha
    · apply he.2.symm.trans
      by_contra hn
      exact hNo ⟨⟨(e,0),he.1⟩,hn⟩
    · apply he.2.symm.trans
      by_contra hn
      exact hNo ⟨⟨(e,1),he.1⟩,hn⟩
  have hp:=hc.2 c (Finset.mem_univ _) d (Finset.mem_univ _)
  have heq : d=c:=by
    clear hdc
    induction hp with
    | refl =>rfl
    | tail _hp ha ih =>exact hAdjacent _ (ih ▸ ha)
  exact hdc heq

/-- Both distinct ordered roots of a connected actual cut supply the
normal HasExterior hypotheses of the existing complete slot quotients. -/
theorem connected_pair_roots_have_exterior {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (roots : Fin 2→Fin D.components)
    (hi : Function.Injective roots) : ∀i,HasExterior D (roots i):=by
  intro i
  apply connected_distinct_root_has_exterior D hc (roots i) (roots i.rev)
  intro he
  have hh:=hi he
  have hn : i.rev≠i:=by fin_cases i <;> decide
  exact hn hh

end WP.V5.Stage1.PairSlots
