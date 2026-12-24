import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph

/-! A labelled connected tree with at least two edges has no nontrivial
vertex map that preserves every labelled edge, allowing endpoint reversal. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.RandomGeometry.PlanarCut Finset

theorem labelled_incidence_map_eq_of_three_vertices {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin univ) (hCard : 3 ≤ D.components)
    (σ : Fin D.components → Fin D.components)
    (hσ : ∀ e : Fin r,
      (σ (D.edgeVertex (e, 0)) = D.edgeVertex (e, 0) ∧
        σ (D.edgeVertex (e, 1)) = D.edgeVertex (e, 1)) ∨
      (σ (D.edgeVertex (e, 0)) = D.edgeVertex (e, 1) ∧
        σ (D.edgeVertex (e, 1)) = D.edgeVertex (e, 0))) :
    ∀ c, σ c = c := by
  classical
  intro c
  by_contra hne
  let d := σ c
  have pair {a b : Fin D.components} (h : D.AdjacentWithin univ a b) :
      (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
    obtain ⟨_, _, e, h | h⟩ := h
    · simpa only [h.1, h.2] using hσ e
    · simpa only [h.1, h.2, and_comm] using hσ e
  have hh (v : Fin D.components) : (v = c ∧ σ v = d) ∨ (v = d ∧ σ v = c) := by
    have h := hc.2 c (mem_univ _) v (mem_univ _)
    induction h with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | tail _ hs ih =>
      have hp := pair hs
      rcases ih with ⟨rfl, hh⟩ | ⟨hh, he⟩
      · have h := hp.resolve_left (fun h => hne h.1)
        exact Or.inr ⟨h.1.symm, h.2⟩
      · have h := hp.resolve_left (fun h => hne ((he.symm.trans h.1).trans hh).symm)
        exact Or.inl ⟨h.1.symm.trans he, by rw [h.2, hh]⟩
  have huv : (univ : Finset (Fin D.components)) = {c, d} := by
    ext v
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact (hh v).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hcard := congrArg Finset.card huv
  have hd : c ≠ d := fun h => hne h.symm
  simp [hd] at hcard
  omega

theorem qPruning_map_eq_of_retained_edge_labels {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin univ) (hcuts : ∀ e, ∃ U, D.IsSide e U) (hr : 2 ≤ r)
    (σ : Fin D.components → Fin D.components)
    (hσ : ∀ e : Fin r,
      (σ (D.edgeVertex (e, 0)) = D.edgeVertex (e, 0) ∧
        σ (D.edgeVertex (e, 1)) = D.edgeVertex (e, 1)) ∨
      (σ (D.edgeVertex (e, 0)) = D.edgeVertex (e, 1) ∧
        σ (D.edgeVertex (e, 1)) = D.edgeVertex (e, 0))) :
    ∀ c, σ c = c := by
  apply labelled_incidence_map_eq_of_three_vertices D hc _ σ hσ
  have he := components_eq_edges_add_one D hc hcuts
  omega

end WP.V5.EndpointCuts
