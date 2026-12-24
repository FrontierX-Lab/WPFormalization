import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! For a genuine rooted trinion cut every remaining component has a
physical boundary from the cut. An incident loop is the one-holed torus
case, while an empty cut is the trinion itself. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.MulticurveCutData

open Function
open scoped BigOperators

variable {n r : ℕ} (D : MulticurveCutData n r) (v : Fin D.components)
  (hConn : D.ConnectedWithin Finset.univ)
  (hIncident : ∀ e : Fin r, D.edgeVertex (e, 0) = v ∨ D.edgeVertex (e, 1) = v)

include hConn hIncident

/-- Every actual non-root vertex meets one of the marked root trinion's
retained physical edges, with its own incident side explicitly located. -/
theorem rooted_trinion_other_vertex_incidence (c : Fin D.components) (hc : c ≠ v) :
    ∃ e : Fin r, (D.edgeVertex (e, 0) = v ∧ D.edgeVertex (e, 1) = c) ∨
      (D.edgeVertex (e, 1) = v ∧ D.edgeVertex (e, 0) = c) := by
  have h := hConn.2 v (Finset.mem_univ _) c (Finset.mem_univ _)
  cases h with
  | refl => exact (hc rfl).elim
  | tail _ h =>
    obtain ⟨_, _, e, h | h⟩ := h
    · exact ⟨e, Or.inl ⟨(hIncident e).resolve_right (h.2.trans_ne hc), h.2⟩⟩
    · exact ⟨e, Or.inr ⟨(hIncident e).resolve_left (h.2.trans_ne hc), h.2⟩⟩

/-- The complementary factors of the actual trinion recursion always
have at least one true marked boundary, even if all original marks
belong to the removed trinion. -/
theorem rooted_trinion_other_vertex_boundary_pos (c : Fin D.components) (hc : c ≠ v) :
    0 < D.boundaryCount c := by
  obtain ⟨e, h | h⟩ := rooted_trinion_other_vertex_incidence D v hConn hIncident c hc
  · let : Nonempty (D.Boundary c) := ⟨Sum.inr ⟨(e, 1), h.2⟩⟩
    exact Fintype.card_pos
  · have hB : Nonempty (D.Boundary c) := ⟨Sum.inr ⟨(e, 0), h.2⟩⟩
    let : Nonempty (D.Boundary c) := hB
    exact Fintype.card_pos

/-- Each additional component uses a different actual edge. -/
theorem rooted_trinion_other_vertices_le_cuffs :
    Fintype.card {c : Fin D.components // c ≠ v} ≤ r := by
  let W := {c : Fin D.components // c ≠ v}
  have hEdge (c : W) := rooted_trinion_other_vertex_incidence D v hConn hIncident c.val c.property
  choose e he using hEdge
  have hI : Injective e := by
    intro a b hab
    apply Subtype.ext
    have hA := he a
    rw [hab] at hA
    rcases hA with hA | hA <;> rcases he b with hB | hB
    · exact hA.2.symm.trans hB.2
    · exact (a.property (hA.2.symm.trans hB.1)).elim
    · exact (a.property (hA.2.symm.trans hB.1)).elim
    · exact hA.2.symm.trans hB.2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e hI

/-- With fewer than two available curves, a cut loop uses the whole
connected original graph. Its trivalent marked vertex gives (1,1). -/
theorem rooted_trinion_one_loop_type (e : Fin r) (hr : r ≤ 1)
    (hLoop : D.edgeVertex (e, 0) = v ∧ D.edgeVertex (e, 1) = v)
    (hG : D.genus v = 0) (hB : D.boundaryCount v = 3)
    {g : ℕ} (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = D.components + g) :
    g = 1 ∧ n = 1 := by
  have hr₀ : r = 1 := by have := e.isLt; omega
  have hOnly (c : Fin D.components) : c = v := by
    by_contra hc
    obtain ⟨d, h⟩ := rooted_trinion_other_vertex_incidence D v hConn hIncident c hc
    have he : d = e := Fin.ext (by have := d.isLt; have := e.isLt; omega)
    rcases h with h | h
    · exact hc (h.2.symm.trans (he.symm ▸ hLoop.2))
    · exact hc (h.2.symm.trans (he.symm ▸ hLoop.1))
  have hConst : ∀ c, D.genus c = 0 := fun c => (hOnly c).symm ▸ hG
  have hBd : ∀ c, D.boundaryCount c = 3 := fun c => (hOnly c).symm ▸ hB
  let : Unique (Fin D.components) := ⟨⟨v⟩, hOnly⟩
  have hC : D.components = 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_unique (α := Fin D.components))
  have hT := D.sum_boundaryCount
  simp only [hConst, Finset.sum_const_zero] at hEuler
  simp only [hBd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hC, one_nsmul] at hT
  omega

end WP.External.MulticurveCutData
