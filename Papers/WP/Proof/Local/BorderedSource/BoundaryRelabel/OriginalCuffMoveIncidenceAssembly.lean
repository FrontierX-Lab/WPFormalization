import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SingleDeletedCuffVertexMatching
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuspSlideIncidenceFrames

/-! Only the actual four exterior ends and the reoriented internal
half-sides must be checked to assemble the whole native incidence move. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open Set Function WP.External WP.External.MulticurveCutData

namespace WP.V5.BoundaryRelabelProposal

variable {n r k : ℕ} {D E : MulticurveCutData n r} {K : MulticurveCutData n k}
  {ι : Fin k ↪ Fin r} (G : D.Gluing ι K) (H : E.Gluing ι K)

local notation "old" s:max x:max => reorientPantsIncidence (multicurveIncidence D) s x
local notation "new" s:max x:max => reorientPantsIncidence (multicurveIncidence E) s x

/-- A retained cusp or half-side has the same coarse parent under the
original simultaneous gluing, including the chosen half-edge frame. -/
theorem original_two_refinements_read_same_coarse_slot
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e)
    (hFlip : G.flip = H.flip) (s t : Fin r → Bool)
    (hFrame : ∀ j, j ≠ e → s j = t j) (x : Slot n r)
    (hx : ∀ b : Fin 2, x ≠ .inr (e,b)) :
    G.vertexMap (old s x) = H.vertexMap (new t x) := by
  rcases x with i | ⟨j,b⟩
  · exact (G.cusp_eq i).symm.trans (H.cusp_eq i)
  · have hne : j ≠ e := by
      intro h
      subst j
      exact hx b rfl
    obtain ⟨a,rfl⟩ := not_not.mp (fun h => hne ((hOmit j).mp h))
    have hEq := hFrame (ι a) hne
    let b' := if s (ι a) then b.rev else b
    let u := if G.flip a then b'.rev else b'
    have hU : (if G.flip a then u.rev else u) = b' := by
      by_cases h : G.flip a <;> simp [u,h]
    have hLeft := G.edge_eq a u
    have hRight := H.edge_eq a u
    rw [hU] at hLeft
    rw [←hFlip,hU] at hRight
    change G.vertexMap (D.edgeVertex (ι a,b')) = H.vertexMap (E.edgeVertex (ι a,if t (ι a) then b.rev else b))
    rw [←hEq]
    exact hLeft.symm.trans hRight

/-- The changed four exterior native labels and the physical pairing
of the internal sides determine the entire original ordered incidence. -/
theorem original_one_cuff_move_incidence_of_local_labels
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e)
    (hD : D.edgeVertex (e,0) ≠ D.edgeVertex (e,1))
    (hE : E.edgeVertex (e,0) ≠ E.edgeVertex (e,1))
    (hParent : G.vertexMap (D.edgeVertex (e,0)) = H.vertexMap (E.edgeVertex (e,0)))
    (hFlip : G.flip = H.flip) (s t : Fin r → Bool)
    (hFrame : ∀ j, j ≠ e → s j = t j)
    (p q : Slot n r) (hp : ∀ b : Fin 2, p ≠ .inr (e,b))
    (hq : ∀ b : Fin 2, q ≠ .inr (e,b))
    (hP : G.vertexMap (old s p) = G.vertexMap (D.edgeVertex (e,0)))
    (hQ : G.vertexMap (old s q) = G.vertexMap (D.edgeVertex (e,0)))
    (hLocal : ∀ x : Slot n r, (∀ b : Fin 2, x ≠ .inr (e,b)) →
      ∀ j : Fin 2, old s (Equiv.swap p q x) = D.edgeVertex (e,if s e then j.rev else j) →
        new t x = E.edgeVertex (e,if t e then j.rev else j)) :
    ∃ A : Fin D.components ≃ Fin E.components,
      ∀ x : Slot n r, A (old s (Equiv.swap p q x)) = new t x := by
  classical
  let flip : Bool := (s e != t e)
  obtain ⟨A,hA,hSide⟩ := original_single_deleted_cuff_vertex_equiv G H e hOmit hD hE hParent flip
  let R := G.vertexMap (D.edgeVertex (e,0))
  have hFr (j : Fin 2) : A (D.edgeVertex (e,if s e then j.rev else j)) =
      E.edgeVertex (e,if t e then j.rev else j) := by
    rw [hSide]
    cases hs : s e <;> cases ht : t e <;> simp [flip,hs,ht]
  have hRepr (x : Slot n r) (h : G.vertexMap (old s x) = R) :
      ∃ j : Fin 2, old s x = D.edgeVertex (e,if s e then j.rev else j) := by
    rcases (single_deleted_cuff_fibre G e hOmit _).mp h with hn | hn
    · exact ⟨if s e then 1 else 0,by rw [hn]; cases hs : s e <;> rfl⟩
    · exact ⟨if s e then 0 else 1,by rw [hn]; cases hs : s e <;> rfl⟩
  have hSwap (x : Slot n r) : G.vertexMap (old s (Equiv.swap p q x)) = G.vertexMap (old s x) := by
    by_cases h : x = p
    · subst x
      rw [Equiv.swap_apply_left,hP,hQ]
    by_cases h' : x = q
    · subst x
      rw [Equiv.swap_apply_right,hP,hQ]
    · rw [Equiv.swap_apply_of_ne_of_ne h h']
  refine ⟨A,fun x => ?_⟩
  by_cases hX : ∃ b : Fin 2, x = .inr (e,b)
  · obtain ⟨b,rfl⟩ := hX
    rw [Equiv.swap_apply_of_ne_of_ne (hp b).symm (hq b).symm]
    exact hFr b
  have hX' (b : Fin 2) : x ≠ .inr (e,b) := fun h => hX ⟨b,h⟩
  by_cases h : G.vertexMap (old s (Equiv.swap p q x)) = R
  · obtain ⟨j,hj⟩ := hRepr (Equiv.swap p q x) h
    exact (congrArg A hj).trans ((hFr j).trans (hLocal x hX' j hj).symm)
  · have hCoarse : H.vertexMap (A (old s (Equiv.swap p q x))) = H.vertexMap (new t x) :=
      (hA _).trans ((hSwap x).trans (original_two_refinements_read_same_coarse_slot G H e hOmit hFlip s t hFrame x hX'))
    have hOut : H.vertexMap (A (old s (Equiv.swap p q x))) ≠ H.vertexMap (E.edgeVertex (e,0)) := by
      rw [hA,←hParent]
      exact h
    exact single_deleted_cuff_fibre_injective_outside H e hOmit hOut hCoarse

#print axioms original_one_cuff_move_incidence_of_local_labels

end WP.V5.BoundaryRelabelProposal
