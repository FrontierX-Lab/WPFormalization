import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCuffMoveIncidenceAssembly

/-! The exact two transported marks in each old three-ended piece specify
the full incidence after swapping the two chosen exterior slots. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function WP.External WP.External.MulticurveCutData

namespace WP.V5.BoundaryRelabelProposal

variable {n r k : ℕ} {D E : MulticurveCutData n r} {K : MulticurveCutData n k}
  {ι : Fin k ↪ Fin r} (G : D.Gluing ι K) (H : E.Gluing ι K)

local notation "A" => multicurveIncidence D
local notation "B" => multicurveIncidence E

/-- The exact four surviving marked slots give the whole actual new cut
incidence with at most the changed waist reoriented. -/
theorem original_four_exterior_slots_determine_cuff_swap
    (e : Fin r) (hOmit : ∀ j, j ∉ range ι ↔ j = e)
    (hD : D.edgeVertex (e,0) ≠ D.edgeVertex (e,1))
    (hE : E.edgeVertex (e,0) ≠ E.edgeVertex (e,1))
    (hParent : G.vertexMap (D.edgeVertex (e,0)) = H.vertexMap (E.edgeVertex (e,0)))
    (hFlip : G.flip = H.flip)
    (p q a b : Slot n r) (hp : ∀ j : Fin 2, p ≠ .inr (e,j))
    (hq : ∀ j : Fin 2, q ≠ .inr (e,j))
    (hP : A p = D.edgeVertex (e,0)) (hQ : A q = D.edgeVertex (e,1))
    (hA : A a = D.edgeVertex (e,0)) (hB : A b = D.edgeVertex (e,1))
    (ha : a ≠ p) (hb : b ≠ q)
    (hAll₀ : ∀ x, A x = D.edgeVertex (e,0) → x = .inr (e,0) ∨ x = p ∨ x = a)
    (hAll₁ : ∀ x, A x = D.edgeVertex (e,1) → x = .inr (e,1) ∨ x = q ∨ x = b)
    (flip : Bool)
    (hnewQ : B q = E.edgeVertex (e,if flip then 1 else 0))
    (hnewA : B a = E.edgeVertex (e,if flip then 1 else 0))
    (hnewP : B p = E.edgeVertex (e,if flip then 0 else 1))
    (hnewB : B b = E.edgeVertex (e,if flip then 0 else 1)) :
    ∃ U : Fin D.components ≃ Fin E.components,
      ∀ x, U (A (Equiv.swap p q x)) =
        reorientPantsIncidence B (fun j => if j = e then flip else false) x := by
  classical
  let t : Fin r → Bool := fun j => if j = e then flip else false
  have hFrame : ∀ j, j ≠ e → (fun _ : Fin r => false) j = t j := by
    intro j hj
    simp [t,hj]
  have hParentQ : G.vertexMap (D.edgeVertex (e,1)) = G.vertexMap (D.edgeVertex (e,0)) :=
    (G.deleted_same_vertex e ((hOmit e).mpr rfl)).symm
  have hAQ : a ≠ q := fun h => hD (hA.symm.trans (h ▸ hQ))
  have hBP : b ≠ p := fun h => hD ((h ▸ hP).symm.trans hB)
  have hChange (x : Slot n r) (hx : ∀ j : Fin 2, x ≠ .inr (e,j)) :
      reorientPantsIncidence B t x = B x := by
    rcases x with i | ⟨j,v⟩
    · rfl
    · have hj : j ≠ e := fun h => hx v (by rw [h])
      simp [reorientPantsIncidence,t,hj]
  have hId : reorientPantsIncidence A (fun _ => false) = A := by
    funext x
    rcases x with i | ⟨j,b⟩ <;> rfl
  rw [←hId]
  apply original_one_cuff_move_incidence_of_local_labels G H e hOmit hD hE hParent hFlip
    (fun _ => false) t hFrame p q hp hq
  · rw [hId]
    exact congrArg G.vertexMap hP
  · rw [hId]
    exact (congrArg G.vertexMap hQ).trans hParentQ
  · intro x hx j hJ
    rw [hId] at hJ
    change A (Equiv.swap p q x) = D.edgeVertex (e,j) at hJ
    rw [hChange x hx]
    fin_cases j
    · change B x = E.edgeVertex (e,if t e then 1 else 0)
      simp only [t,ite_true]
      rcases hAll₀ _ hJ with h | h | h
      · exact (hx 0 ((Equiv.swap p q).injective
          (h.trans (Equiv.swap_apply_of_ne_of_ne (hp 0).symm (hq 0).symm).symm))).elim
      · have hxq : x = q := (Equiv.swap p q).injective (h.trans (Equiv.swap_apply_right p q).symm)
        exact hxq.symm ▸ hnewQ
      · have hxa : x = a := (Equiv.swap p q).injective
          (h.trans (Equiv.swap_apply_of_ne_of_ne ha hAQ).symm)
        exact hxa.symm ▸ hnewA
    · change B x = E.edgeVertex (e,if t e then 0 else 1)
      simp only [t,ite_true]
      rcases hAll₁ _ hJ with h | h | h
      · exact (hx 1 ((Equiv.swap p q).injective
          (h.trans (Equiv.swap_apply_of_ne_of_ne (hp 1).symm (hq 1).symm).symm))).elim
      · have hxp : x = p := (Equiv.swap p q).injective (h.trans (Equiv.swap_apply_left p q).symm)
        exact hxp.symm ▸ hnewP
      · have hxb : x = b := (Equiv.swap p q).injective
          (h.trans (Equiv.swap_apply_of_ne_of_ne hBP hb).symm)
        exact hxb.symm ▸ hnewB

#print axioms original_four_exterior_slots_determine_cuff_swap

end WP.V5.BoundaryRelabelProposal
