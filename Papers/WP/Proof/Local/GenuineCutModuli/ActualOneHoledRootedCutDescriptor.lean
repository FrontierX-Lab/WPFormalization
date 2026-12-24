import Papers.WP.Proof.External.MulticurveCutData

/-! In the original one-holed torus cut, the single trinion uses the
marked boundary and both sides of the same physical retained cuff. -/

noncomputable section

open Set

namespace WP.External.MulticurveCutData

variable (D : MulticurveCutData 1 1) (v : Fin D.components)
  (hi : D.cuspVertex 0 = v) (hB : D.boundaryCount v = 3)

include hi hB

private theorem one_holed_root_has_both_sides :
    D.edgeVertex (0, 0) = v ∧ D.edgeVertex (0, 1) = v := by
  let P := {i : Fin 1 // D.cuspVertex i = v}
  let Q := {e : Fin 1 × Fin 2 // D.edgeVertex e = v}
  have hP : Fintype.card P = 1 := by
    let : Unique P := ⟨⟨0, hi⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.card_unique
  have hQ : Fintype.card Q = 2 := by
    change Fintype.card (P ⊕ Q) = 3 at hB
    rw [Fintype.card_sum, hP] at hB
    omega
  let e : Q → Fin 1 × Fin 2 := Subtype.val
  have hSurj : Function.Surjective e := by
    apply ((Fintype.bijective_iff_injective_and_card e).mpr ?_).surjective
    exact ⟨Subtype.val_injective, by simp [hQ]⟩
  obtain ⟨a, ha⟩ := hSurj (0, 0)
  obtain ⟨b, hb⟩ := hSurj (0, 1)
  exact ⟨ha ▸ a.property, hb ▸ b.property⟩

/-- The root contains both physical sides of the unique retained cuff.
Connectedness of the same original diagram leaves only the root. -/
theorem actual_one_holed_torus_rooted_cut (hConn : D.ConnectedWithin Finset.univ) :
    (∀ c : Fin D.components, c = v) ∧
      D.edgeVertex (0, 0) = v ∧ D.edgeVertex (0, 1) = v := by
  have hSides := one_holed_root_has_both_sides D v hi hB
  refine ⟨fun c => ?_, hSides⟩
  have h := hConn.2 v (Finset.mem_univ _) c (Finset.mem_univ _)
  cases h with
  | refl => rfl
  | tail _ h =>
    obtain ⟨_, _, e, h | h⟩ := h
    · have he : e = 0 := Subsingleton.elim _ _
      subst e
      exact h.2.symm.trans hSides.2
    · have he : e = 0 := Subsingleton.elim _ _
      subst e
      exact h.2.symm.trans hSides.1

/-- The original single-loop rooted diagrams agree with either prescribed
orientation of the retained edge. -/
theorem one_holed_torus_cut_descriptor_iso
    (E : MulticurveCutData 1 1) (w : Fin E.components)
    (he : E.cuspVertex 0 = w) (hE : E.boundaryCount w = 3)
    (hConnD : D.ConnectedWithin Finset.univ) (hConnE : E.ConnectedWithin Finset.univ)
    (hGenD : D.genus v = 0) (hGenE : E.genus w = 0) (ε : Bool) :
    ∃ I : D.Isomorphism E, I.flip 0 = ε := by
  obtain ⟨hD, _, _⟩ := actual_one_holed_torus_rooted_cut D v hi hB hConnD
  obtain ⟨hE, _, _⟩ := actual_one_holed_torus_rooted_cut E w he hE hConnE
  let e : Fin D.components ≃ Fin E.components :=
    ⟨fun _ => w, fun _ => v, fun c => (hD c).symm, fun c => (hE c).symm⟩
  have hGen (c : Fin D.components) : E.genus (e c) = D.genus c := by
    change E.genus w = D.genus c
    rw [hD c, hGenD, hGenE]
  let I : D.Isomorphism E :=
    ⟨e, fun _ => ε, hGen, fun _ => (hE _).symm, fun _ _ => (hE _).symm⟩
  exact ⟨I, rfl⟩

end WP.External.MulticurveCutData
