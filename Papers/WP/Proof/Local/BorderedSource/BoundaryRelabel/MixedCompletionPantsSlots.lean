import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedChamberCofiniteCompletion

/-! Each appended pants has precisely its own two new cusp labels and
one waist, whose period is the original external physical length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Function WP.External

namespace WP.V5.BoundaryRelabelProposal

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

private theorem completion_pants_index_injective : Injective (added : Fin k → _) := by
  intro i j he
  have hv := congrArg Fin.val he
  simp only [Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

private theorem completion_original_ne_added (c : Fin D.components) (i : Fin k) :
    old c ≠ added i := by
  intro he
  have hv := congrArg Fin.val he
  simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
  omega

variable (i : Fin k)
private def completedPantsLeft : (C).Boundary (added i) :=
  .inl ⟨Fin.natAdd a (Fin.castAdd k i),completion_cusp_left D i⟩
private def completedPantsRight : (C).Boundary (added i) :=
  .inl ⟨Fin.natAdd a (Fin.natAdd k i),completion_cusp_right D i⟩
private def completedPantsWaist : (C).Boundary (added i) :=
  .inr ⟨(Fin.natAdd r i,1),completion_edge_right D i⟩

private def completedPantsSlots : Fin 3 → (C).Boundary (added i) :=
  ![completedPantsLeft D i,completedPantsRight D i,completedPantsWaist D i]

private theorem completedPantsSlots_injective : Injective (completedPantsSlots D i) := by
  have hNe : Fin.natAdd a (Fin.castAdd k i) ≠ Fin.natAdd a (i.addNat k) := by
    intro he
    have h := congrArg Fin.val he
    simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_addNat] at h
    omega
  intro j j' he
  fin_cases j <;> fin_cases j' <;> first | rfl |
    simp [completedPantsSlots,completedPantsLeft,completedPantsRight,completedPantsWaist] at he
  all_goals
    exfalso
    first | exact hNe (congrArg Subtype.val (Sum.inl.inj he))
          | exact hNe (congrArg Subtype.val (Sum.inl.inj he)).symm

private theorem completedPantsSlots_surjective : Surjective (completedPantsSlots D i) := by
  rintro (⟨j,hj⟩ | ⟨⟨j,s⟩,hj⟩)
  · revert hj
    refine Fin.addCases ?_ ?_ j
    · intro j hj
      exact (completion_original_ne_added D _ i ((completion_cusp_original D j).symm.trans hj)).elim
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro j hj
        have he := completion_pants_index_injective D ((completion_cusp_left D j).symm.trans hj)
        subst j
        exact ⟨0,rfl⟩
      · intro j hj
        have he := completion_pants_index_injective D ((completion_cusp_right D j).symm.trans hj)
        subst j
        exact ⟨1,rfl⟩
  · revert hj
    refine Fin.addCases ?_ ?_ j
    · intro j hj
      exact (completion_original_ne_added D _ i ((completion_edge_original D j s).symm.trans hj)).elim
    · intro j
      refine Fin.cases ?_ (fun u hu => ?_) s
      · intro hj
        exact (completion_original_ne_added D _ i ((completion_edge_left D j).symm.trans hj)).elim
      · have h0 : u = 0 := Subsingleton.elim _ _
        subst u
        have he := completion_pants_index_injective D ((completion_edge_right D j).symm.trans hu)
        subst j
        exact ⟨2,rfl⟩

/-- The only three formal ends of a completed pants are both new cusps
and the original positive waist, in that order. -/
def completionPantsBoundaryEquiv : Fin 3 ≃ (C).Boundary (added i) :=
  Equiv.ofBijective (completedPantsSlots D i)
    ⟨completedPantsSlots_injective D i,completedPantsSlots_surjective D i⟩

theorem completion_pants_boundaryCount : (C).boundaryCount (added i) = 3 :=
  (Fintype.card_congr (completionPantsBoundaryEquiv D i)).symm.trans (Fintype.card_fin _)

theorem completion_pants_genus : (C).genus (added i) = 0 := by
  simp only [mixedChamberCofiniteCompletion,Fin.addCases_right]

/-- The cofinite sewing period at the new waist is the original external
length, and both new cusp lengths are exactly zero. -/
theorem completion_pants_boundaryLength (x : Fin r → ℝ) (L : Fin k → ℝ) (j : Fin 3) :
    (C).boundaryLengths (mixedChamberCompletionEdgeLengths x L) (added i)
      ((Fintype.equivFin ((C).Boundary (added i))) (completionPantsBoundaryEquiv D i j)) =
        if j = 2 then L i else 0 := by
  unfold MulticurveCutData.boundaryLengths
  rw [Equiv.symm_apply_apply]
  fin_cases j <;>
    simp [completionPantsBoundaryEquiv,completedPantsSlots,completedPantsLeft,completedPantsRight,
      completedPantsWaist,mixedChamberCompletionEdgeLengths]

#print axioms completionPantsBoundaryEquiv
#print axioms completion_pants_boundaryCount
#print axioms completion_pants_boundaryLength

end WP.V5.BoundaryRelabelProposal
