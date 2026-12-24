import Papers.WP.Proof.Local.RankTwo.ActualGroup
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Evaluation of the two original generators in the literal subgroup
cover. Its surjectivity follows from actual generation of that subgroup. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.RankTwo

open WP.V5.Local.Representation

theorem actual_two_generator_word_evaluation_surjective (Γ : SurfaceGroup) (a b : Deck Γ) :
    Function.Surjective
      (FreeGroup.lift (fun j : Bool =>
        if j then leftGenerator Γ a b else rightGenerator Γ a b)) := by
  apply MonoidHom.range_eq_top.mp
  rw [FreeGroup.range_lift_eq_closure]
  have hPair : Set.range (fun j : Bool => if j then leftGenerator Γ a b else rightGenerator Γ a b) =
      {leftGenerator Γ a b, rightGenerator Γ a b} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      cases j
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
      · exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [hPair, generators_generate]

end WP.V5.Local.RankTwo
