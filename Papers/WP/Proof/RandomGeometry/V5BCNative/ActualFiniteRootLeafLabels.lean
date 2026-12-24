import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedLeaves
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldLift

/-! The physical incoming leaf has label zero, and the other leaf labels
enumerate the literal finite-code leaf folds. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead
open WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation

/-- Enumerate the original folded leaves with the actual incoming vertex first. -/
def actualFiniteRootLeafLabels (t : FiniteTree) :
    Fin (t.1.numLeaves + 1) ≃ OpeningFoldIndex t := by
  have h : Fintype.card (LeafIndex t.1) = t.1.numLeaves + 1 := by
    rw [←Nat.card_eq_fintype_card,leafIndex_card]
  let e : Fin (t.1.numLeaves + 1) ≃ LeafIndex t.1 :=
    (finCongr h.symm).trans (Fintype.equivFin _).symm
  exact ((Equiv.swap 0 (e.symm (.inl ()))).trans e).trans (actualLeafIndexEquiv t)

theorem actualFiniteRootLeafLabels_zero (t : FiniteTree) :
    (actualFiniteRootLeafLabels t 0).val = rootVertex (.inl t) := by
  unfold actualFiniteRootLeafLabels
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]
  rfl

/-- The generator attached to a literal leaf of the developed finite code. -/
def actualFiniteLeafDeck {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (v : OpeningFoldIndex t) : Deck (actualGroup D H) :=
  ⟨foldGenerator D v.val, Subgroup.subset_closure ⟨v.val,v.property,rfl⟩⟩

private theorem openingFoldSurfaceGroup_zero_eq {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D) :
    openingFoldSurfaceGroup D 0 le_rfl = actualGroup D H := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  exact Set.ext (fun a => show a ∈ (openingFoldHom D 0).range ↔ a ∈ holonomyGroup D from by
    rw [openingFoldGroup_zero_eq_old_holonomy])

theorem actualFiniteLeafDeck_primitive {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (v : OpeningFoldIndex t) :
    IsPrimitiveDeck (actualGroup D H) (actualFiniteLeafDeck D H v) := by
  let h := openingFoldSurfaceGroup_zero_eq D H
  have hE : ∃ (d : Deck (openingFoldSurfaceGroup D 0 le_rfl)),
      IsPrimitiveDeck (openingFoldSurfaceGroup D 0 le_rfl) d ∧
        (d : PSL2) = (actualFiniteLeafDeck D H v : PSL2) := by
    refine ⟨openingFoldDeckElement D 0 le_rfl v,actual_opened_fold_is_primitive D 0 le_rfl v,?_⟩
    exact openingFoldGenerator_zero D v
  rw [h] at hE
  obtain ⟨d,hd,hval⟩ := hE
  exact (Subtype.ext hval : d = actualFiniteLeafDeck D H v) ▸ hd

end WP.V5.Brownian.BC.FiniteForestGeometry
