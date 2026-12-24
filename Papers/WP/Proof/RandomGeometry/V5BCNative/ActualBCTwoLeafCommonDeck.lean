import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafReferencePants

/-! Every point in the original two-leaf cell has the same labelled free
deck words. Their evaluations are the exact original based folds. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The root, left child and right child are the common based-word alphabet. -/
def bcTwoLeafFoldIndex (p : ℝ × ℝ) (j : Fin 3) : OpeningFoldIndex (actualBCTwoLeafTree p) :=
  ![⟨rootVertex _,rfl⟩,⟨addressVertex _ [false] (by rfl),rfl⟩,
    ⟨addressVertex _ [true] (by rfl),rfl⟩] j

private theorem bc_two_leaf_fold_index_bijective (p : ℝ × ℝ) :
    Function.Bijective (bcTwoLeafFoldIndex p) := by
  constructor
  · intro i j h
    have he := congrArg (fun v : OpeningFoldIndex (actualBCTwoLeafTree p) => v.val.val) h
    fin_cases i <;> fin_cases j <;> first | rfl | cases he
  · intro a
    rcases actual_bc_two_leaf_fold_index_cases p a with ha | ha | ha
    · exact ⟨0,Subtype.ext ha.symm⟩
    · exact ⟨1,Subtype.ext ha.symm⟩
    · exact ⟨2,Subtype.ext ha.symm⟩

/-- All terminal folds in a size-two tree are its root and two children. -/
def bcTwoLeafFoldEquiv (p : ℝ × ℝ) : Fin 3 ≃ OpeningFoldIndex (actualBCTwoLeafTree p) :=
  Equiv.ofBijective (bcTwoLeafFoldIndex p) (bc_two_leaf_fold_index_bijective p)

/-- The common free group evaluates faithfully in the original actual
deck group, with the physical fold generators as its basis values. -/
def bcTwoLeafWordEquiv (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    FreeGroup (Fin 3) ≃* Deck (actualBCTwoLeafCofinite p R).val :=
  let D := R.geometry.atlas
  (FreeGroup.freeGroupCongr (bcTwoLeafFoldEquiv p)).trans
    ((MonoidHom.ofInjective (openingFoldHom_injective D (show (0 : ℝ) ≤ 0 from le_rfl))).trans
      (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D)))

theorem bc_two_leaf_word_equiv_fold (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (j : Fin 3) :
    bcTwoLeafWordEquiv p R (FreeGroup.of j) =
      actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy (bcTwoLeafFoldIndex p j) := by
  apply Subtype.ext
  change openingFoldHom R.geometry.atlas 0
    (FreeGroup.map (bcTwoLeafFoldEquiv p) (FreeGroup.of j)) =
      foldGenerator R.geometry.atlas (bcTwoLeafFoldIndex p j).val
  rw [FreeGroup.map.of]
  simpa only [bcTwoLeafFoldEquiv,Equiv.ofBijective_apply,openingFoldHom,FreeGroup.lift_apply_of]
    using openingFoldGenerator_zero R.geometry.atlas (bcTwoLeafFoldIndex p j)

/-- The same marked words identify the two actual deck groups as abstract
groups across a change in the original angle parameters. -/
def bcTwoLeafDeckChange (p q : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    Deck (actualBCTwoLeafCofinite p R).val ≃* Deck (actualBCTwoLeafCofinite q S).val :=
  (bcTwoLeafWordEquiv p R).symm.trans (bcTwoLeafWordEquiv q S)

theorem bc_two_leaf_deck_change_fold (p q : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) (j : Fin 3) :
    bcTwoLeafDeckChange p q R S
      (actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy (bcTwoLeafFoldIndex p j)) =
      actualFiniteLeafDeck S.geometry.atlas S.geometry.holonomy (bcTwoLeafFoldIndex q j) := by
  rw [←bc_two_leaf_word_equiv_fold,bcTwoLeafDeckChange,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply,bc_two_leaf_word_equiv_fold]

end WP.V5.Brownian.BC.FiniteForestGeometry
