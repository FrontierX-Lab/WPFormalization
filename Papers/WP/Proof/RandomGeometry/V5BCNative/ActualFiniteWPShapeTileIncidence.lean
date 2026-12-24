import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonShapeWords
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions

/-! Two original finite atlases of one shape have the same tiles, seams and folds. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead CyclicReroot
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

variable {s : Shape} (x y : Coordinates s)

local notation "V[" z "]" => Vertex (.inl (⟨s, z⟩ : FiniteTree))

/-- The same original rooted address at the other strict finite shape parameter. -/
def actualFiniteCommonShapeVertex : V[x] ≃ V[y] :=
  (vertexIndexEquiv ⟨s, x⟩).symm.trans (vertexIndexEquiv ⟨s, y⟩)

theorem actual_finite_common_shape_vertex_address (v : V[x]) :
    (actualFiniteCommonShapeVertex x y v).val = v.val := by
  let E := vertexIndexEquiv (⟨s, x⟩ : FiniteTree)
  obtain ⟨i,rfl⟩ := E.surjective v
  change ((vertexIndexEquiv ⟨s, y⟩) (E.symm (E i))).val = (E i).val
  rw [E.symm_apply_apply]
  rcases i with _ | _ <;> rfl

theorem actual_finite_common_shape_vertex_symm :
    (actualFiniteCommonShapeVertex x y).symm = actualFiniteCommonShapeVertex y x := rfl

theorem actual_finite_common_shape_vertex_root :
    actualFiniteCommonShapeVertex x y (rootVertex (.inl (⟨s, x⟩ : FiniteTree))) =
      rootVertex (.inl (⟨s, y⟩ : FiniteTree)) :=
  Subtype.ext (actual_finite_common_shape_vertex_address x y _)

theorem actual_finite_common_shape_paired (v w : V[x]) (j k : Fin 3) :
    Paired (.inl (⟨s, x⟩ : FiniteTree)) v j w k ↔
      Paired (.inl (⟨s, y⟩ : FiniteTree)) (actualFiniteCommonShapeVertex x y v) j
        (actualFiniteCommonShapeVertex x y w) k := by
  simp only [Paired, AdjacentSides,actual_finite_common_shape_vertex_address]

/-- The same original folded leaf, using its fixed free alphabet element. -/
def actualFiniteCommonShapeFold : OpeningFoldIndex ⟨s, x⟩ ≃ OpeningFoldIndex ⟨s, y⟩ :=
  (actualLeafIndexEquiv ⟨s, x⟩).symm.trans (actualLeafIndexEquiv ⟨s, y⟩)

theorem actual_finite_common_shape_fold_vertex (v : OpeningFoldIndex ⟨s, x⟩) :
    (actualFiniteCommonShapeFold x y v).val = actualFiniteCommonShapeVertex x y v.val := by
  let E := actualLeafIndexEquiv (⟨s, x⟩ : FiniteTree)
  obtain ⟨i,rfl⟩ := E.surjective v
  apply Subtype.ext
  rw [actual_finite_common_shape_vertex_address]
  change ((actualLeafIndexEquiv ⟨s, y⟩) (E.symm (E i))).val.val = (E i).val.val
  rw [E.symm_apply_apply]
  change (vertexIndexToAddress ⟨s, y⟩ (vertexPartitionEquiv s (.inr i))).val =
    (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr i))).val
  rcases vertexPartitionEquiv s (.inr i) with _ | _ <;> rfl

theorem actual_finite_common_shape_fold_deck (R : FiniteRealization ⟨s, x⟩)
    (S : FiniteRealization ⟨s, y⟩) (v : OpeningFoldIndex ⟨s, x⟩) :
    actualFiniteCommonShapeDeckChange x y R S
        (actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy v) =
      actualFiniteLeafDeck S.geometry.atlas S.geometry.holonomy
        (actualFiniteCommonShapeFold x y v) := by
  let E := actualLeafIndexEquiv (⟨s, x⟩ : FiniteTree)
  obtain ⟨i,rfl⟩ := E.surjective v
  have hV : actualFiniteCommonShapeFold x y (E i) = actualLeafIndexEquiv ⟨s, y⟩ i := by
    change (actualLeafIndexEquiv ⟨s, y⟩) (E.symm (E i)) = _
    rw [E.symm_apply_apply]
  rw [hV,←actual_finite_shape_word_equiv_leaf,←actual_finite_shape_word_equiv_leaf]
  exact (congrArg (actualFiniteShapeWordEquiv y S)
    ((actualFiniteShapeWordEquiv x R).symm_apply_apply (FreeGroup.of i)))

theorem actual_finite_common_shape_deck_change_symm (R : FiniteRealization ⟨s, x⟩)
    (S : FiniteRealization ⟨s, y⟩) :
    (actualFiniteCommonShapeDeckChange x y R S).symm =
      actualFiniteCommonShapeDeckChange y x S R := rfl

/-- Place the change in the physical center on each actual side independently. -/
def actualFiniteCommonShapeSideShift (v : V[x]) (j : Fin 3) : ℝ :=
  vertexCentre (.inl (⟨s, y⟩ : FiniteTree)) (actualFiniteCommonShapeVertex x y v) j -
    vertexCentre (.inl (⟨s, x⟩ : FiniteTree)) v j

theorem actual_finite_common_shape_side_shift_reverse (v : V[x]) (j : Fin 3) :
    actualFiniteCommonShapeSideShift y x (actualFiniteCommonShapeVertex x y v) j =
      -actualFiniteCommonShapeSideShift x y v j := by
  have h := (actualFiniteCommonShapeVertex x y).symm_apply_apply v
  rw [actual_finite_common_shape_vertex_symm] at h
  simp only [actualFiniteCommonShapeSideShift,h]
  ring

theorem actual_finite_common_shape_side_shift_fold (v : OpeningFoldIndex ⟨s, x⟩)
    (j : Fin 3) : actualFiniteCommonShapeSideShift x y v.val j = 0 := by
  unfold actualFiniteCommonShapeSideShift vertexCentre
  rw [←actual_finite_common_shape_fold_vertex,
    show vertexAngles (.inl (⟨s, x⟩ : FiniteTree)) v.val = none from v.property,
    show vertexAngles (.inl (⟨s, y⟩ : FiniteTree)) (actualFiniteCommonShapeFold x y v).val = none
      from (actualFiniteCommonShapeFold x y v).property]
  exact sub_self 0

end WP.V5.Brownian.BC.FiniteForestGeometry
