import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeTileIncidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPeriod

/-! A model corner of the original strict angle cell uses its fixed actual
free leaf word throughout the whole marked shape family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common FiniteForestCoding VertexRoot OpeningHead

private def shapeLeafAddress (s : Shape) (i : LeafIndex s) : Option (List Bool) :=
  vertexAddress s (vertexPartitionEquiv s (.inr i))

private theorem shape_leaf_address_eq {s : Shape} (x : Coordinates s) (i : LeafIndex s) :
    (actualLeafIndexEquiv ⟨s, x⟩ i).val.val = shapeLeafAddress s i := by
  change (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr i))).val =
    vertexAddress s (vertexPartitionEquiv s (.inr i))
  rcases vertexPartitionEquiv s (.inr i) with _ | _ <;> rfl

private theorem shape_word_address (s : Shape) (x : Coordinates s) (d : FreeGroup (LeafIndex s)) :
    FreeGroup.map (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val)
      (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) d) =
        FreeGroup.map (shapeLeafAddress s) d := by
  rw [FreeGroup.freeGroupCongr_apply,FreeGroup.map.comp]
  congr 2
  exact funext (shape_leaf_address_eq x)

private theorem original_fold_address_injective (t : FiniteTree) :
    Function.Injective (fun b : OpeningFoldIndex t => b.val.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem actual_finite_common_shape_leaf_iff {s : Shape} (x y : Coordinates s)
    (v : Vertex (.inl (⟨s, x⟩ : FiniteTree))) :
    IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v ↔
      IsLeaf (.inl (⟨s, y⟩ : FiniteTree)) (actualFiniteCommonShapeVertex x y v) := by
  constructor
  · intro hv
    let b : OpeningFoldIndex ⟨s, x⟩ := ⟨v,hv⟩
    have h := (actualFiniteCommonShapeFold x y b).property
    rwa [actual_finite_common_shape_fold_vertex] at h
  · intro hv
    let b : OpeningFoldIndex ⟨s, y⟩ := ⟨actualFiniteCommonShapeVertex x y v,hv⟩
    have h := (actualFiniteCommonShapeFold y x b).property
    rw [actual_finite_common_shape_fold_vertex] at h
    change IsLeaf _ (actualFiniteCommonShapeVertex y x (actualFiniteCommonShapeVertex x y v)) at h
    rwa [←actual_finite_common_shape_vertex_symm,Equiv.symm_apply_apply] at h

/-- There is a single actual free leaf word translating the original
origin frame to the named same-shape corner at every strict coordinate. -/
theorem actual_finite_shape_corner_word_readout {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (D : DevelopingAtlas (.inl (⟨s, x⟩ : FiniteTree)))
    (v : Vertex (.inl (⟨s, x⟩ : FiniteTree))) (j : Fin 3)
    (hj : j ≠ 2 ∨ ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v) :
    ∃ d : FreeGroup (LeafIndex s),
      ∀ (y : Coordinates s) (_hy : StrictAdmissible 0 s y)
        (E : DevelopingAtlas (.inl (⟨s, y⟩ : FiniteTree))),
        let u := actualFiniteCommonShapeVertex x y v
        ∃ r : ℝ,
          (finiteRawOriginCornerFrame E u j)⁻¹ *
            openingFoldHom E 0 (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩) d) *
              finiteRawOriginCornerFrame E (rootVertex (.inl (⟨s, y⟩ : FiniteTree))) 0 =
                originHorizontalTranslation r := by
  let e (z : Coordinates s) := FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, z⟩)
  obtain ⟨w,_,hw,_⟩ := actual_finite_origin_corner_address_word ⟨⟨s, x⟩, hx⟩ D v j hj
  let d := (e x).symm w
  refine ⟨d,?_⟩
  intro y hy E u
  have hu : j ≠ 2 ∨ ¬IsLeaf (.inl (⟨s, y⟩ : FiniteTree)) u :=
    hj.imp id (fun h hLeaf => h ((actual_finite_common_shape_leaf_iff x y v).mpr hLeaf))
  obtain ⟨w',r,hw',hR⟩ := actual_finite_origin_corner_address_word ⟨⟨s, y⟩, hy⟩ E u j hu
  have hAddr : u.val = v.val := actual_finite_common_shape_vertex_address x y v
  have hWord : e y d = w' := by
    apply FreeGroup.map_injective (original_fold_address_injective ⟨s, y⟩)
    rw [show e y d = FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩) d from rfl,
      shape_word_address s y d,hw',hAddr,←hw,←(e x).apply_symm_apply w]
    exact (shape_word_address s x d).symm
  exact ⟨r,hWord.symm ▸ hR⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
