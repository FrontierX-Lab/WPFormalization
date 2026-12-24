import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCGeometrySource
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldRepresentation

/-! Varying the coordinates of a fixed original finite BC shape keeps
the same free alphabet of actual terminal folds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

/-- The original finite deck words use the literal, angle-independent
leaf alphabet of the fixed BC shape. -/
def actualFiniteShapeWordEquiv {s : Shape} (x : Coordinates s) (R : FiniteRealization ⟨s, x⟩) :
    FreeGroup (LeafIndex s) ≃* Deck (openingOldReference R).val :=
  (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)).trans
    (finiteOriginFoldWords R.geometry)

/-- A given member of the fixed alphabet evaluates at its physical fold
in every realization of the original shape. -/
theorem actual_finite_shape_word_equiv_leaf {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (i : LeafIndex s) :
    actualFiniteShapeWordEquiv x R (FreeGroup.of i) =
      actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy
        (actualLeafIndexEquiv ⟨s, x⟩ i) := by
  apply Subtype.ext
  change openingFoldHom R.geometry.atlas 0
    (FreeGroup.map (actualLeafIndexEquiv ⟨s, x⟩) (FreeGroup.of i)) =
      foldGenerator R.geometry.atlas (actualLeafIndexEquiv ⟨s, x⟩ i).val
  rw [FreeGroup.map.of,openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]

/-- The same original marked words give a common reference deck space
for any two parameter values of a given shape. -/
def actualFiniteCommonShapeDeckChange {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) :
    Deck (openingOldReference R).val ≃* Deck (openingOldReference S).val :=
  (actualFiniteShapeWordEquiv x R).symm.trans (actualFiniteShapeWordEquiv y S)

/-- In this common deck space the finite developing representations
evaluate the actual shape words, with no chosen representative for each word. -/
def actualFiniteCommonShapeRepresentation {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) :
    Representation (openingOldReference R) :=
  ⟨(Deck (openingOldReference S).val).subtype.comp
    (actualFiniteCommonShapeDeckChange x y R S).toMonoidHom⟩

theorem actual_finite_common_shape_representation_word {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) (w : FreeGroup (LeafIndex s)) :
    (actualFiniteCommonShapeRepresentation x y R S).hom (actualFiniteShapeWordEquiv x R w) =
      (actualFiniteShapeWordEquiv y S w : PSL2) := by
  unfold actualFiniteCommonShapeRepresentation actualFiniteCommonShapeDeckChange
  simp only [MonoidHom.comp_apply,MulEquiv.trans_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

theorem actual_finite_common_shape_representation_range {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) :
    (actualFiniteCommonShapeRepresentation x y R S).hom.range =
      Deck (openingOldReference S).val := by
  unfold actualFiniteCommonShapeRepresentation
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr
    (actualFiniteCommonShapeDeckChange x y R S).surjective,Subgroup.map_top,Subgroup.range_subtype]

/-- The same based incoming root fold has exactly the same primitive
translation in all parameter values of the original finite shape. -/
theorem actual_finite_common_shape_representation_root {s : Shape} (x y : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩) :
    (actualFiniteCommonShapeRepresentation x y R S).hom (R.cusps.peripheral.generator 0) =
      (S.cusps.peripheral.generator 0 : PSL2) := by
  have hRoot (z : Coordinates s) (T : FiniteRealization ⟨s, z⟩) :
      actualFiniteShapeWordEquiv z T (FreeGroup.of (.inl ())) = T.cusps.peripheral.generator 0 := by
    apply Subtype.ext
    rw [actual_finite_shape_word_equiv_leaf]
    change foldGenerator T.geometry.atlas (actualLeafIndexEquiv ⟨s, z⟩ (.inl ())).val =
      (T.cusps.peripheral.generator 0 : PSL2)
    have he : (actualLeafIndexEquiv ⟨s, z⟩ (.inl ())).val = rootVertex (.inl ⟨s, z⟩) := rfl
    rw [he,←T.rootLabel]
    exact (T.leaf_generator 0).symm
  rw [←hRoot x R,actual_finite_common_shape_representation_word,hRoot y S]

end WP.V5.Brownian.BC.FiniteForestGeometry
