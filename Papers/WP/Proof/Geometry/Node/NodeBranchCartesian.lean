import Papers.WP.Proof.Geometry.Node.NodeBranchRingPushout

/-! Spec K is the genuine categorical affine intersection of the two node
branches, with both projections the original evaluation-at-zero morphism. -/
noncomputable section
namespace WP.Geometry.NodeIntersection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

variable (K : Type*) [CommRing K] [IsDomain K]

def affineLeft : Spec (CommRingCat.of K[X]) ⟶
    Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) :=
  Spec.map (leftMap K)

def affineRight : Spec (CommRingCat.of K[X]) ⟶
    Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) :=
  Spec.map (rightMap K)

def originMorphism : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K[X]) := Spec.map (originMap K)

theorem affine_isPullback :
    IsPullback (originMorphism K) (originMorphism K) (affineLeft K) (affineRight K) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (branch_isPushout K)

abbrev AffineIntersection := pullback (affineLeft K) (affineRight K)

def affineIntersectionSpecIso : AffineIntersection K ≅ Spec (CommRingCat.of K) :=
  (affine_isPullback K).isoPullback.symm

theorem affineIntersectionSpecIso_inv_fst :
    (affineIntersectionSpecIso K).inv ≫ pullback.fst (affineLeft K) (affineRight K) =
      originMorphism K := (affine_isPullback K).isoPullback_hom_fst

theorem affineIntersectionSpecIso_inv_snd :
    (affineIntersectionSpecIso K).inv ≫ pullback.snd (affineLeft K) (affineRight K) =
      originMorphism K := (affine_isPullback K).isoPullback_hom_snd

theorem origin_to_node : originMorphism K ≫ affineLeft K =
    Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue K).toRingHom) := by
  rw [originMorphism, affineLeft, ← Spec.map_comp]
  rfl

end WP.Geometry.NodeIntersection
