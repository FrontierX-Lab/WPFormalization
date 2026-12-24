import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual total schemes of iterated and composite affine scalar
change have the same two structure projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R))

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev firstGround := pullback.snd p (scalarMap R S)
private abbrev doubleChange := pullback (firstGround (S := S) p) (scalarMap S T)
private abbrev compositeChange := pullback p (scalarMap R T)

private abbrev doubleToOriginal :=
  pullback.fst (firstGround (S := S) p) (scalarMap S T) ≫ pullback.fst p (scalarMap R S)
private abbrev doubleGround := pullback.snd (firstGround (S := S) p) (scalarMap S T)

/-- Pasting the two actual scalar-change squares gives the actual
pullback square for the composite ground morphism. -/
theorem actualAffineScalarPullbackComp_isPullback :
    IsPullback (doubleToOriginal (S := S) (T := T) p) (doubleGround (S := S) (T := T) p)
      p (scalarMap R T) := by
  have h := ((IsPullback.of_hasPullback (firstGround (S := S) p) (scalarMap S T)).flip.paste_vert
    (IsPullback.of_hasPullback p (scalarMap R S)).flip).flip
  have hs : scalarMap S T ≫ scalarMap R S = scalarMap R T := by
    change Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R T))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact (IsScalarTower.algebraMap_apply R S T a).symm
  rw [hs] at h
  exact h

/-- The canonical isomorphism from the actual iterated affine scalar
change to the actual composite affine scalar change. -/
def actualAffineScalarPullbackCompIso :
    doubleChange (S := S) (T := T) p ≅ compositeChange (T := T) p :=
  (actualAffineScalarPullbackComp_isPullback (S := S) (T := T) p).isoPullback

/-- The scalar pullback composition isomorphism has the original
iterated projection to the total scheme. -/
theorem actualAffineScalarPullbackCompIso_fst :
    (actualAffineScalarPullbackCompIso (S := S) (T := T) p).hom ≫ pullback.fst p (scalarMap R T) =
      doubleToOriginal (S := S) (T := T) p :=
  (actualAffineScalarPullbackComp_isPullback (S := S) (T := T) p).isoPullback_hom_fst

/-- The scalar pullback composition isomorphism preserves the actual
final ground projection. -/
theorem actualAffineScalarPullbackCompIso_snd :
    (actualAffineScalarPullbackCompIso (S := S) (T := T) p).hom ≫ pullback.snd p (scalarMap R T) =
      doubleGround (S := S) (T := T) p :=
  (actualAffineScalarPullbackComp_isPullback (S := S) (T := T) p).isoPullback_hom_snd

end WP.AlgebraicGeometry
