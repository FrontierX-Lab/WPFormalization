import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedClosedParameterDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalOverSchemes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismLocalGluing

/-! Passing from local affine marked-isomorphism coordinates to the original diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {R : Type} [CommRing R]
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- The coordinates of marked isomorphisms in one affine parameter space. The universal
unmarked arrow agrees on the projection to the target at each of these points. -/
structure ActualStableMarkedDiagonalCoordinates where
  C : Type
  [ring : CommRing C]
  [algebra : Algebra R C]
  finite : Algebra.FiniteType R C
  coord : ∀ (T : Type) [CommRing T] [Algebra R T],
    actualStableMarkedScalarTest F G T → (C →ₐ[R] T)
  natural : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : actualStableMarkedScalarTest F G A),
    coord B (actualStableMarkedScalarTestMap F G f x) = f.comp (coord A x)
  arrow : pullback F.prestable.projection (Spec.algebraMap R C) ≅
    pullback G.prestable.projection (Spec.algebraMap R C)
  «over» : arrow.hom ≫ pullback.snd G.prestable.projection (Spec.algebraMap R C) =
    pullback.snd F.prestable.projection (Spec.algebraMap R C)
  recover : ∀ (T : Type) [CommRing T] [Algebra R T] (x : actualStableMarkedScalarTest F G T),
    let l := Spec.algebraMap R T
    let t := Spec.algebraMap R C
    let a : cartesianStableFamily F l ⟶ cartesianStableFamily G l := x
    let b := Spec.map (CommRingCat.ofHom (coord T x).toRingHom)
    a.iso.hom ≫ pullback.fst G.prestable.projection l =
      markedCartesianRestriction F.prestable.projection t b l
        (actualSpecMap_algHom_over (coord T x)) ≫ arrow.hom ≫
          pullback.fst G.prestable.projection t

/-- The equalizer in the affine parameter space represents the original marked arrows. -/
theorem exists_actualStableMarkedDiagonalRepresentativeFromCoordinates
    (D : ActualStableMarkedDiagonalCoordinates F G) :
    ∃ Z : Over (Spec (CommRingCat.of R)),
      Nonempty ((actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy Z) ∧
      IsAffineHom Z.hom ∧ LocallyOfFiniteType Z.hom := by
  let : CommRing D.C := D.ring
  let : Algebra R D.C := D.algebra
  let : Algebra.FiniteType R D.C := D.finite
  exact exists_actualStableMarkedIsomorphism_of_unmarkedCoordinateRecovery
    F G D.C D.coord D.natural D.arrow D.«over» D.recover

end WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)

/-- On every complex scheme, local coordinate data yield the fppf diagonal represented
by an affine, locally finite-type, formally unramified and locally quasi-finite scheme. -/
theorem exists_actualStableMarkedIsomorphism_of_affineCoordinates
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (U : S.AffineOpenCover.{0})
    (D : ∀ i, ActualStableMarkedDiagonalCoordinates
      (cartesianStableFamily F (U.f i)) (cartesianStableFamily G (U.f i))) :
    ∃ Y : Over S,
      Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom ∧ FormallyUnramified Y.hom ∧
      LocallyQuasiFinite Y.hom := by
  let q := p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
  obtain ⟨Y, ⟨e⟩, ha, ht⟩ :=
    exists_actualStableMarkedIsomorphism_of_localRepresentatives F G U.openCover
      (fun i => exists_actualStableMarkedDiagonalRepresentativeFromCoordinates _ _ (D i))
  let _ : IsAffineHom Y.hom := ha
  let _ : LocallyOfFiniteType Y.hom := ht
  have h := actualStableMarkedAffineDiagonal_overScheme F G q Y e
  exact ⟨Y, ⟨e⟩, ha, ht, h⟩

end WP.AlgebraicGeometry.MarkedCurves
