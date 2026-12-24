import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalLocalRepresentatives

/-! Realizing affine marked-diagonal coordinates by inverse maps of the original curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev p := F.prestable.projection

/-- The original finite-type parameter and inverse relative maps give actual
diagonal coordinates when their first projections recover the marked tests. -/
def actualStableMarkedDiagonalCoordinatesOfInverseMaps [Algebra.FiniteType R D]
    (coord : ∀ (T : Type) [CommRing T] [Algebra R T],
      actualStableMarkedScalarTest F G T → (D →ₐ[R] T))
    (natural : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f : A →ₐ[R] B) (x : actualStableMarkedScalarTest F G A),
      coord B (actualStableMarkedScalarTestMap F G f x) = f.comp (coord A x))
    (a : pullback (p F) (Spec.algebraMap R D) ⟶ pullback (p G) (Spec.algebraMap R D))
    (b : pullback (p G) (Spec.algebraMap R D) ⟶ pullback (p F) (Spec.algebraMap R D))
    (ab : a ≫ b = 𝟙 _) (ba : b ≫ a = 𝟙 _)
    (ha : a ≫ pullback.snd (p G) (Spec.algebraMap R D) =
      pullback.snd (p F) (Spec.algebraMap R D))
    (recover : ∀ (T : Type) [CommRing T] [Algebra R T] (x : actualStableMarkedScalarTest F G T),
      let l := Spec.algebraMap R T
      let t := Spec.algebraMap R D
      let z : cartesianStableFamily F l ⟶ cartesianStableFamily G l := x
      let f := Spec.map (CommRingCat.ofHom (coord T x).toRingHom)
      z.iso.hom ≫ pullback.fst (p G) l =
        markedCartesianRestriction (p F) t f l
          (actualSpecMap_algHom_over (coord T x)) ≫ a ≫ pullback.fst (p G) t) :
    ActualStableMarkedDiagonalCoordinates F G where
  C := D
  ring := inferInstance
  algebra := inferInstance
  finite := inferInstance
  coord := coord
  natural := natural
  arrow := ⟨a, b, ab, ba⟩
  «over» := ha
  recover := recover

end WP.AlgebraicGeometry.MarkedCurves
