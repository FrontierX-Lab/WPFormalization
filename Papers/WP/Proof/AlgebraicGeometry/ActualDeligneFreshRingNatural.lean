import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseNatural

/-! Naturality of extending the original sections under marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

theorem Square.at_alg {R T A B C D : Type} [CommRing R] [CommRing T]
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra T C] [Algebra T D]
    (p : A →ₐ[R] B) (q : C →ₐ[T] D) {b : A →+* C} {c : B →+* D}
    (h : Square p.toRingHom b c q.toRingHom) (x : A) :
    q (b x) = c (p x) := h x

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

def oldIso : old F h ≅ old G k := (asIso (oldHom h k e.inv)).symm

theorem iso_square :
    Square (extend F h).toRingHom (forward (oldIso h k e)) (forward e) (extend G k).toRingHom :=
  compare_square F h G k e.inv.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := old F h) (H := old G k) (oldHom h k e.inv))
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) e.inv)
    (inclusionLine_familyIso h k e.inv)

theorem extend_forward (x : ringOf (old F h)) :
    extend G k (forward (oldIso h k e) x) = forward e (extend F h x) :=
  Square.at_alg (extend F h) (extend G k) (iso_square h k e) x

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
