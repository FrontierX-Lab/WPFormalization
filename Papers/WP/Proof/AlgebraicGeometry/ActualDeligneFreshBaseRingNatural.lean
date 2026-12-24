import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingNatural

/-! Naturality of extending the original sections under scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

variable {T : Type} [CommRing T] (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

def pullOld : ringOf (old F h) →+*
    ringOf (old (cartesianStableFamily F t) (stableOver F t h)) :=
  pull (old F h) t

theorem pullOld_apply (x : ringOf (old F h)) : pullOld h t x = pull (old F h) t x := rfl

theorem base_square :
    Square (extend F h).toRingHom (pullOld h t) (pull F t)
      (extend (cartesianStableFamily F t) (stableOver F t h)).toRingHom :=
  compare_square F h (cartesianStableFamily F t) (stableOver F t h)
    (pullback.fst F.prestable.projection t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase (old F h) t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (inclusionLine_baseChange F h t)

theorem extend_pull (x : ringOf (old F h)) :
    extend (cartesianStableFamily F t) (stableOver F t h) (pullOld h t x) =
      pull F t (extend F h x) :=
  Square.at_alg (extend F h) (extend (cartesianStableFamily F t) (stableOver F t h))
    (base_square h t) x

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
