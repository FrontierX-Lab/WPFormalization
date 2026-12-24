import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoAdapted
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTripleTransition

/-! The determinant isomorphism on every genuine family arrow, with its two geometric factors. -/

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

variable (x : Chart F h) (y : Chart G k)

local notation "a₀" => alongIso h k e
local notation "v₀" => Transport.target a₀ x y

theorem iso_transition [Nontrivial R]
    {s : Triple (old F h)} {t : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade t) :
    z.triple.transition v.triple e =
      s.transition t (oldIso h k e) * (((a₀).q x y) ^ 2 * (a₀).p x y) :=
  Jets.transition (oldIso h k e) e ((a₀).p x y) ((a₀).q x y)
    (iso_adapted h k e x y z.two v.two) (iso_adapted h k e x y z.three v.three)
    (iso_adapted h k e x y z.four v.four)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
