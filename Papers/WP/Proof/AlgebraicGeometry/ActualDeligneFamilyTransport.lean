import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierTransportCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseNatural

/-! The actual transport data attached to marked isomorphisms and base changes. -/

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

def alongIso : Transport F h G k where
  f := e.inv.iso.hom
  affine := by infer_instance
  mark := ⟨𝟙 _,(e.inv.marks (Fin.last n)).trans (Category.id_comp _).symm⟩
  prior := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
    (F := old F h) (H := old G k) (oldHom h k e.inv)
  now := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) e.inv
  natural := inclusionLine_familyIso h k e.inv

variable {T : Type} [CommRing T] (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

def alongBase : Transport F h (cartesianStableFamily F t) (stableOver F t h) where
  f := pullback.fst F.prestable.projection t
  affine := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom t)
  mark := ⟨t,pullback.lift_fst _ _ _⟩
  prior := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase (old F h) t
  now := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t
  natural := inclusionLine_baseChange F h t

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
