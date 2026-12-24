import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAdjunction

/-! The actual logarithmic line has trivial residue at the added section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

def previousAtLast :
    markedCotangent F (Fin.last n) ≅
      (Scheme.Modules.pullback (last F)).obj (L (old F h)) := by
  let _ := last_pole_free F h (K F)
  exact Adjunction.marked F (Fin.last n) ≪≫ asIso ((Scheme.Modules.pullback (last F)).map
    (actualStableMarkedLogarithmicTwist_inclusion (old F h) (K F)))

def residueUnit :
    (Scheme.Modules.pullback (last F)).obj (L F) ≅ unit (Spec (CommRingCat.of R)) :=
  residueLine F h ≪≫ homIso _ (Iso.refl _) (previousAtLast F h).symm ≪≫
    Adjunction.scalarEnd F (Fin.last n)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
