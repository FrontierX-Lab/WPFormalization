import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase

/-! The genuine logarithmic lines entering the determinant comparison at a fresh mark. -/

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

def inclusionLine : L (old F h) ⟶ L F :=
  add F h (K F)

theorem inclusionLine_iso {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (last F))) :
    IsIso ((Scheme.Modules.pullback f).map (inclusionLine F h)) :=
  add_iso F h (K F) f hf

theorem inclusionLine_zero :
    (Scheme.Modules.pullback (last F)).map (inclusionLine F h) = 0 :=
  add_zero F h (K F)

def residueLine :
    (Scheme.Modules.pullback (last F)).obj (L F) ≅
      homSheaf (Spec (CommRingCat.of R)) (markedCotangent F (Fin.last n))
        ((Scheme.Modules.pullback (last F)).obj (L (old F h))) :=
  residue F h (K F)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
