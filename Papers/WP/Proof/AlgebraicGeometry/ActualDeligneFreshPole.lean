import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLogarithmic
import Papers.WP.Proof.Geometry.ActualClosedIdealProductHomSheaf

/-! On the original curve the new logarithmic line is the one-point twist of the old one. -/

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

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

def newTwist (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) (M : F.prestable.curve.Modules) :
    actualStableMarkedLogarithmicTwist F M ≅
      homSheaf F.prestable.curve (ideal (last F))
        (actualStableMarkedLogarithmicTwist (old F h) M) :=
  actualClosedIdealProductHomSheafIso (last F) (retained F h) (full F)
    ((product F h).trans (mul_comm _ _)) M
    (actualStableMarkedIdeal_effectiveCartier_over_any_base F (Fin.last n))

end Fresh

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

def logarithmicPole :
    L F ≅ homSheaf F.prestable.curve (ideal (last F)) (L (old F h)) :=
  newTwist F h (K F)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
