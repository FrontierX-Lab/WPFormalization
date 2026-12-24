import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonFrameMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerMatrixTransport

/-! Adding one retained-stable mark gives the actual graded map of logarithmic sections. -/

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

open ArbitraryLogarithmic

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

private abbrev opens {m : ℕ} (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (i : Fin (C H).size) := ((C H).opens i).val

def extend : ringOf (old F h) →ₐ[R] ringOf F :=
  Coefficients.groundMap (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    (opens (old F h)) (C (old F h)).frame (opens F)
    (C F).frame (inclusionLine F h) (C (old F h)).covers (C F).covers F.prestable.projection

end Fresh


end WP.AlgebraicGeometry.MarkedCurves.Deligne
