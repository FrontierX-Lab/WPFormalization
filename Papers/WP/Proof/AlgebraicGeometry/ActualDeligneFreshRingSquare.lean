import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshChart

/-! Naturality of the graded inclusion along a square of the actual logarithmic lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic Coefficients

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

def compare {m : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (B : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g m)
    (f : B.prestable.curve ⟶ A.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (L A) ≅ L B) :
    ringOf A →+* ringOf B :=
  actualRankOneSectionRing_groundPullbackToFrames (coverOf A) (C A).frame (coverOf B) (C B).frame
    A.prestable.projection B.prestable.projection f b (C A).covers (C B).covers

theorem compare_square
    (f : G.prestable.curve ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (L (old F h)) ≅ L (old G k))
    (c : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (e : (Scheme.Modules.pullback f).map (inclusionLine F h) ≫ c.hom =
      b.hom ≫ inclusionLine G k) :
    Square (extend F h).toRingHom (compare (old F h) (old G k) f b)
      (compare F G f c) (extend G k).toRingHom :=
  ground_square (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L (old F h)) (M' := L F) (N := L (old G k)) (N' := L G)
    (coverOf (old F h)) (C (old F h)).frame (coverOf F) (C F).frame f b c
    (coverOf (old G k)) (C (old G k)).frame (coverOf G) (C G).frame
    (C (old F h)).covers (C F).covers (C (old G k)).covers (C G).covers
    (inclusionLine F h) (inclusionLine G k) e F.prestable.projection G.prestable.projection

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
