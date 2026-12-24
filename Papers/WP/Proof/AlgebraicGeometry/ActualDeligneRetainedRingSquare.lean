import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedOldTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingSquare

/-! Functoriality of the comparison of the two graded section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (j : Fin (n + 1))
    (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (G : StableMarkedCurveFamily (pt D) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))


open Coefficients
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

theorem compare_square
    (f : G.prestable.curve ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (L (kept F j h)) ≅ L (kept G j k))
    (c : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (e : (Scheme.Modules.pullback f).map (addition F j h) ≫ c.hom =
      b.hom ≫ addition G j k) :
    Square (raiseSection F j h).toRingHom (Fresh.compare (kept F j h) (kept G j k) f b)
      (Fresh.compare F G f c) (raiseSection G j k).toRingHom :=
  ground_square (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L (kept F j h)) (M' := L F) (N := L (kept G j k)) (N' := L G)
    (Fresh.coverOf (kept F j h)) (C (kept F j h)).frame (Fresh.coverOf F) (C F).frame f b c
    (Fresh.coverOf (kept G j k)) (C (kept G j k)).frame (Fresh.coverOf G) (C G).frame
    (C (kept F j h)).covers (C F).covers (C (kept G j k)).covers (C G).covers
    (addition F j h) (addition G j k) e F.prestable.projection G.prestable.projection

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
