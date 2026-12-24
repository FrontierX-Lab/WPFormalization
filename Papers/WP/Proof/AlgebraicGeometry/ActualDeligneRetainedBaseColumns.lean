import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedBaseTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRingSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRingIso
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationDeterminant

/-! On the stable retained locus the old and jet frame is itself an integral model. -/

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
    (t : pt D ⟶ pt R)

local notation "G" => cartesianStableFamily F t
local notation "X" => kept F j h
local notation "k" => stableOver j F t h
local notation "Y" => kept G j k

def pullOld : ringOf X →+* ringOf Y := pull X t

theorem base_square :
    Square (raiseSection F j h).toRingHom (pullOld j F h t) (pull F t)
      (raiseSection G j k).toRingHom :=
  compare_square j F h G k (pullback.fst F.prestable.projection t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase X t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (inclusionLine_baseChange j F h t)

theorem raise_pull (x : ringOf X) :
    raiseSection G j k (pullOld j F h t x) = pull F t (raiseSection F j h x) :=
  Square.at_alg (raiseSection F j h) (raiseSection G j k) (base_square j F h t) x

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
