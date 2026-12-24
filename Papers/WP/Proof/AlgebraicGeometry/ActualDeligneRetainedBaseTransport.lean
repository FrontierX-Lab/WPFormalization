import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedOldTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseNatural

/-! Functoriality of the old logarithmic inclusion along base changes. -/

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
local notation "v" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "L" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

theorem stableOver (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks j.succAboveEmb F)) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks j.succAboveEmb G) :=
  (cartesianStableFamily (kept F j h) t).stable

private def β {m : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback (pullback.fst A.prestable.projection t)).obj
      (actualStableMarkingIdealModule A) ≅
        actualStableMarkingIdealModule (cartesianStableFamily A t) := by
  let _ := actualStableMarkingIdealModule_baseChangeMap_isIso A t
  exact asIso (actualStableMarkingIdealModule_baseChangeMap A t)

private theorem transport_eq {m : ℕ}
    (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m) :
    (L A t).hom =
      transport (pullback.fst A.prestable.projection t) (β A t)
        (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase A t) := by
  let S := (cartesianStableFamily A t).prestable.curve
  let w := pullback.fst A.prestable.projection t
  let e := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase A t
  change (comparison w (actualStableMarkingIdealModule A) (K A) ≫
    (homIso S (β A t) (Iso.refl _)).hom) ≫ (homIso S (Iso.refl _) e).hom = _
  rw [Category.assoc, homIso_comp_hom, Iso.trans_refl, Iso.refl_trans]
  rfl

theorem inclusionLine_baseChange :
    (Scheme.Modules.pullback v).map (addition F j h) ≫ (L F t).hom =
      (L (kept F j h) t).hom ≫ addition G j (stableOver j F t h) :=
  add_square j F h G (stableOver j F t h) (K F) (K G) v (β F t) (β (kept F j h) t)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase (kept F j h) t)
    (L F t).hom (L (kept F j h) t).hom
    (actualStableMarkingIdealModule_baseChangeMap_inclusion F t)
    (actualStableMarkingIdealModule_baseChangeMap_inclusion (kept F j h) t)
    rfl (transport_eq t F) (transport_eq t (kept F j h))

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
