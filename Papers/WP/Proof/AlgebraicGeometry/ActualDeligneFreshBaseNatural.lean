import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTransportSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLogarithmic

/-! Naturality of adding the last pole for arbitrary affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

local notation "G" => cartesianStableFamily F t
local notation "v" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "L" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

theorem stableOver (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G) :=
  (cartesianStableFamily (old F h) t).stable

private def β {m : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) :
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
    (Scheme.Modules.pullback v).map (inclusionLine F h) ≫ (L F t).hom =
      (L (old F h) t).hom ≫ inclusionLine G (stableOver F t h) :=
  add_square F h G (stableOver F t h) (K F) (K G) v (β F t) (β (old F h) t)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase (old F h) t)
    (L F t).hom (L (old F h) t).hom
    (actualStableMarkingIdealModule_baseChangeMap_inclusion F t)
    (actualStableMarkingIdealModule_baseChangeMap_inclusion (old F h) t)
    rfl (transport_eq t F) (transport_eq t (old F h))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
