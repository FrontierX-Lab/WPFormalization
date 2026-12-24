import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueAlongIso

/-! Arbitrary affine base changes preserve the canonical residue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison Sections

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd
local notation "i" => Fin.last n

variable {T : Type} [CommRing T] (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

private def changeIdeal {m : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback (pullback.fst A.prestable.projection t)).obj
      (actualStableMarkingIdealModule A) ≅
        actualStableMarkingIdealModule (cartesianStableFamily A t) := by
  let _ := actualStableMarkingIdealModule_baseChangeMap_isIso A t
  exact asIso (actualStableMarkingIdealModule_baseChangeMap A t)

private theorem transport_eq {m : ℕ}
    (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m) :
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase A t).hom =
      transport (pullback.fst A.prestable.projection t) (changeIdeal A t)
        (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase A t) := by
  let S := (cartesianStableFamily A t).prestable.curve
  let w := pullback.fst A.prestable.projection t
  let e := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase A t
  change (comparison w (actualStableMarkingIdealModule A) (K A) ≫
    (homIso S (changeIdeal A t) (Iso.refl _)).hom) ≫ (homIso S (Iso.refl _) e).hom = _
  rw [Category.assoc, homIso_comp_hom, Iso.trans_refl, Iso.refl_trans]
  rfl

theorem alongBase_residue :
    (alongBase h t).PreservesResidue t (pullback.lift_fst _ _ _) :=
  Transport.of_maps (alongBase h t) t (pullback.lift_fst _ _ _)
    (changeIdeal F t) (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t)
    (actualStableMarkingIdealModule_baseChangeMap_inclusion F t)
    (Adjunction.baseChange F i t) (transport_eq t F)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
