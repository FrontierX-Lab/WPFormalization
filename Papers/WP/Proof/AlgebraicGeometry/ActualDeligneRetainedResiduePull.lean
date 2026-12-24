import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedResidueNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueBaseChange

/-! Base change and marked isomorphisms preserve the canonical residue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))

local notation "σ" => sectionAt F k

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


local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "G" => cartesianStableFamily F t
local notation "τ" => sectionAt G k

theorem residue_pull :
    induced σ τ f t (actualStableMarkedSection_baseChange_isPullback F t k).w
      (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t).hom ≫
      (residueUnit G k).hom =
    (Scheme.Modules.pullback t).map (residueUnit F k).hom ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso t).hom :=
  residue_natural F k G f t (actualStableMarkedSection_baseChange_isPullback F t k).w
    (changeIdeal F t)
    (actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (actualStableMarkingIdealModule_baseChangeMap_inclusion F t)
    (Adjunction.baseChange F k t) (transport_eq t F)

theorem residue_iso {H : StableMarkedCurveFamily (pt R) g (n + 1)}
    (e : F ≅ H) :
    induced σ (sectionAt H k) e.inv.iso.hom (𝟙 _) ((e.inv.marks k).trans (Category.id_comp _).symm)
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) e.inv).hom ≫
      (residueUnit H k).hom =
    (Scheme.Modules.pullback (𝟙 _)).map (residueUnit F k).hom ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso (𝟙 _)).hom :=
  residue_natural F k H e.inv.iso.hom (𝟙 _) ((e.inv.marks k).trans (Category.id_comp _).symm)
    (actualStableMarkingIdealModule_familyIso (F := F) (H := H) e.inv)
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) e.inv)
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) e.inv)
    (beta_inclusion _ _ _ _ _) (Adjunction.family k e.inv) rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
