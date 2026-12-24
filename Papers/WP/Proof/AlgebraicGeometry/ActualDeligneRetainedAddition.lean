import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLogarithmic

/-! Adding the omitted mark on the prestable source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog

open Scheme.IdealSheafData
open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal.Comparison

variable {R : Type} [CommRing R] {g n : ℕ} (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (k : Fin (n + 1))

local notation "Y" => Relative.retained F k
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase F
local notation "M" => actualStableCanonicalModuleLine_arbitraryBase F

abbrev sectionAt := F.prestable.marks k

instance sectionAt_closed : IsClosedImmersion (sectionAt F k) :=
  stableMarked_section_isClosedImmersion F _

abbrev oldDivisor : F.prestable.curve.IdealSheafData := markingDivisorIdeal Y

theorem sum_divisor :
    actualStableMarkingDivisorIdeal F = oldDivisor F k * (sectionAt F k).ker := by
  rw [actualStableMarkingDivisorIdeal, Fin.prod_univ_succAbove _ k, mul_comm]
  rfl

abbrev oldSub := (oldDivisor F k).subschemeι

theorem previous_le : (Fresh.full F).ker ≤ (oldSub F k).ker := by
  rw [Fresh.full, oldSub, ker_subschemeι, ker_subschemeι, sum_divisor]
  exact mul_le_of_le_one_right' le_top

def oldMap : actualStableMarkingIdealModule F ⟶ markingIdealModule Y :=
  Divisor.mapIdeal (previous_le F k)

theorem oldMap_iso {Z : Scheme.{0}} (f : Z ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (sectionAt F k))) :
    IsIso ((Scheme.Modules.pullback f).map (oldMap F k)) := by
  refine Divisor.pull_off (previous_le F k) (sectionAt F k) ?_ f hf
  rw [Fresh.full, oldSub, ker_subschemeι, ker_subschemeι, sum_divisor]

def inclusionLine : canonicalLogarithmicLine Y ⟶ L :=
  mapHom F.prestable.curve _ M (oldMap F k) (𝟙 _)

theorem inclusionLine_iso {Z : Scheme.{0}} (f : Z ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (sectionAt F k))) :
    IsIso ((Scheme.Modules.pullback f).map (inclusionLine F k)) := by
  let _ := oldMap_iso F k f hf
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F f M
  let _ := markedLogarithmicTwist_homComparison_isIso Y f M
  have hi : IsIso ((Scheme.Modules.pullback f).map (inclusionLine F k) ≫
      comparison f (actualStableMarkingIdealModule F) M) := by
    unfold inclusionLine
    erw [comparison_naturality, (Scheme.Modules.pullback f).map_id]
    change IsIso (_ ≫ (homIso Z
      (asIso ((Scheme.Modules.pullback f).map (oldMap F k))).symm (Iso.refl _)).hom)
    infer_instance
  exact IsIso.of_isIso_comp_right _ (comparison f (actualStableMarkingIdealModule F) M)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
