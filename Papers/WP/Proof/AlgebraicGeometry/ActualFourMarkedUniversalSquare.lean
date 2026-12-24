import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothClassifyingChart
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCotangentOnChartSpan

/-! The classifying square and the four intrinsic conormal lines on all test schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis



local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S T : Scheme.{0}} (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 4)

def classify : S ⟶ projectiveLine ℂ := (exists_unique_parameter p F).exists.choose

theorem classify_ground : classify p F ≫ axis = p :=
  (exists_unique_parameter p F).exists.choose_spec.1.symm

def classifyIso : F ⟶ cartesianStableFamily model (classify p F) :=
  (exists_unique_parameter p F).exists.choose_spec.2.some

/-- Formation of the classifying parameter commutes with arbitrary base change. -/
theorem classify_pull (t : T ⟶ S) :
    classify (t ≫ p) (cartesianStableFamily F t) = t ≫ classify p F := by
  apply projective_unique
  · rw [classify_ground, Category.assoc, classify_ground]
  exact inv (classifyIso (t ≫ p) (cartesianStableFamily F t)) ≫
    (cartesianStableFamilyFunctor t).map (classifyIso p F) ≫
      (cartesianStableFamilyComposition (classify p F) t).hom.app model

def classifyCurve : F.prestable.curve ⟶ (model).prestable.curve :=
  (classifyIso p F).iso.hom ≫ pullback.fst (model).prestable.projection (classify p F)

theorem classify_cartesian : IsPullback (classifyCurve p F) F.prestable.projection
    (model).prestable.projection (classify p F) ∧
    ∀ j, F.prestable.marks j ≫ classifyCurve p F = classify p F ≫ (model).prestable.marks j :=
  FreshMark.ofMarkedIso (F := model) (G := F) (b := classify p F) (classifyIso p F)

/-- Uniqueness includes the morphism of total spaces and all four marked sections. -/
theorem classify_unique (z : S ⟶ projectiveLine ℂ)
    (c : F.prestable.curve ⟶ (model).prestable.curve) (hz : z ≫ axis = p)
    (h : IsPullback c F.prestable.projection (model).prestable.projection z)
    (hm : ∀ j, F.prestable.marks j ≫ c = z ≫ (model).prestable.marks j) :
    z = classify p F ∧ c = classifyCurve p F := by
  have he : z = classify p F := projective_unique _ _ (hz.trans (classify_ground p F).symm)
    (inv (FreshMark.toMarkedIso (F := model) (G := F) h hm) ≫ classifyIso p F)
  subst z
  have ha := (actualStableGenusZero_subsingleton F _ p (by decide)).elim
    (FreshMark.toMarkedIso (F := model) (G := F) h hm) (classifyIso p F)
  refine ⟨rfl, ?_⟩
  unfold classifyCurve
  rw [← ha]
  exact h.isoPullback_hom_fst.symm

/-- These are the very conormal lines used on the global projective atlas. -/
def classifyCotangent (j : Fin 4) :
    (Scheme.Modules.pullback (classify p F)).obj (GlobalConormal.psiCandidate ℂ j) ≅
      markedCotangent F j := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso model (classify p F) j
  exact asIso (stableMarkedCotangent_baseChangeMap model (classify p F) j) ≪≫
    (stableMarkedCotangent_iso (classifyIso p F) j).symm

end WP.AlgebraicGeometry.MarkedCurves.FourChart
