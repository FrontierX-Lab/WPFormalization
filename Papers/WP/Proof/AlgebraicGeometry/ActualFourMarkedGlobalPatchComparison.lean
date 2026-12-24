import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedConicEtaleAtlas

/-! Cartesian restrictions of the original projective four-marked family. -/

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


open GlobalFourMarked SmoothParameterChanges

theorem global_patch_cover (p : projectiveLine ℂ) :
    ∃ (i : Fin 3) (u : Patch ℂ), openPatch ℂ i u = p :=
  (ThreePatchBase.openCover ℂ).exists_eq p

theorem global_patch_ground (i : Fin 3) : openPatch ℂ i ≫ axis = base := by
  have hg (b : Bool) : (ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫
      linePolynomialChart ℂ b) ≫ axis =
      ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) := by
    rw [Category.assoc, linePolynomialChart_ground]
  fin_cases i
  · rfl
  · exact (hg true).trans (hg false).symm
  change (ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫ linePolynomialChart ℂ false ≫
    P1AffineSymmetries.reflection ℂ) ≫ axis = _
  rw [Category.assoc, Category.assoc, P1AffineSymmetries.reflection_ground]
  exact (Category.assoc _ _ _).symm

private theorem local_mark (i : Fin 3) (j : Fin 4) :
    (cartesianStableFamily model (openPatch ℂ i)).prestable.marks j ≫
      (localPullbackIso ℂ i).inv = ProjectiveMarkedSmoothing.mark ℂ (labelPermutation i j) := by
  apply (cancel_mono (localPullbackIso ℂ i).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact sectionMap_localPullback ℂ i j

/-- The coordinate on each patch is unchanged. The section labels use the original
transition permutations from the gluing construction. -/
def global_patch_comparison (i : Fin 3) :
    cartesianStableFamily model (openPatch ℂ i) ⟶ affineChart (labelPermutation i) := by
  refine ⟨(localPullbackIso ℂ i).symm ≪≫ localPullbackIso ℂ 0, ?_, ?_⟩
  · change ((localPullbackIso ℂ i).inv ≫ (localPullbackIso ℂ 0).hom) ≫
      pullback.snd (projection ℂ) inclusion = pullback.snd (projection ℂ) (openPatch ℂ i)
    rw [Category.assoc, localPullbackIso_ground]
    exact (local_isPullback ℂ i).flip.isoPullback_inv_snd
  intro j
  change (cartesianStableFamily model (openPatch ℂ i)).prestable.marks j ≫
    (localPullbackIso ℂ i).inv ≫ (localPullbackIso ℂ 0).hom =
    (cartesianStableFamily model inclusion).prestable.marks (labelPermutation i j)
  rw [← Category.assoc, local_mark]
  exact (sectionMap_localPullback ℂ 0 (labelPermutation i j)).symm

end WP.AlgebraicGeometry.MarkedCurves.FourChart
