import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroOpenChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedMarksDiagonal
import Papers.WP.Proof.Geometry.ActualGlobalBoundaryFibreIdentifications

/-! The actual global four-marked family on its original affine parameter chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.GlobalBoundary WP.Geometry.GlobalFourMarked
open WP.Geometry.ThreePatchBase
open scoped WP.Geometry.ThreePatchBase

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ

variable {K : Type} [Field K]

variable (ρ : Polynomial ℂ →+* K) (h : GeneralFieldFibre.scalarValue ℂ K ρ ≠ 1)

local notation "u" => GeneralMarkedFibre.openPoint ℂ K ρ h

/-- The given test point on the original unrestricted first patch. -/
abbrev point := u ≫ openPatch ℂ 0

theorem point_ground (σ : ℂ →+* K) (he : ∀ a, ρ (Polynomial.C a) = σ a) :
    point ρ h ≫ axis = Spec.map (CommRingCat.ofHom σ) := by
  change (u ≫ ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫ linePolynomialChart ℂ false)
    ≫ axis = _
  rw [Category.assoc, Category.assoc, linePolynomialChart_ground, ← Category.assoc,
    GeneralMarkedFibre.openPoint_embedding]
  unfold GeneralFieldFibre.fieldPoint
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext he

private theorem localSquare : IsPullback
    (pullback.fst (ProjectiveMarkedSmoothing.structureMorphism ℂ) u ≫ localInclusion ℂ 0)
    (pullback.snd (ProjectiveMarkedSmoothing.structureMorphism ℂ) u)
    (projection ℂ) (point ρ h) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (local_isPullback ℂ 0).flip

private theorem localMark_eq (i : Fin 4) :
    fibreMarks (model).prestable (point ρ h) i ≫ (localSquare ρ h).isoPullback.inv =
      GeneralMarkedFibre.restrictedMark ℂ K ρ h i := by
  apply pullback.hom_ext
  · apply (cancel_mono (localInclusion ℂ 0)).mp
    rw [Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst]
    change cartesianMarks _ _ _ (model).prestable.section_eq i ≫
      pullback.fst (model).prestable.projection (point ρ h) =
      GeneralMarkedFibre.restrictedMark ℂ K ρ h i ≫
        pullback.fst (ProjectiveMarkedSmoothing.structureMorphism ℂ) u ≫ localInclusion ℂ 0
    rw [cartesianMarks_fst, ← Category.assoc, GeneralMarkedFibre.restrictedMark_fst,
      Category.assoc]
    change (u ≫ openPatch ℂ 0) ≫ sectionMap ℂ i = _
    rw [Category.assoc, sectionMap_original]
    rfl
  rw [Category.assoc, IsPullback.isoPullback_inv_snd]
  exact (cartesianMarks_snd _ _ _ (model).prestable.section_eq i).trans
    (pullback.lift_snd _ _ _).symm

/-- The original family at the chosen point, including all four prescribed marks. -/
def affineComparison :
    MarkedFamilyIso (pullback.snd (model).prestable.projection (point ρ h))
      (GeneralFieldFibre.structureMorphism ℂ K ρ)
      (fibreMarks (model).prestable (point ρ h)) (GeneralMarkedFibre.fieldMark ℂ K ρ) := by
  let e := (localSquare ρ h).isoPullback.symm ≪≫ GeneralMarkedFibre.restrictedFibreIso ℂ K ρ h
  refine ⟨e, ?_, ?_⟩
  · unfold e
    rw [Iso.trans_hom, Category.assoc, GeneralMarkedFibre.restrictedFibreIso_ground]
    exact (localSquare ρ h).isoPullback_inv_snd
  intro i
  unfold e
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, localMark_eq,
    GeneralMarkedFibre.restrictedMark_fieldMark]

end WP.AlgebraicGeometry.MarkedCurves.FourChart
