import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetRelation
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldUnstable

/-! Contractions and their marked components under transported base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open Detach
variable {S T X A B : Scheme.{0}} {K : Type} [Field K] {p : X ⟶ S}
    (d : A ⟶ B) (q : B ⟶ T) (t : S ⟶ T) (u : X ⟶ pullback (d ≫ q) t)
    [IsIso u] (hu : u ≫ pullback.snd (d ≫ q) t = p) (y : pt K ⟶ S)

def reindex : pullback p y ≅ pullback (d ≫ q) (y ≫ t) := by
  let _ : IsIso (fibreMap y u hu) :=
    MorphismProperty.of_isPullback (P := fun _ _ f => IsIso f)
      (fibreMap_pullback y u hu).flip inferInstance
  exact asIso (fibreMap y u hu) ≪≫ iteratedPullbackIso (d ≫ q) t y

theorem reindex_over :
    (reindex d q t u hu y).hom ≫ pullback.snd (d ≫ q) (y ≫ t) = pullback.snd p y := by
  change (_ ≫ (iteratedPullbackIso _ _ _).hom) ≫ _ = _
  rw [Category.assoc,iteratedPullbackIso_snd]
  exact fibreMap_snd y u hu

theorem reindex_mark {a : S ⟶ X} (ha : a ≫ p = 𝟙 _) {b : T ⟶ A}
    (hb : b ≫ d ≫ q = 𝟙 _) (he : a ≫ u = sec t hb) :
    sec y ha ≫ (reindex d q t u hu y).hom = sec (y ≫ t) hb := by
  change _ ≫ fibreMap y u hu ≫ (iteratedPullbackIso _ _ _).hom = _
  apply pullback.hom_ext
  · simp only [Category.assoc,iteratedPullbackIso_fst,fibreMap_fst_assoc,
      sec_fst_assoc,sec_fst]
    rw [← Category.assoc a,he,sec_fst]
  simp only [Category.assoc,iteratedPullbackIso_snd,fibreMap_snd,sec_snd]

omit [IsIso u] in
include hu in
theorem changed_over :
    (u ≫ actualContractionBaseChange d q t) ≫ pullback.snd q t = p := by
  rw [Category.assoc,actualContractionBaseChange_snd,hu]

theorem reindex_changed :
    (reindex d q t u hu y).hom ≫ actualContractionBaseChange d q (y ≫ t) =
      fibreMap y (u ≫ actualContractionBaseChange d q t) (changed_over d q t u hu) ≫
        (iteratedPullbackIso q t y).hom := by
  change (fibreMap y u hu ≫ (iteratedPullbackIso _ _ _).hom) ≫ _ = _
  apply pullback.hom_ext
  · simp only [Category.assoc, actualContractionBaseChange_fst,iteratedPullbackIso_fst_assoc,
      iteratedPullbackIso_fst,fibreMap_fst_assoc]
  simp only [Category.assoc, actualContractionBaseChange_snd,iteratedPullbackIso_snd,fibreMap_snd]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
