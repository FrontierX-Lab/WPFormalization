import Papers.WP.Proof.Geometry.ActualGlobalFourSections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalStability
open ProjectiveNodeComponents ThreePatchBase GlobalFourMarked
variable (K : Type) [Field K] (L : Type) [Field L]
    (y : Spec (CommRingCat.of L) ⟶ projectiveLine K)

def fieldPatch : Fin 3 :=
  ((ThreePatchBase.openCover K).exists_eq (y (IsLocalRing.closedPoint L))).choose

theorem fieldPatch_range : Set.range y ⊆ Set.range (openPatch K (fieldPatch K L y)) := by
  have h := ((ThreePatchBase.openCover K).exists_eq (y (IsLocalRing.closedPoint L))).choose_spec
  change ∃ u : Patch K, openPatch K (fieldPatch K L y) u = y (IsLocalRing.closedPoint L) at h
  obtain ⟨u, hu⟩ := h
  rintro _ ⟨x, rfl⟩
  refine ⟨u, ?_⟩
  rw [show x = IsLocalRing.closedPoint L from Subsingleton.elim _ _]
  exact hu

def fieldLocalMap : Spec (CommRingCat.of L) ⟶ Patch K :=
  IsOpenImmersion.lift (openPatch K (fieldPatch K L y)) y (fieldPatch_range K L y)

@[reassoc] theorem fieldLocalMap_triangle :
    fieldLocalMap K L y ≫ openPatch K (fieldPatch K L y) = y :=
  IsOpenImmersion.lift_fac _ _ _

abbrev LocalFibre := pullback (ProjectiveMarkedSmoothing.structureMorphism K) (fieldLocalMap K L y)
abbrev GlobalFibre := pullback (projection K) y

theorem localFibreSquare : IsPullback
    (pullback.fst (ProjectiveMarkedSmoothing.structureMorphism K) (fieldLocalMap K L y) ≫
      localInclusion K (fieldPatch K L y))
    (pullback.snd (ProjectiveMarkedSmoothing.structureMorphism K) (fieldLocalMap K L y))
    (projection K) y := by
  have h := (IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K)
    (fieldLocalMap K L y)).paste_horiz (local_isPullback K (fieldPatch K L y)).flip
  rw [fieldLocalMap_triangle] at h
  exact h

def globalToLocalFibreIso : GlobalFibre K L y ≅ LocalFibre K L y :=
  (localFibreSquare K L y).isoPullback.symm

@[reassoc] theorem globalToLocal_ground : (globalToLocalFibreIso K L y).hom ≫
    pullback.snd _ _ = pullback.snd (projection K) y :=
  (localFibreSquare K L y).isoPullback_inv_snd

@[reassoc] theorem globalToLocal_inclusion : (globalToLocalFibreIso K L y).hom ≫
    pullback.fst _ _ ≫ localInclusion K (fieldPatch K L y) = pullback.fst (projection K) y :=
  (localFibreSquare K L y).isoPullback_inv_fst

def inducedFieldMap : Polynomial K →+* L :=
  (Spec.preimage (fieldLocalMap K L y ≫ ProjectiveMarkedSmoothing.baseEmbedding K)).hom

theorem inducedFieldPoint : GeneralFieldFibre.fieldPoint K L (inducedFieldMap K L y) =
    fieldLocalMap K L y ≫ ProjectiveMarkedSmoothing.baseEmbedding K := Spec.map_preimage _

def localOriginalIso : LocalFibre K L y ≅
    GeneralFieldFibre.Fibre K L (inducedFieldMap K L y) :=
  Prestable.iteratedPullbackIso (ProjectiveSmoothing.structureMorphism K)
    (ProjectiveMarkedSmoothing.baseEmbedding K) (fieldLocalMap K L y) ≪≫
      pullback.congrHom rfl (inducedFieldPoint K L y).symm

@[reassoc] theorem localOriginalIso_ground : (localOriginalIso K L y).hom ≫
    GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L y) = pullback.snd _ _ := by
  simp only [localOriginalIso, Iso.trans_hom, Category.assoc,
    GeneralFieldFibre.structureMorphism, pullback.congrHom_hom, pullback.lift_snd,
    Category.comp_id, Prestable.iteratedPullbackIso_snd]
  rfl

@[reassoc] theorem localOriginalIso_total : (localOriginalIso K L y).hom ≫
    GeneralFieldFibre.toTotal K L (inducedFieldMap K L y) =
      pullback.fst _ _ ≫ ProjectiveMarkedSmoothing.toTotal K := by
  simp only [localOriginalIso, Iso.trans_hom, Category.assoc,
    GeneralFieldFibre.toTotal, pullback.congrHom_hom, pullback.lift_fst,
    Category.comp_id, Prestable.iteratedPullbackIso_fst]
  rfl

def geometricFibreIso : GlobalFibre K L y ≅
    GeneralFieldFibre.Fibre K L (inducedFieldMap K L y) :=
  globalToLocalFibreIso K L y ≪≫ localOriginalIso K L y

@[reassoc] theorem geometricFibreIso_ground : (geometricFibreIso K L y).hom ≫
    GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L y) =
      pullback.snd (projection K) y := by
  rw [geometricFibreIso, Iso.trans_hom, Category.assoc, localOriginalIso_ground,
    globalToLocal_ground]

def fibreMark (j : Fin 4) : Spec (CommRingCat.of L) ⟶ GlobalFibre K L y :=
  pullback.lift (y ≫ sectionMap K j) (𝟙 _) (by
    rw [Category.assoc, sectionMap_section, Category.comp_id, Category.id_comp])

@[reassoc] theorem fibreMark_ground (j : Fin 4) :
    fibreMark K L y j ≫ pullback.snd (projection K) y = 𝟙 _ := pullback.lift_snd _ _ _

@[reassoc] theorem fibreMark_toLocal (j : Fin 4) :
    fibreMark K L y j ≫ (globalToLocalFibreIso K L y).hom =
      Prestable.familyMark K (fieldLocalMap K L y)
        (SmoothParameterChanges.labelPermutation (fieldPatch K L y) j) := by
  apply pullback.hom_ext
  · apply (cancel_mono (localInclusion K (fieldPatch K L y))).mp
    rw [Category.assoc, Category.assoc, globalToLocal_inclusion]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ =
      Prestable.familyMark K (fieldLocalMap K L y) _ ≫ pullback.fst _ _ ≫ _
    rw [pullback.lift_fst]
    change y ≫ sectionMap K j = Prestable.familyMark K (fieldLocalMap K L y) _ ≫
      Prestable.familyToOriginal K (fieldLocalMap K L y) ≫ _
    rw [Prestable.familyMark_toOriginal_assoc]
    rw [← sectionMap_original, ← Category.assoc, fieldLocalMap_triangle]
  · rw [Category.assoc, globalToLocal_ground, fibreMark_ground]
    exact (Prestable.familyMark_section K (fieldLocalMap K L y) _).symm

@[reassoc] theorem localOriginalIso_mark (j : Fin 4) :
    Prestable.familyMark K (fieldLocalMap K L y) j ≫ (localOriginalIso K L y).hom =
      GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L y) j := by
  apply pullback.hom_ext
  · change (_ ≫ (localOriginalIso K L y).hom) ≫
      GeneralFieldFibre.toTotal K L (inducedFieldMap K L y) =
        GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L y) j ≫
          GeneralFieldFibre.toTotal K L (inducedFieldMap K L y)
    rw [Category.assoc, localOriginalIso_total]
    change Prestable.familyMark K (fieldLocalMap K L y) j ≫
      Prestable.familyToOriginal K (fieldLocalMap K L y) ≫
        ProjectiveMarkedSmoothing.toTotal K = _
    rw [Prestable.familyMark_toOriginal_assoc, ProjectiveMarkedSmoothing.mark_fst,
      GeneralMarkedFibre.fieldMark_total, inducedFieldPoint, Category.assoc]
  · change (_ ≫ (localOriginalIso K L y).hom) ≫
      GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L y) =
        GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L y) j ≫
          GeneralFieldFibre.structureMorphism K L (inducedFieldMap K L y)
    rw [Category.assoc, localOriginalIso_ground]
    change Prestable.familyMark K (fieldLocalMap K L y) j ≫
      Prestable.familyProjection K (fieldLocalMap K L y) = _
    rw [Prestable.familyMark_section]
    exact (GeneralMarkedFibre.fieldMark_ground K L (inducedFieldMap K L y) j).symm

@[reassoc] theorem geometricFibreIso_mark (j : Fin 4) :
    fibreMark K L y j ≫ (geometricFibreIso K L y).hom =
      GeneralMarkedFibre.fieldMark K L (inducedFieldMap K L y)
        (SmoothParameterChanges.labelPermutation (fieldPatch K L y) j) := by
  rw [geometricFibreIso, Iso.trans_hom, ← Category.assoc, fibreMark_toLocal,
    localOriginalIso_mark]

theorem inducedFieldMap_ne_one :
    GeneralFieldFibre.scalarValue K L (inducedFieldMap K L y) ≠ 1 := by
  have h := ComponentStability.inducedFieldMap_ne_one K (𝟙 (Patch K)) L (fieldLocalMap K L y)
  simpa only [Prestable.inducedFieldMap, Category.comp_id, inducedFieldMap] using h

variable {T : Scheme.{0}} (g : T ⟶ projectiveLine K)
abbrev Changed := pullback (projection K) g

def changedProjection : Changed K g ⟶ T := pullback.snd _ _
def changedMark (j : Fin 4) : T ⟶ Changed K g :=
  pullback.lift (g ≫ sectionMap K j) (𝟙 _) (by
    rw [Category.assoc, sectionMap_section, Category.comp_id, Category.id_comp])

@[reassoc] theorem changedMark_total (j : Fin 4) :
    changedMark K g j ≫ pullback.fst (projection K) g = g ≫ sectionMap K j :=
  pullback.lift_fst _ _ _

@[reassoc] theorem changedMark_ground (j : Fin 4) :
    changedMark K g j ≫ changedProjection K g = 𝟙 _ := pullback.lift_snd _ _ _

variable (z : Spec (CommRingCat.of L) ⟶ T)

def changedFibreIso : pullback (changedProjection K g) z ≅ GlobalFibre K L (z ≫ g) :=
  Prestable.iteratedPullbackIso (projection K) g z

@[reassoc] theorem changedFibreIso_ground : (changedFibreIso K L g z).hom ≫
    pullback.snd (projection K) (z ≫ g) = pullback.snd (changedProjection K g) z :=
  Prestable.iteratedPullbackIso_snd _ _ _

@[reassoc] theorem changedFibreIso_total : (changedFibreIso K L g z).hom ≫
    pullback.fst (projection K) (z ≫ g) =
      pullback.fst (changedProjection K g) z ≫ pullback.fst (projection K) g :=
  Prestable.iteratedPullbackIso_fst _ _ _

def changedFibreMark (j : Fin 4) : Spec (CommRingCat.of L) ⟶
    pullback (changedProjection K g) z :=
  pullback.lift (z ≫ changedMark K g j) (𝟙 _) (by
    rw [Category.assoc, changedMark_ground, Category.comp_id, Category.id_comp])

@[reassoc] theorem changedFibreIso_mark (j : Fin 4) :
    changedFibreMark K L g z j ≫ (changedFibreIso K L g z).hom =
      fibreMark K L (z ≫ g) j := by
  apply pullback.hom_ext
  · rw [Category.assoc, changedFibreIso_total]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.lift _ _ _ ≫ pullback.fst _ _
    rw [pullback.lift_fst_assoc, Category.assoc, changedMark_total,
      pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, changedFibreIso_ground]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
    rw [pullback.lift_snd, pullback.lift_snd]

end WP.Geometry.GlobalStability
