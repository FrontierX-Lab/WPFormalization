import Papers.WP.Proof.Geometry.Node.GeneralFibreSmoothChartOpens
import Papers.WP.Proof.Geometry.Node.ProjectiveMarksSmooth
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroMarkedPoints

/-! Field points of the original restricted marked family and its literal
fibres. Original full sections and restricted marks are defined independently. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralMarkedFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveMarkedSmoothing WP.Geometry.ProjectiveZeroMarkedPoints
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

def fieldMark (i : Fin 4) : Spec (CommRingCat.of L) ⟶ GeneralFieldFibre.Fibre K L ρ :=
  pullback.lift (GeneralFieldFibre.fieldPoint K L ρ ≫ ProjectiveSmoothingSections.fourSections K i)
    (𝟙 _) (by rw [Category.assoc, ProjectiveSmoothingSections.fourSections_base,
      Category.comp_id, Category.id_comp])

@[reassoc] theorem fieldMark_total (i : Fin 4) : fieldMark K L ρ i ≫ GeneralFieldFibre.toTotal K L ρ =
    GeneralFieldFibre.fieldPoint K L ρ ≫ ProjectiveSmoothingSections.fourSections K i :=
  pullback.lift_fst _ _ _
@[reassoc] theorem fieldMark_ground (i : Fin 4) : fieldMark K L ρ i ≫
    GeneralFieldFibre.structureMorphism K L ρ = 𝟙 _ := pullback.lift_snd _ _ _
@[reassoc] theorem fieldMark_K (i : Fin 4) : fieldMark K L ρ i ≫ GeneralFieldFibre.toTotal K L ρ ≫
    ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, fieldMark_ground_assoc]

theorem fieldPoint_preimage_openBase (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ ProjectiveMarkedSmoothing.baseOpen K = ⊤ := by
  change Spec.map (CommRingCat.ofHom ρ) ⁻¹ᵁ PrimeSpectrum.basicOpen (X - 1 : Polynomial K) = _
  erw [SpecMap_preimage_basicOpen]
  apply NonzeroProjectiveLine.basicOpen_of_unit
  rw [map_sub, map_one]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)

def openPoint (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    Spec (CommRingCat.of L) ⟶ ProjectiveMarkedSmoothing.OpenBase K :=
  IsOpenImmersion.lift (ProjectiveMarkedSmoothing.baseEmbedding K)
    (GeneralFieldFibre.fieldPoint K L ρ) (by
      rintro z ⟨x, rfl⟩
      change GeneralFieldFibre.fieldPoint K L ρ x ∈ (ProjectiveMarkedSmoothing.baseOpen K).ι.opensRange
      rw [Scheme.Opens.opensRange_ι]
      change x ∈ GeneralFieldFibre.fieldPoint K L ρ ⁻¹ᵁ ProjectiveMarkedSmoothing.baseOpen K
      rw [fieldPoint_preimage_openBase K L ρ hc]
      trivial)

@[reassoc] theorem openPoint_embedding (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    openPoint K L ρ hc ≫ ProjectiveMarkedSmoothing.baseEmbedding K =
      GeneralFieldFibre.fieldPoint K L ρ := IsOpenImmersion.lift_fac _ _ _

abbrev RestrictedFibre (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :=
  pullback (ProjectiveMarkedSmoothing.structureMorphism K) (openPoint K L ρ hc)
def restrictedToTotal (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    RestrictedFibre K L ρ hc ⟶ ProjectiveSmoothing.totalScheme K :=
  pullback.fst _ _ ≫ ProjectiveMarkedSmoothing.toTotal K
def restrictedStructure (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    RestrictedFibre K L ρ hc ⟶ Spec (CommRingCat.of L) := pullback.snd _ _

theorem restricted_isPullback (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    IsPullback (restrictedToTotal K L ρ hc) (restrictedStructure K L ρ hc)
      (ProjectiveSmoothing.structureMorphism K) (GeneralFieldFibre.fieldPoint K L ρ) := by
  have h := ((IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K)
    (openPoint K L ρ hc)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K)
        (ProjectiveMarkedSmoothing.baseEmbedding K)).flip).flip
  change IsPullback (restrictedToTotal K L ρ hc) (restrictedStructure K L ρ hc)
    (ProjectiveSmoothing.structureMorphism K)
      (openPoint K L ρ hc ≫ ProjectiveMarkedSmoothing.baseEmbedding K) at h
  rw [openPoint_embedding] at h
  exact h

def restrictedFibreIso (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    RestrictedFibre K L ρ hc ≅ GeneralFieldFibre.Fibre K L ρ :=
  (restricted_isPullback K L ρ hc).isoPullback

@[reassoc] theorem restrictedFibreIso_total (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    (restrictedFibreIso K L ρ hc).hom ≫ GeneralFieldFibre.toTotal K L ρ =
      restrictedToTotal K L ρ hc := (restricted_isPullback K L ρ hc).isoPullback_hom_fst
@[reassoc] theorem restrictedFibreIso_ground (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    (restrictedFibreIso K L ρ hc).hom ≫ GeneralFieldFibre.structureMorphism K L ρ =
      restrictedStructure K L ρ hc := (restricted_isPullback K L ρ hc).isoPullback_hom_snd

def restrictedMark (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (i : Fin 4) :
    Spec (CommRingCat.of L) ⟶ RestrictedFibre K L ρ hc :=
  pullback.lift (openPoint K L ρ hc ≫ ProjectiveMarkedSmoothing.mark K i) (𝟙 _) (by
    rw [Category.assoc, ProjectiveMarkedSmoothing.mark_snd, Category.comp_id, Category.id_comp])

@[reassoc] theorem restrictedMark_fst (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (i : Fin 4) :
    restrictedMark K L ρ hc i ≫ pullback.fst (ProjectiveMarkedSmoothing.structureMorphism K)
      (openPoint K L ρ hc) = openPoint K L ρ hc ≫ ProjectiveMarkedSmoothing.mark K i :=
  pullback.lift_fst _ _ _
@[reassoc] theorem restrictedMark_ground (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (i : Fin 4) :
    restrictedMark K L ρ hc i ≫ restrictedStructure K L ρ hc = 𝟙 _ := pullback.lift_snd _ _ _

@[reassoc] theorem restrictedMark_fieldMark (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (i : Fin 4) : restrictedMark K L ρ hc i ≫ (restrictedFibreIso K L ρ hc).hom = fieldMark K L ρ i := by
  apply pullback.hom_ext
  · change _ ≫ GeneralFieldFibre.toTotal K L ρ = _ ≫ GeneralFieldFibre.toTotal K L ρ
    rw [Category.assoc, restrictedFibreIso_total, fieldMark_total]
    change restrictedMark K L ρ hc i ≫ pullback.fst
      (ProjectiveMarkedSmoothing.structureMorphism K) (openPoint K L ρ hc) ≫
        ProjectiveMarkedSmoothing.toTotal K = _
    rw [restrictedMark_fst_assoc, ProjectiveMarkedSmoothing.mark_fst,
      ← Category.assoc, openPoint_embedding]
  · change _ ≫ GeneralFieldFibre.structureMorphism K L ρ =
      _ ≫ GeneralFieldFibre.structureMorphism K L ρ
    rw [Category.assoc, restrictedFibreIso_ground, restrictedMark_ground, fieldMark_ground]

def toMarkedFamily (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    GeneralFieldFibre.Fibre K L ρ ⟶ ProjectiveMarkedSmoothing.Family K :=
  (restrictedFibreIso K L ρ hc).inv ≫ pullback.fst _ _

@[reassoc] theorem fieldMark_toMarkedFamily (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (i : Fin 4) : fieldMark K L ρ i ≫ toMarkedFamily K L ρ hc =
      openPoint K L ρ hc ≫ ProjectiveMarkedSmoothing.mark K i := by
  rw [← restrictedMark_fieldMark K L ρ hc i, toMarkedFamily, Category.assoc,
    Iso.hom_inv_id_assoc, restrictedMark_fst]

end WP.Geometry.GeneralMarkedFibre
