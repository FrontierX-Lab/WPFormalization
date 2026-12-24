import Papers.WP.Proof.Geometry.ActualFourMarkedFieldStability
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Set
namespace WP.Geometry.ComponentStability
open Prestable

/-- The actual induced fibre marks of an arbitrary pointed prestable family. -/
def fibreMarks {S : Scheme.{0}} {n : ℕ} (F : PointedPrestableFamily S 0 n)
    (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S) :
    Fin n → (Spec (CommRingCat.of L) ⟶ pullback F.projection y) :=
  fun i => pullback.lift (y ≫ F.marks i) (𝟙 _) (by
    rw [Category.assoc, F.section_eq, Category.comp_id, Category.id_comp])

/-- Standard rational-component combinatorial stability on every genuine field fibre.
The prestable object fixes the schemes, original sections and normal geometric conditions. -/
def GeometricComponentStable {S : Scheme.{0}} {n : ℕ} (F : PointedPrestableFamily S 0 n) : Prop :=
  ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ S),
    RationalComponentStable (pullback.snd F.projection y) (fibreMarks F L y)

structure PointedRationalStableFamily (S : Scheme.{0}) (n : ℕ) where
  prestable : PointedPrestableFamily S 0 n
  componentStable : GeometricComponentStable prestable

variable (K : Type) [Field K] {T : Scheme.{0}}
    (f : T ⟶ ProjectiveMarkedSmoothing.OpenBase K)
    (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ T)

def actualFibreMarks : Fin 4 → (Spec (CommRingCat.of L) ⟶
    pullback (familyProjection K f) y) :=
  fun i => pullback.lift (y ≫ familyMark K f i) (𝟙 _) (by
    rw [Category.assoc, familyMark_section, Category.comp_id, Category.id_comp])

/-- The whole tuple is literally the fibre marks of the frozen SAME prestable object. -/
theorem actualFibreMarks_eq : actualFibreMarks K f L y =
    fibreMarks (actualPointedPrestableFamily K f) L y := rfl

@[reassoc] theorem actualFibreMarks_ground (i : Fin 4) :
    actualFibreMarks K f L y i ≫ pullback.snd (familyProjection K f) y = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The whole original labelled section commutes with the genuine Cartesian fibre iso. -/
@[reassoc] theorem actualFibreMarks_original (i : Fin 4) :
    actualFibreMarks K f L y i ≫ (geometricFibreIso K f L y).hom =
      GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y) i := by
  apply pullback.hom_ext
  · change (actualFibreMarks K f L y i ≫ (geometricFibreIso K f L y).hom) ≫
      GeneralFieldFibre.toTotal K L (inducedFieldMap K f L y) =
        GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y) i ≫
          GeneralFieldFibre.toTotal K L (inducedFieldMap K f L y)
    rw [Category.assoc, geometricFibreIso_total]
    change (actualFibreMarks K f L y i ≫ pullback.fst (familyProjection K f) y) ≫
      familyToOriginal K f ≫ ProjectiveMarkedSmoothing.toTotal K = _
    rw [show actualFibreMarks K f L y i ≫ pullback.fst (familyProjection K f) y =
      y ≫ familyMark K f i from pullback.lift_fst _ _ _]
    rw [Category.assoc, familyMark_toOriginal_assoc, ProjectiveMarkedSmoothing.mark_fst,
      GeneralMarkedFibre.fieldMark_total, inducedFieldPoint, Category.assoc]
    simp only [Category.assoc]
  · change (actualFibreMarks K f L y i ≫ (geometricFibreIso K f L y).hom) ≫
      GeneralFieldFibre.structureMorphism K L (inducedFieldMap K f L y) = _
    rw [Category.assoc, geometricFibreIso_ground, actualFibreMarks_ground]
    exact (GeneralMarkedFibre.fieldMark_ground K L (inducedFieldMap K f L y) i).symm

/-- The normal noncollision condition is derived INSIDE the original D(T-1), not added. -/
theorem inducedFieldMap_ne_one :
    GeneralFieldFibre.scalarValue K L (inducedFieldMap K f L y) ≠ 1 := by
  have hpre : GeneralFieldFibre.fieldPoint K L (inducedFieldMap K f L y) ⁻¹ᵁ
      ProjectiveMarkedSmoothing.baseOpen K = ⊤ := by
    rw [inducedFieldPoint, Scheme.Hom.comp_preimage]
    change (y ≫ f) ⁻¹ᵁ ((ProjectiveMarkedSmoothing.baseOpen K).ι ⁻¹ᵁ
      ProjectiveMarkedSmoothing.baseOpen K) = ⊤
    rw [Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
  intro h1
  have hx : groundPoint L ∈ GeneralFieldFibre.fieldPoint K L (inducedFieldMap K f L y) ⁻¹ᵁ
      ProjectiveMarkedSmoothing.baseOpen K := by rw [hpre]; trivial
  change groundPoint L ∈ Spec.map (CommRingCat.ofHom (inducedFieldMap K f L y)) ⁻¹ᵁ
    PrimeSpectrum.basicOpen (X - 1 : Polynomial K) at hx
  erw [SpecMap_preimage_basicOpen] at hx
  change inducedFieldMap K f L y X = 1 at h1
  change groundPoint L ∈
    PrimeSpectrum.basicOpen (inducedFieldMap K f L y (X - 1)) at hx
  simp only [map_sub, map_one, h1, sub_self, PrimeSpectrum.basicOpen_zero,
    TopologicalSpace.Opens.mem_bot] at hx

/-- The ENTIRE normalization special subsets and all component branches are transported. -/
theorem geometricFibre_specialSet (Z : Set
    (GeneralFieldFibre.Fibre K L (inducedFieldMap K f L y)))
    (j : ProjectiveNodeComponents.projectiveLine L ⟶ pullback (familyProjection K f) y) :
    componentSpecialSet (GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y)) Z
      (j ≫ (geometricFibreIso K f L y).hom) =
      componentSpecialSet (actualFibreMarks K f L y)
        ((geometricFibreIso K f L y).hom ⁻¹' Z) j :=
  componentSpecialSet_transport L (geometricFibreIso K f L y)
    (actualFibreMarks K f L y) (GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y))
      (actualFibreMarks_original K f L y) Z j

theorem actualFibre_componentStable : RationalComponentStable
    (pullback.snd (familyProjection K f) y) (actualFibreMarks K f L y) := by
  have hground : (geometricFibreIso K f L y).inv ≫
      pullback.snd (familyProjection K f) y =
        GeneralFieldFibre.structureMorphism K L (inducedFieldMap K f L y) := by
    rw [Iso.inv_comp_eq]
    exact (geometricFibreIso_ground K f L y).symm
  have hmarks (i : Fin 4) :
      GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y) i ≫
        (geometricFibreIso K f L y).inv = actualFibreMarks K f L y i := by
    rw [← actualFibreMarks_original K f L y i, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  exact rationalComponentStable_transport L (geometricFibreIso K f L y).symm
    (GeneralMarkedFibre.fieldMark K L (inducedFieldMap K f L y))
    (actualFibreMarks K f L y) hmarks
    (GeneralFieldFibre.structureMorphism K L (inducedFieldMap K f L y)) _ hground
    (field_componentStable L K (inducedFieldMap K f L y) (inducedFieldMap_ne_one K f L y))

/-- Every field fibre is stable on the SAME family; no external component cover or points. -/
theorem actualPointedPrestableFamily_componentStable :
    GeometricComponentStable (actualPointedPrestableFamily K f) := by
  intro E _ z
  exact actualFibre_componentStable K f E z

def actualPointedStableFamily : PointedRationalStableFamily T 4 where
  prestable := actualPointedPrestableFamily K f
  componentStable := actualPointedPrestableFamily_componentStable K f

/-- Whole prestable data, including every original mark/base-change triangle, are unchanged. -/
theorem actualPointedStableFamily_prestable : (actualPointedStableFamily K f).prestable =
    actualPointedPrestableFamily K f := rfl

theorem actualPointedStableFamily_marks : (actualPointedStableFamily K f).prestable.marks =
    familyMark K f := rfl

end WP.Geometry.ComponentStability
