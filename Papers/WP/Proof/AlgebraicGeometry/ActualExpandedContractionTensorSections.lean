import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedContractionTensorCharts
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting

/-! Global sections of an actual expanded flat affine contraction chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.ProjectiveH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)
private abbrev A := OriginalRing u v
private abbrev L := LeftChart v
private abbrev R := RightChart u
private abbrev O := LaurentPolynomial B

attribute [local instance] contractionCechChartRing contractionCechLeftAlgebra contractionCechRightAlgebra
  contractionCechOverlapAlgebra contractionCechLeftSMul contractionCechRightSMul contractionCechOverlapSMul
  contractionCechLeftModule contractionCechRightModule contractionCechOverlapModule

variable (T : Type) [CommRing T] [Algebra (A u v) T] [Module.Flat (A u v) T]
private abbrev t := Spec.map (CommRingCat.ofHom (algebraMap (A u v) T))
private abbrev E := expandedEtaleChart u v (t u v T)
private abbrev k := expandedEtaleChart_toOriginal u v (t u v T)
private abbrev jL := expandedContractionTensorLeft u v T
private abbrev jR := expandedContractionTensorRight u v T
private abbrev jO := expandedContractionTensorOverlap u v T

private abbrev leftRing := CommRingCat.of (T ⊗[A u v] L v)
private abbrev rightRing := CommRingCat.of (T ⊗[A u v] R u)
private abbrev overlapRing := CommRingCat.of (T ⊗[A u v] O (B := B))

private abbrev leftRead := (jL u v T).appTop ≫ (Scheme.ΓSpecIso (leftRing u v T)).hom
private abbrev rightRead := (jR u v T).appTop ≫ (Scheme.ΓSpecIso (rightRing u v T)).hom
private abbrev overlapRead := (jO u v T).appTop ≫ (Scheme.ΓSpecIso (overlapRing u v T)).hom

private abbrev pullCoefficients := (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ (k u v T).appTop

omit [Module.Flat (A u v) T] in
private theorem tensorSections_read_coefficient (s : T) :
    (leftRead u v T (pullCoefficients u v T s), rightRead u v T (pullCoefficients u v T s)) =
      contractionCechTensorUnit u v T s := by
  apply Prod.ext
  · have h : pullCoefficients u v T ≫ leftRead u v T =
        CommRingCat.ofHom (algebraMap T (leftRing u v T)) := by
      rw [Category.assoc, ← Category.assoc (k u v T).appTop, ← Scheme.Hom.comp_appTop,
        expandedContractionTensorLeft_toBase, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom h s
  · have h : pullCoefficients u v T ≫ rightRead u v T =
        CommRingCat.ofHom (algebraMap T (rightRing u v T)) := by
      rw [Category.assoc, ← Category.assoc (k u v T).appTop, ← Scheme.Hom.comp_appTop,
        expandedContractionTensorRight_toBase, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom h s

omit [Module.Flat (A u v) T] in
private theorem tensorSections_compatible (s : Γ(E u v T, ⊤)) :
    contractionCechTensorDifference u v T (leftRead u v T s, rightRead u v T s) = 0 := by
  have hL : leftRead u v T ≫ CommRingCat.ofHom (contractionCechLeftTensorRestriction u v T).toRingHom =
      overlapRead u v T := by
    rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.comp_appTop,
      expandedContractionTensorOverlap_left]
  have hR : rightRead u v T ≫ CommRingCat.ofHom (contractionCechRightTensorRestriction u v T).toRingHom =
      overlapRead u v T := by
    rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.comp_appTop,
      expandedContractionTensorOverlap_right]
  exact sub_eq_zero.mpr ((ConcreteCategory.congr_hom hL s).trans (ConcreteCategory.congr_hom hR s).symm)

private theorem affineImageSections_readTop {X : Scheme.{0}} {D : CommRingCat.{0}}
    (f : Spec D ⟶ X) [IsOpenImmersion f] :
    X.presheaf.map (homOfLE (show f.opensRange ≤ ⊤ from le_top)).op ≫ (affineImageSectionsIso f).hom =
      f.appTop ≫ (Scheme.ΓSpecIso D).hom := by
  dsimp only [affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, imageSections_inv, Scheme.Hom.map_appLE]
  congr 1

/-- Pullback along the actual tensor expansion contraction recovers
precisely its original affine ring of regular functions. -/
theorem expandedContractionTensor_appTop_isIso :
    IsIso (k u v T).appTop := by
  let F := pullCoefficients u v T
  have hC := contractionCechTensorUnit_exact u v T
  have h : Function.Bijective F := by
    constructor
    · intro a b hab
      apply hC.1
      rw [← tensorSections_read_coefficient, ← tensorSections_read_coefficient, hab]
    · intro s
      obtain ⟨a, ha⟩ := (hC.2 _).mp (tensorSections_compatible u v T s)
      refine ⟨a, ?_⟩
      have hpair := (tensorSections_read_coefficient u v T a).trans ha
      have hL := congrArg Prod.fst hpair
      have hR := congrArg Prod.snd hpair
      apply TopCat.Presheaf.IsSheaf.section_ext (E u v T).sheaf.property
      intro x _
      have hx : x ∈ (jL u v T).opensRange ⊔ (jR u v T).opensRange := by
        rw [expandedContractionTensorCharts_cover]
        trivial
      rcases hx with hx | hx
      · refine ⟨_, le_top, hx, (affineImageSectionsIso (jL u v T)).commRingCatIsoToRingEquiv.injective ?_⟩
        change ((E u v T).presheaf.map (homOfLE le_top).op ≫ (affineImageSectionsIso (jL u v T)).hom) (F a) =
          ((E u v T).presheaf.map (homOfLE le_top).op ≫ (affineImageSectionsIso (jL u v T)).hom) s
        rw [affineImageSections_readTop]
        exact hL
      · refine ⟨_, le_top, hx, (affineImageSectionsIso (jR u v T)).commRingCatIsoToRingEquiv.injective ?_⟩
        change ((E u v T).presheaf.map (homOfLE le_top).op ≫ (affineImageSectionsIso (jR u v T)).hom) (F a) =
          ((E u v T).presheaf.map (homOfLE le_top).op ≫ (affineImageSectionsIso (jR u v T)).hom) s
        rw [affineImageSections_readTop]
        exact hR
  let : IsIso F := (ConcreteCategory.isIso_iff_bijective F).mpr h
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of T)).inv _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
