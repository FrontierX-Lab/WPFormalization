import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedContractionTensorSections
import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedContractionTensorH1
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Cohomology of the literal contraction over an arbitrary flat affine node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u w : B)
local instance actualExpandedAffineCohomologyRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- Isomorphic original node charts induce isomorphic actual expansions. -/
def expandedEtaleChart_iso {A Z : Scheme.{0}}
    (e : A ⟶ Spec (CommRingCat.of (OriginalRing u w)))
    (d : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) (i : A ≅ Z) (h : i.hom ≫ d = e) :
    expandedEtaleChart u w e ≅ expandedEtaleChart u w d := by
  have hi : i.inv ≫ e = d := by rw [← h, Iso.inv_hom_id_assoc]
  refine ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i.hom) ?_,
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i.inv) ?_, ?_, ?_⟩
  · rw [Category.assoc, h, pullback.condition]
  · rw [Category.assoc, hi, pullback.condition]
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp

@[reassoc]
theorem expandedEtaleChart_iso_toOriginal {A Z : Scheme.{0}}
    (e : A ⟶ Spec (CommRingCat.of (OriginalRing u w)))
    (d : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) (i : A ≅ Z) (h : i.hom ≫ d = e) :
    (expandedEtaleChart_iso u w e d i h).hom ≫ expandedEtaleChart_toOriginal u w d =
      expandedEtaleChart_toOriginal u w e ≫ i.hom := by
  apply pullback.lift_snd

/-- On a flat affine node chart the actual contraction induces an
isomorphism on global functions and the source has zero native H¹. -/
theorem expandedEtaleChart_affineFlatContraction_cohomology {Z : Scheme.{0}} [IsAffine Z]
    (e : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Flat e] :
    IsIso (expandedEtaleChart_toOriginal u w e).appTop ∧
      (letI := structureHasExt (expandedEtaleChart u w e)
       Subsingleton ((structureAb (expandedEtaleChart u w e)).H 1)) := by
  let T := Γ(Z, ⊤)
  let i : Spec T ≅ Z := Z.isoSpec.symm
  obtain ⟨a, ha⟩ := Spec.map_surjective (i.hom ≫ e)
  let : Algebra (OriginalRing u w) T := a.hom.toAlgebra
  have hFlat : Flat (Spec.map a) := ha.symm ▸ inferInstanceAs (Flat (i.hom ≫ e))
  let : Module.Flat (OriginalRing u w) T := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hFlat
  let j := expandedEtaleChart_iso u w (Spec.map a) e i ha.symm
  have hj := expandedEtaleChart_iso_toOriginal u w (Spec.map a) e i ha.symm
  let : IsIso (expandedEtaleChart_toOriginal u w (Spec.map a)).appTop :=
    expandedContractionTensor_appTop_isIso u w T
  constructor
  · have hn := congrArg Scheme.Hom.appTop hj
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hn
    have : IsIso ((expandedEtaleChart_toOriginal u w e).appTop ≫ j.hom.appTop) :=
      hn.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ j.hom.appTop
  · let := structureHasExt (expandedEtaleChart u w e)
    let := structureHasExt (expandedEtaleChart u w (Spec.map a))
    exact (nativeStructureCohomologyAddIso j 1).toEquiv.subsingleton_congr.mpr
      (expandedContractionTensor_structureH1_subsingleton u w T)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
