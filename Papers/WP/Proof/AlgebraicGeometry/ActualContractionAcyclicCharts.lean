import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedEtaleContractionAffineCohomology

/-! Acyclicity on the actual flat affine charts of the contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualContractionAcyclicRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- This true chart has unchanged sections and trivial native H¹ after
pullback to any flat affine morphism into its original chart scheme. -/
def ActualContractionAcyclicChart {E X A : Scheme.{0}} (c : E ⟶ X) (a : A ⟶ X) : Prop :=
  ∀ {Z : Scheme.{0}} [IsAffine Z] (i : Z ⟶ A) [Flat i],
    IsIso (pullback.snd c (i ≫ a)).appTop ∧
      (letI := structureHasExt (pullback c (i ≫ a))
       Subsingleton ((structureAb (pullback c (i ≫ a))).H 1))

private theorem contractionCohomology_of_cartesian {E X A Q : Scheme.{0}}
    {c : E ⟶ X} {a : A ⟶ X} {j : Q ⟶ E} {k : Q ⟶ A} (H : IsPullback j k c a)
    (h₀ : IsIso k.appTop) (h₁ : letI := structureHasExt Q; Subsingleton ((structureAb Q).H 1)) :
    IsIso (pullback.snd c a).appTop ∧
      (letI := structureHasExt (pullback c a); Subsingleton ((structureAb (pullback c a)).H 1)) := by
  let J := H.isoPullback
  constructor
  · have h := congrArg Scheme.Hom.appTop H.isoPullback_hom_snd
    rw [Scheme.Hom.comp_appTop] at h
    have : IsIso ((pullback.snd c a).appTop ≫ J.hom.appTop) := h.symm ▸ h₀
    exact IsIso.of_isIso_comp_right _ J.hom.appTop
  · exact (nativeStructureCohomologyAddIso J 1).toEquiv.subsingleton_congr.mpr h₁

/-- The unchanged original contraction chart is universally acyclic on its
actual flat affine refinements. -/
theorem actualContractionAcyclicChart_of_iso {E X A : Scheme.{0}}
    {c : E ⟶ X} {a : A ⟶ X} (h : IsIso (pullback.snd c a)) : ActualContractionAcyclicChart c a := by
  intro Z _ i _
  let k := pullback.snd c a
  let : IsIso k := h
  let j := pullback.snd k i
  let : IsIso j := inferInstance
  let hCart := (IsPullback.of_hasPullback k i).paste_horiz (IsPullback.of_hasPullback c a)
  apply contractionCohomology_of_cartesian hCart inferInstance
  let := structureHasExt (pullback k i)
  let F := structureAb (pullback k i)
  let a := Injective.ι F
  let p := cokernel.π a
  let w := cokernel.condition a
  let H : (ShortComplex.mk a p w).ShortExact := { exact := ShortComplex.exact_cokernel a }
  let : IsAffine (pullback k i) := IsAffine.of_isIso j
  apply subsingleton_H1_of_global_surjective _ H
  have hSurj := affineChart_surjective (pullback k i).isoSpec.inv a p w H
  have ht : (pullback k i).isoSpec.inv ''ᵁ ⊤ = ⊤ :=
    (Scheme.Hom.image_top_eq_opensRange _).trans (Scheme.Hom.opensRange_of_isIso _)
  rwa [ht] at hSurj

/-- The true étale nodal expansion remains acyclic after every actual flat
refinement of its original affine chart. -/
theorem actualContractionAcyclicChart_of_flatNode {B : Type} [CommRing B]
    {E X A : Scheme.{0}} {c : E ⟶ X} {a : A ⟶ X}
    (u w : B) (e : A ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Flat e]
    (j : expandedEtaleChart u w e ⟶ E)
    (H : IsPullback j (expandedEtaleChart_toOriginal u w e) c a) : ActualContractionAcyclicChart c a := by
  intro Z _ i _
  have hC := (IsPullback.of_hasPullback (contraction u w) (i ≫ e)).of_right'
    (IsPullback.of_hasPullback (contraction u w) e)
  have h := expandedEtaleChart_affineFlatContraction_cohomology u w (i ≫ e)
  exact contractionCohomology_of_cartesian (hC.paste_horiz H) h.1 h.2

end WP.AlgebraicGeometry.MarkedCurves
