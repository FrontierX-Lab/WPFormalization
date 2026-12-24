import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoproductRelativeNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFiniteTypeSchemeNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClosedTarget
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! The actual normalization in the original generic component points
is the finite disjoint union of the original component normalizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

private abbrev componentIdeal (Z : IrreducibleComponent X) :=
  vanishingIdeal (⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩ : Closeds X)

/-- The actual reduced closed scheme of an original irreducible component. -/
abbrev actualReducedCurveComponent (Z : IrreducibleComponent X) : Scheme.{0} :=
  (componentIdeal Z).subscheme

/-- The actual closed immersion from the original reduced component. -/
abbrev actualReducedCurveComponentι (Z : IrreducibleComponent X) :
    actualReducedCurveComponent Z ⟶ X :=
  (componentIdeal Z).subschemeι

private theorem actualReducedCurveComponent_range (Z : IrreducibleComponent X) :
    Set.range (actualReducedCurveComponentι Z) = Z.val := by
  rw [actualReducedCurveComponentι, range_subschemeι]
  rfl

private instance componentReduced (Z : IrreducibleComponent X) :
    IsReduced (actualReducedCurveComponent Z) :=
  vanishingIdeal_subscheme_isReduced _

private instance componentIntegral (Z : IrreducibleComponent X) :
    IsIntegral (actualReducedCurveComponent Z) :=
  actualReducedClosedComponent_isIntegral (actualReducedCurveComponentι Z)
    ((actualReducedCurveComponent_range Z).symm ▸ Z.property)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)

private abbrev points (j : Fin (n + 1)) :=
  Spec (actualReducedCurveComponent (e j)).functionField

private abbrev pointMap (j : Fin (n + 1)) : points e j ⟶ X :=
  actualIntegralSchemeGenericPoint (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)

/-- The literal map from the disjoint union of actual generic field
points of every original component to the original scheme. -/
abbrev actualReducedCurveComponentGenericMap : (∐ points e) ⟶ X :=
  Sigma.desc (pointMap e)

private instance genericSource_finite : Finite ↥(∐ points e) := by
  let (j : Fin (n + 1)) : Subsingleton ↥(points e j) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr
      (Field.toIsField (actualReducedCurveComponent (e j)).functionField)
  exact (sigmaMk (points e)).finite_iff.mp inferInstance

private instance genericMap_quasiCompact : QuasiCompact (actualReducedCurveComponentGenericMap e) :=
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

private instance genericSource_quasiSeparatedSpace : QuasiSeparatedSpace ↥(∐ points e) :=
  ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩

/-- The disjoint union of the actual original component normalizations. -/
abbrev actualReducedCurveComponentNormalization : Scheme.{0} :=
  ∐ fun j ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

/-- The literal composite of each original normalized component map with
its original closed component map, assembled over the original curve. -/
abbrev actualReducedCurveComponentNormalizationMap :
    actualReducedCurveComponentNormalization e ⟶ X :=
  Sigma.desc fun j ↦ actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)

set_option maxHeartbeats 1200000 in
-- The morphism remains finite after the actual finite disjoint union.
/-- The actual disjoint union of original component normalizations is
finite over the original reduced curve. -/
theorem actualReducedCurveComponentNormalizationMap_finite
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    IsFinite (actualReducedCurveComponentNormalizationMap e) := by
  apply actualFiniteSchemeCoproductMap_isFinite
  intro j
  let A := actualReducedCurveComponent (e j)
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap A
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ p)
  exact inferInstanceAs (IsFinite (ν ≫ i))

/-- The finite original normalized components cover the original scheme. -/
theorem actualReducedCurveComponentNormalizationMap_surjective
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    Surjective (actualReducedCurveComponentNormalizationMap e) := by
  constructor
  intro x
  have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨S, hS, hxS⟩ := hx
  obtain ⟨j, hj⟩ := e.surjective ⟨S, hS⟩
  let C := fun j ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective (i ≫ p)
  have hxI : x ∈ Set.range i := by
    rw [actualReducedCurveComponent_range, hj]
    exact hxS
  obtain ⟨y, hy⟩ := hxI
  obtain ⟨z, hz⟩ := ν.surjective y
  refine ⟨Sigma.ι C j z, ?_⟩
  change (Sigma.ι C j ≫ actualReducedCurveComponentNormalizationMap e) z = x
  rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc]
  change i (ν z) = x
  rw [hz]
  exact hy

private def schemeCoproductIso {ι : Type} (D E : ι → Scheme.{0}) (u : ∀ i, D i ≅ E i) :
    (∐ D) ≅ (∐ E) where
  hom := Sigma.desc (fun i ↦ (u i).hom ≫ Sigma.ι E i)
  inv := Sigma.desc (fun i ↦ (u i).inv ≫ Sigma.ι D i)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    simp
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    simp

private abbrev componentModelIso (j : Fin (n + 1)) :
    actualIntegralSchemeNormalization (actualReducedCurveComponent (e j)) ≅
      (pointMap e j).normalization :=
  actualNormalizationClosedTargetIso
    (actualIntegralSchemeGenericPoint (actualReducedCurveComponent (e j)))
    (actualReducedCurveComponentι (e j))

private theorem componentModelIso_inv_over (j : Fin (n + 1)) :
    (componentModelIso e j).inv ≫
      (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j)) = (pointMap e j).fromNormalization := by
  calc
    _ = (componentModelIso e j).inv ≫ (componentModelIso e j).hom ≫
          (pointMap e j).fromNormalization :=
        congrArg ((componentModelIso e j).inv ≫ ·)
          (actualNormalizationClosedTargetIso_over
            (actualIntegralSchemeGenericPoint (actualReducedCurveComponent (e j)))
            (actualReducedCurveComponentι (e j))).symm
    _ = _ := Iso.inv_hom_id_assoc _ _

private theorem componentRelativeNormalization_finite
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (j : Fin (n + 1)) : IsFinite (pointMap e j).fromNormalization := by
  let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let i := actualReducedCurveComponentι (e j)
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ p)
  rw [← componentModelIso_inv_over e j]
  exact inferInstanceAs (IsFinite ((componentModelIso e j).inv ≫ ν ≫ i))

set_option maxHeartbeats 1150000 in
-- The map used to normalize is the actual disjoint union of the original generic field points.
/-- The relative normalization in the original generic points of every
actual reduced component is the coproduct of the actual finite
normalizations of those original components. -/
def actualReducedCurveNormalization_componentCoproductIso
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    (actualReducedCurveComponentGenericMap e).normalization ≅
      actualReducedCurveComponentNormalization e :=
  actualFiniteCoproductRelativeNormalizationIso (points e) (pointMap e)
      (componentRelativeNormalization_finite e p) ≪≫
    schemeCoproductIso _ _ (fun j ↦ (componentModelIso e j).symm)

set_option maxHeartbeats 3000000 in
-- The normalized coproduct retains the original normalized component morphisms to the curve.
/-- The actual component normalization comparison is over the exact
original curve with its original normalized projection. -/
theorem actualReducedCurveNormalization_componentCoproductIso_over
    {K : Type} [Field K] [CharZero K] (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    (actualReducedCurveNormalization_componentCoproductIso e p).hom ≫
      actualReducedCurveComponentNormalizationMap e =
        (actualReducedCurveComponentGenericMap e).fromNormalization := by
  let Y := fun j ↦ (pointMap e j).normalization
  let V := fun j ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let E := schemeCoproductIso Y V (fun j ↦ (componentModelIso e j).symm)
  let w := actualReducedCurveComponentNormalizationMap e
  let r := Sigma.desc fun j ↦ (pointMap e j).fromNormalization
  have hE : E.hom ≫ w = r := by
    apply Sigma.hom_ext
    intro j
    have h₁ : Sigma.ι Y j ≫ E.hom = (componentModelIso e j).inv ≫ Sigma.ι V j :=
      Sigma.ι_comp_desc _ _
    have h₂ : Sigma.ι V j ≫ w =
        actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
          actualReducedCurveComponentι (e j) := Sigma.ι_comp_desc _ _
    have h₃ : Sigma.ι Y j ≫ r = (pointMap e j).fromNormalization := Sigma.ι_comp_desc _ _
    calc
      _ = (Sigma.ι Y j ≫ E.hom) ≫ w := (Category.assoc _ _ _).symm
      _ = (componentModelIso e j).inv ≫ Sigma.ι V j ≫ w :=
        (congrArg (· ≫ w) h₁).trans (Category.assoc _ _ _)
      _ = _ := by rw [h₂, h₃]; exact componentModelIso_inv_over e j
  let u := actualFiniteCoproductRelativeNormalizationIso (points e) (pointMap e)
    (componentRelativeNormalization_finite e p)
  change (u.hom ≫ E.hom) ≫ w = _
  rw [Category.assoc, hE]
  exact actualFiniteCoproductRelativeNormalizationIso_over _ _ _

end WP.AlgebraicGeometry.MarkedCurves
