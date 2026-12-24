import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Exact coefficient evaluation on each genuine point of a finite
reduced scheme detects the original global section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A section on the original finite reduced scheme is detected by
its original field-valued evaluations at all actual rational points. -/
theorem actualFiniteReducedScheme_section_ext
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {a b : Γ(X, ⊤)}
    (h : ∀ x : X,
      evaluation (finiteReducedScheme_rationalPoint q x) a =
        evaluation (finiteReducedScheme_rationalPoint q x) b) : a = b := by
  obtain ⟨e⟩ := finiteReducedScheme_rationalPoints_isColimit q
  apply sectionMorphism_injective q
  apply e.hom_ext
  intro i
  let v := finiteReducedScheme_rationalPoint q i.as
  change v ≫ sectionMorphism q a = v ≫ sectionMorphism q b
  have hv : v.appTop a = v.appTop b :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).injective
      (h i.as)
  rw [sectionMorphism_comp, sectionMorphism_comp, hv]

/-- Every actual finite reduced scheme over its algebraically closed
field is affine, by its finite coproduct of the original points. -/
theorem actualFiniteReducedScheme_isAffine
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] : IsAffine X := by
  obtain ⟨e⟩ := finiteReducedScheme_rationalPoints_isColimit q
  let P (_ : X) := Spec (CommRingCat.of K)
  let i := e.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor P))
  exact IsAffine.of_isIso (show X ⟶ ∐ P from i.hom)

/-- The original coefficients on every open of the actual finite
reduced scheme are detected by its actual rational point evaluations. -/
theorem actualFiniteReducedScheme_openSection_ext
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (U : X.Opens)
    {a b : Γ(X, U)}
    (h : let _ : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
      ∀ x : U.toScheme, evaluation (finiteReducedScheme_rationalPoint (U.ι ≫ q) x)
        (U.topIso.inv a) = evaluation (finiteReducedScheme_rationalPoint (U.ι ≫ q) x)
        (U.topIso.inv b)) : a = b := by
  let _ : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  exact actualFiniteReducedScheme_section_ext (U.ι ≫ q) h

end WP.AlgebraicGeometry.MarkedCurves
