import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeFinite

/-! A flat scheme locally of finite type over a valuation ring is locally finitely presented. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] {X : Scheme.{0}}

theorem valuation_lfp (p : X ⟶ Spec (CommRingCat.of R)) [Flat p] [LocallyOfFiniteType p] :
    LocallyOfFinitePresentation p := by
  apply (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFinitePresentation)
    X.affineCover).mpr
  intro i
  let q := X.affineCover.f i ≫ p
  let a := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  have hf : (q.appTop).hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType q)
  let f := (q.appTop).hom.comp a.hom
  let _ := f.toAlgebra
  let : Module.Flat R Γ(X.affineCover.X i, ⊤) :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso a))
      q.flat_appTop
  let : Algebra.FiniteType R Γ(X.affineCover.X i, ⊤) :=
    hf.comp (.of_surjective _ (ConcreteCategory.bijective_of_isIso a).surjective)
  have h : f.FinitePresentation := valuation_finite_presentation R _
  exact (RingHom.finitePresentation_respectsIso.cancel_left_isIso a q.appTop).mp h

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
