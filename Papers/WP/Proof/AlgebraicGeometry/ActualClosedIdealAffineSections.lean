import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleScalarComparison

/-! The literal affine sections of the actual closed ideal are the
defining ring ideal, with the original restriction of coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {Y X : Scheme.{0}} (δ : Y ⟶ X) [QuasiCompact δ]

private theorem sectionIdeal_eq (U : X.affineOpens) :
    LinearMap.ker ((sections U.val).map (evaluation δ)).hom =
      (δ.ker.ideal U : Submodule Γ(X, U.val) Γ(X, U.val)) := by
  ext a
  rw [LinearMap.mem_ker, Scheme.Hom.ker_apply, RingHom.mem_ker]
  rfl

/-- Computing the affine sections of the genuine kernel sheaf gives the
literal defining ideal of the original closed morphism. -/
def actualClosedIdealAffineSectionsEquiv (U : X.affineOpens) :
    Γ(ideal δ, U.val) ≃ₗ[Γ(X, U.val)] δ.ker.ideal U :=
  (idealSectionsIso δ U.val).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofEq _ _ (sectionIdeal_eq δ U)

/-- Under the original comparison, the coefficient of an ideal section
is its image under the actual ideal inclusion. -/
theorem actualClosedIdealAffineSectionsEquiv_coe (U : X.affineOpens)
    (a : Γ(ideal δ, U.val)) :
    (actualClosedIdealAffineSectionsEquiv δ U a : Γ(X, U.val)) = (inclusion δ).app U.val a := by
  let E := idealSectionsIso δ U.val
  have h := ConcreteCategory.congr_hom (idealSectionsIso_inv_inclusion δ U.val) (E.hom a)
  change (inclusion δ).app U.val (E.inv (E.hom a)) = (E.hom a).val at h
  have h₀ : E.inv (E.hom a) = a := Iso.hom_inv_id_apply E a
  rw [h₀] at h
  exact h.symm

/-- The actual affine ideal section comparison preserves original
section restriction on coefficients. -/
theorem actualClosedIdealAffineSectionsEquiv_restrict {U V : X.affineOpens}
    (h : V.val ≤ U.val) (a : Γ(ideal δ, U.val)) :
    (actualClosedIdealAffineSectionsEquiv δ V (openModuleRestriction (ideal δ) h a) :
      Γ(X, V.val)) = openCoefficientRestriction h (actualClosedIdealAffineSectionsEquiv δ U a) := by
  rw [actualClosedIdealAffineSectionsEquiv_coe, actualClosedIdealAffineSectionsEquiv_coe]
  exact PresheafOfModules.naturality_apply (inclusion δ).val (homOfLE h).op a

end WP.AlgebraicGeometry.MarkedCurves
