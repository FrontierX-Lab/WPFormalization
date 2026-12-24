import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameCoefficients

/-! Actual affine sections of a framed line over a flat family are flat
over the original affine base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual unit frame on an open identifies its genuine section module
with the original ring of functions. -/
def actualFramedOpenSectionsEquiv {X : Scheme.{0}} {U : X.Opens} {M : X.Modules}
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U) :=
  ((SheafOfModules.evaluation (R := X.ringCatSheaf.over U) (op (Over.mk (𝟙 U)))).mapIso
    (actualOpenFrame_ofScheme e)).toLinearEquiv

/-- On an affine open where the original line has a unit frame, its
ground-module sections are flat over the actual affine base. -/
theorem actualGroundFramedAffineSections_flat
    {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R)) [Flat q]
    {U : X.Opens} (hU : IsAffineOpen U) {M : X.Modules}
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Module.Flat R (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) := by
  let A := Γ(X,U)
  let c := affineGroundConstants q U
  let : Algebra R A := c.hom.toAlgebra
  have h₀ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h₁ : (q.appLE ⊤ U (by simp)).hom.Flat :=
    q.flat_appLE (isAffineOpen_top _) hU (by simp)
  let : Module.Flat R A := h₀.comp h₁
  let E := actualFramedOpenSectionsEquiv e
  let E' : (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) ≃ₗ[R] A :=
    { __ := E.toAddEquiv, map_smul' := by
        intro r x
        have hx := affineGroundModuleSheafFunctor_smul q M U r x
        exact (congrArg E hx).trans (E.map_smul (c r) x) }
  exact Module.Flat.of_linearEquiv E'

end WP.AlgebraicGeometry.MarkedCurves
