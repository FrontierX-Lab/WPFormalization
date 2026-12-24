import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineAffineEvaluation

/-! The actual affine mark coefficient on a module section written as
a morphism from its true structure module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules}
  (q : X ⟶ Spec (CommRingCat.of R)) (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ q = 𝟙 _)
  (t₀ : unit X ⟶ M) [IsIso (actualMarkedLinePullSection s t₀)]

/-- The linear affine evaluation is the marked ratio of the unique actual
unit-source morphism corresponding to the given whole section. -/
theorem actualMarkedLineAffineEvaluation_ratio_inverse
    (x : ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)) :
    actualMarkedLineAffineEvaluation q s hs t₀ x =
      actualMarkedLineRatio t₀ s ((actualGlobalUnitSectionEquiv M).symm x) := by
  have h := actualMarkedLineAffineEvaluation_ratio q s hs t₀
    ((actualGlobalUnitSectionEquiv M).symm x)
  rwa [Equiv.apply_symm_apply] at h

end WP.AlgebraicGeometry.MarkedCurves
