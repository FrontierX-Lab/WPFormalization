import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineAffineEvaluationInverse

/-! Compare two whole affine marked evaluations with the original
Cartier ratios, using the same global section module for both marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules}
    (q : X ⟶ Spec (CommRingCat.of R))
    (s₀ s₁ : Spec (CommRingCat.of R) ⟶ X) (hs₀ : s₀ ≫ q = 𝟙 _) (hs₁ : s₁ ≫ q = 𝟙 _)
    (t₀ : unit X ⟶ M) [IsIso (actualMarkedLinePullSection s₀ t₀)]
    [IsIso (actualMarkedLinePullSection s₁ t₀)]

private abbrev Whole := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)

/-- Evaluate a genuine whole section in the two specified actual marked
denominator frames. -/
def actualMarkedLineAffineEvaluationPair : Whole q (M := M) →ₗ[R] (R × R) :=
  (actualMarkedLineAffineEvaluation q s₀ hs₀ t₀).prod
    (actualMarkedLineAffineEvaluation q s₁ hs₁ t₀)

/-- Read the two Cartier ratios on a true unit-source morphism. -/
def actualMarkedLineUnitRatioPair (t : unit X ⟶ M) : R × R :=
  (actualMarkedLineRatio t₀ s₀ t,actualMarkedLineRatio t₀ s₁ t)

/-- The pair of actual affine evaluations equals the two true marked
ratios on the associated whole unit-source morphism. -/
theorem actualMarkedLineAffineEvaluationPair_ratios (x : Whole q (M := M)) :
    actualMarkedLineAffineEvaluationPair q s₀ s₁ hs₀ hs₁ t₀ x =
      actualMarkedLineUnitRatioPair s₀ s₁ t₀ ((actualGlobalUnitSectionEquiv M).symm x) :=
  Prod.ext (actualMarkedLineAffineEvaluation_ratio_inverse q s₀ hs₀ t₀ x)
    (actualMarkedLineAffineEvaluation_ratio_inverse q s₁ hs₁ t₀ x)

/-- A readout equal to the two linear evaluations sends the section of
a given unit-source morphism to its original marked ratio pair. -/
theorem actualMarkedLineAffineEvaluationPair_unitSection
    (P : Whole q (M := M) →ₗ[R] (R × R))
    (hP : ∀ x, P x = actualMarkedLineAffineEvaluationPair q s₀ s₁ hs₀ hs₁ t₀ x)
    (t : unit X ⟶ M) :
    P (actualGlobalUnitSectionEquiv M t) = actualMarkedLineUnitRatioPair s₀ s₁ t₀ t :=
  (hP _).trans (Prod.ext (actualMarkedLineAffineEvaluation_ratio q s₀ hs₀ t₀ t)
    (actualMarkedLineAffineEvaluation_ratio q s₁ hs₁ t₀ t))

end WP.AlgebraicGeometry.MarkedCurves
