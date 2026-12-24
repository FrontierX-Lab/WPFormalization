import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineAffineEvaluationPair

/-! Read the two original finite marked evaluations as the actual Cartier
ratios of the whole section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2
private abbrev Whole := ((affineGroundModuleSheafFunctor (q F)).obj (M F)).obj.obj (op ⊤)

private abbrev pair (h₀ : (0 : Fin 3) ≠ 2) (h₁ : (1 : Fin 3) ≠ 2) :
    Whole F →ₗ[R] (R × R) :=
  @actualMarkedLineAffineEvaluationPair R _ (X F) (M F) (q F) (σ F 0) (σ F 1)
    (F.prestable.section_eq 0) (F.prestable.section_eq 1) (t₀ F)
    (actualTrinionFiniteMarkFrame F 0 h₀) (actualTrinionFiniteMarkFrame F 1 h₁)

private theorem coordPair (x : Whole F) :
    actualTrinionFiniteMarkEvaluation F x = pair F (by decide) (by decide) x := rfl

/-- The two original marked ratios on the actual unit-source morphism. -/
abbrev actualTrinionFiniteMarkRatioPair (t : unit (X F) ⟶ M F) : R × R :=
  @actualMarkedLineUnitRatioPair R _ (X F) (M F) (σ F 0) (σ F 1) (t₀ F)
    (actualTrinionFiniteMarkFrame F 0 (by decide))
    (actualTrinionFiniteMarkFrame F 1 (by decide)) t

/-- The two actual marked values are the two actual Cartier ratios on the
unit-source morphism of the given whole section. -/
abbrev actualTrinionFiniteMarkEvaluation_ratios (x : Whole F) :=
  (coordPair F x).trans
    (@actualMarkedLineAffineEvaluationPair_ratios R _ (X F) (M F) (q F) (σ F 0) (σ F 1)
      (F.prestable.section_eq 0) (F.prestable.section_eq 1) (t₀ F)
      (actualTrinionFiniteMarkFrame F 0 (by decide))
      (actualTrinionFiniteMarkFrame F 1 (by decide)) x)

/-- The whole affine evaluation of the section represented by the
given actual unit-source morphism is its ordered Cartier ratio pair. -/
abbrev actualTrinionFiniteMarkEvaluation_unitSection (t : unit (X F) ⟶ M F) :=
  @actualMarkedLineAffineEvaluationPair_unitSection R _ (X F) (M F) (q F) (σ F 0) (σ F 1)
    (F.prestable.section_eq 0) (F.prestable.section_eq 1) (t₀ F)
    (actualTrinionFiniteMarkFrame F 0 (by decide))
    (actualTrinionFiniteMarkFrame F 1 (by decide))
    (actualTrinionFiniteMarkEvaluation F) (coordPair F) t

end WP.AlgebraicGeometry.MarkedCurves
