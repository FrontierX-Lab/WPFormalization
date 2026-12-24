import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpandedCoefficientBaseChange

/-! Actual Cartesian change of coefficients of an expanded étale node contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B C : Type} [CommRing B] [CommRing C] (ρ : B →+* C) (u w : B)

local instance actualEtaleContractionCoefficientRing {D : Type} [CommRing D] (a b : D) : CommRing (OriginalRing a b) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing D (a * b)))

private abbrev n := Spec.map (CommRingCat.ofHom (originalCoefficientChange ρ u w))

variable {A : Scheme.{0}} (e : A ⟶ Spec (CommRingCat.of (OriginalRing u w)))

/-- The original étale node chart after changing its actual coefficients. -/
abbrev originalEtaleChartCoefficientChange := pullback.snd e (n ρ u w)

private abbrev lifted := originalEtaleChartCoefficientChange ρ u w e

instance [Etale e] : Etale (originalEtaleChartCoefficientChange ρ u w e) :=
  MorphismProperty.pullback_snd _ _ inferInstance

instance [IsAffine A] : IsAffine (pullback e (n ρ u w)) :=
  isAffine_of_isAffineHom (pullback.snd e (n ρ u w))

/-- The actual original étale chart is Cartesian over the changed coefficients. -/
theorem originalEtaleChartCoefficientChange_ground_isPullback :
    IsPullback (pullback.fst e (n ρ u w))
      (lifted ρ u w e ≫ relativeAffineNodeProjection (ρ u * ρ w))
      (e ≫ relativeAffineNodeProjection (u * w)) (Spec.map (CommRingCat.ofHom ρ)) :=
  (IsPullback.of_hasPullback e (n ρ u w)).paste_vert (originalCoefficientChange_isPullback ρ u w)

/-- The actual expanded étale contraction is Cartesian under each coefficient change. -/
theorem expandedEtaleChartCoefficientChange_contraction_isPullback :
    ∃ j : expandedEtaleChart (ρ u) (ρ w) (lifted ρ u w e) ⟶ expandedEtaleChart u w e,
      IsPullback j (expandedEtaleChart_toOriginal (ρ u) (ρ w) (lifted ρ u w e))
        (expandedEtaleChart_toOriginal u w e) (pullback.fst e (n ρ u w)) := by
  let g := pullback.fst e (n ρ u w)
  let d := lifted ρ u w e
  have hgd : g ≫ e = d ≫ n ρ u w := pullback.condition
  have hOuter := (IsPullback.of_hasPullback (contraction (ρ u) (ρ w)) d).paste_horiz
    (expandedCoefficientChange_contraction_isPullback ρ u w)
  rw [← hgd] at hOuter
  exact ⟨_, hOuter.of_right' (IsPullback.of_hasPullback (contraction u w) e)⟩

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
