import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFlatPresentation

/-! Finite relative extension with the original generic fibre and unique marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


variable [IsAlgClosed K] [Algebra ℂ R]

theorem extend_finite {I : Type} [IsReduced X] [IsIntegral Y]
    (p : D ⟶ V) [IsProper p] [Flat p] (q : Y ⟶ k) [LocallyOfFiniteType q]
    (u : Y ⟶ D) (h : IsPullback u q p (η)) (hc : SepTree.Charts p)
    (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f]
    (π : X ⟶ k) [Flat π] (hf : f ≫ q = π)
    (x : I → (k ⟶ X)) (hx : ∀ i, x i ≫ π = 𝟙 _) :
    ∃ (N : Scheme.{0}) (i : X ⟶ N) (j : N ⟶ D),
      i ≫ j = f ≫ u ∧ IsPullback i π (j ≫ p) (η) ∧ i.ker = ⊥ ∧
      IsReduced N ∧ GeometricallyReduced (j ≫ p) ∧ IsFinite j ∧ Surjective j ∧ Flat (j ≫ p) ∧
      IsProper (j ≫ p) ∧ LocallyOfFinitePresentation (j ≫ p) ∧
      ∃! t : I → (V ⟶ N), (∀ l, η ≫ t l = x l ≫ i) ∧ (∀ l, t l ≫ j ≫ p = 𝟙 _) := by
  let : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  let F := f ≫ u
  have hF : F ≫ p = π ≫ η := by
    rw [show F = f ≫ u from rfl, Category.assoc, h.w, ← Category.assoc, hf]
  obtain ⟨hr, _, hfl, _, _, hk, ht⟩ := model p F π hF x hx
  have hg := generic_fibre h f F rfl
  rw [hf] at hg
  let : IsFinite F.fromNormalization := finite_actual h hc f
  exact ⟨F.normalization, F.toNormalization, F.fromNormalization,
    F.toNormalization_fromNormalization, hg, hk, hr, geometrically_reduced p F π hF,
    inferInstance, onto h f _ _ F.toNormalization_fromNormalization, hfl,
    inferInstance, valuation_lfp _, ht⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
