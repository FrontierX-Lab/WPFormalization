import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverGenericSections

/-! The comparison from the original generic source is an isomorphism on affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K

theorem integral_restrict (f : X ⟶ Y) [IsIntegralHom f] {U : Y.Opens}
    (hU : IsAffineOpen U) {W : X.Opens} (h : W = f ⁻¹ᵁ U) :
    (f.appLE U W h.le).hom.IsIntegral := by
  subst W
  rw [f.appLE_eq_app]
  exact f.isIntegral_app U hU

theorem iso_restrict (f : X ⟶ Y) {U : Y.Opens} {W : X.Opens} (h : W = f ⁻¹ᵁ U)
    (hh : IsIso (f.appLE U W h.le)) : IsIso (f.app U) := by
  subst W
  rwa [f.appLE_eq_app] at hh

private theorem app_eq {f g : X ⟶ Y} (he : f = g) {U : Y.Opens} {W : X.Opens}
    {h : W ≤ f ⁻¹ᵁ U} {h' : W ≤ g ⁻¹ᵁ U} : f.appLE U W h = g.appLE U W h' := by
  subst g
  rfl

set_option maxHeartbeats 1600000 in
-- Identify the two maps from normalized sections to the generic source on this chart.
theorem comparison_app {u : Y ⟶ D} [IsAffineHom u] {q : Y ⟶ k} {p : D ⟶ V}
    (h : IsPullback u q p (η)) (f : X ⟶ Y) [IsIntegralHom f]
    (F : X ⟶ D) [IsAffineHom F] (hF : f ≫ u = F)
    {r : N ⟶ F.normalization} {s : N ⟶ k}
    (hn : IsPullback r s (F.fromNormalization ≫ p) (η))
    (δ : X ⟶ N) (hδ : δ ≫ r = F.toNormalization) (U : D.Opens) (hU : IsAffineOpen U) :
    IsIso (δ.app (r ⁻¹ᵁ F.fromNormalization ⁻¹ᵁ U)) := by
  have h₀ : F ⁻¹ᵁ U = f ⁻¹ᵁ u ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, hF]
  have h₁ : F ⁻¹ᵁ U = F.toNormalization ⁻¹ᵁ F.fromNormalization ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, F.toNormalization_fromNormalization]
  have h₂ : F ⁻¹ᵁ U = δ ⁻¹ᵁ r ⁻¹ᵁ F.fromNormalization ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hδ, h₁]
  have hi := integral_image F U hU
  apply iso_restrict δ h₂
  apply comparison_iso _ _ _ (generic_square h U hU)
    _ _ _ (generic_square hn _ (hU.preimage F.fromNormalization)) (F.fromNormalization.app U)
    (F.app U) (f.appLE _ _ h₀.le) (F.toNormalization.appLE _ _ h₁.le)
    _ (scalars_comp p F.fromNormalization U) _ _ _
    (integral_restrict f (hU.preimage u) h₀) hi.1 hi.2
  · rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, F.app_eq_appLE]
    exact app_eq F.toNormalization_fromNormalization
  · rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, F.app_eq_appLE]
    exact app_eq hF
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact app_eq hδ

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
