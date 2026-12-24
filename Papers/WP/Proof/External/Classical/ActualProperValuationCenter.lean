import Papers.WP.Proof.External.Classical.ActualChartValuesAtSpec

/-! The valuative criterion puts every regular section at the center
of a valuation extending the ground field inside the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable [IsIntegral W]

theorem generic_preimage (q : W ⟶ Spec (CommRingCat.of K))
    (U : W.Opens) [Nonempty U] :
    affineGroundConstants q U ≫ W.germToFunctionField U =
      Spec.preimage (W.fromSpecStalk (genericPoint W) ≫ q) := by
  have hx : genericPoint W ∈ U :=
    ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  have h : ⊤ ≤ W.fromSpecStalk (genericPoint W) ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem _ (by
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hx)).ge
  rw [← specValue_ground _ _ h, specValue_germ hx h]

theorem proper_center (q : W ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (B : ValuationSubring W.functionField)
    (hc : ∀ a, Spec.preimage (W.fromSpecStalk (genericPoint W) ≫ q) a ∈ B) :
    ∃ x : W, ∀ V : W.Opens, x ∈ V → ∀ [Nonempty V] (z : Γ(W, V)),
      W.germToFunctionField V z ∈ B := by
  let γ := W.fromSpecStalk (genericPoint W)
  let f := Spec.preimage (γ ≫ q)
  let i : CommRingCat.of B ⟶ W.functionField := CommRingCat.ofHom B.subtype
  let a := CommRingCat.ofHom (f.hom.codRestrict B.toSubring hc)
  have he : a ≫ i = f := rfl
  have hs : γ ≫ q = Spec.map i ≫ Spec.map a := by
    rw [← Spec.map_comp, he]
    exact (Spec.map_preimage _).symm
  let sq : ValuativeCommSq q :=
    { R := B, K := W.functionField, i₁ := γ, i₂ := Spec.map a, commSq := ⟨hs⟩ }
  have hp : IsProper q := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion q := hp.1.1.1
  obtain ⟨b, hb, _⟩ := (hv.existence sq).exists_lift
  change Spec.map i ≫ b = γ at hb
  refine ⟨b (IsLocalRing.closedPoint B), ?_⟩
  intro V hx h z
  have h₁ : ⊤ ≤ b ⁻¹ᵁ V := (Scheme.preimage_eq_top_of_closedPoint_mem b hx).ge
  have h₂ : ⊤ ≤ (Spec.map i ≫ b) ⁻¹ᵁ V := fun _ _ => h₁ trivial
  have hi : genericPoint W ∈ V :=
    ((genericPoint_spec W).mem_open_set_iff V.isOpen).mpr ⟨_, trivial, hx⟩
  have ht := specValue_comp b h₁ i h₂
  have eh (l : Spec W.functionField ⟶ W) (hl : l = γ) (hl' : ⊤ ≤ l ⁻¹ᵁ V) :
      specValue l hl' = W.germToFunctionField V := by
    subst l
    exact specValue_germ hi hl'
  rw [eh _ hb h₂] at ht
  rw [ht]
  exact (specValue b h₁ z).property

end GradedSections
end WP.NefFoundations
