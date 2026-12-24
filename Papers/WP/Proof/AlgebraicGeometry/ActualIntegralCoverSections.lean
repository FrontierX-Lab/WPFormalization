import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverFlat

/-! Marked generic points extend uniquely through the integral model. -/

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

theorem extend_section (p : N ⟶ V) [UniversallyClosed p] [IsSeparated p]
    (x : k ⟶ N) (hx : x ≫ p = η) :
    ∃! t : V ⟶ N, η ≫ t = x ∧ t ≫ p = 𝟙 _ := by
  let c : ValuativeCommSq p :=
    { R := R, K := K, i₁ := x, i₂ := 𝟙 _, commSq := ⟨by rw [Category.comp_id]; exact hx⟩ }
  have hc : UniversallyClosed p := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let : c.commSq.HasLift := hc.1 c
  refine ⟨c.commSq.lift, ⟨c.commSq.fac_left, c.commSq.fac_right⟩, ?_⟩
  rintro t ⟨h₁, h₂⟩
  let : Subsingleton c.commSq.LiftStruct := IsSeparated.valuativeCriterion p c
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim
    (show c.commSq.LiftStruct from ⟨t, h₁, h₂⟩)
    (show c.commSq.LiftStruct from ⟨c.commSq.lift, c.commSq.fac_left, c.commSq.fac_right⟩))

omit [IsDomain R] [ValuationRing R] in
theorem fraction_flat : Flat (Spec.algebraMap R K) := by
  apply Flat.SpecMap_iff.mpr
  exact (RingHom.flat_algebraMap_iff (R := R) (S := K)).mpr
    (IsLocalization.flat K (nonZeroDivisors R))

/-- The generic source need not be irreducible or smooth. No finiteness
assertion over the target model is used to extend these sections. -/
theorem model {I : Type} [IsReduced X] (p : D ⟶ V) [IsProper p]
    (f : X ⟶ D) [IsAffineHom f] (q : X ⟶ k) [Flat q] (hf : f ≫ p = q ≫ η)
    (x : I → (k ⟶ X)) (hx : ∀ i, x i ≫ q = 𝟙 _) :
    IsReduced f.normalization ∧ IsIntegralHom f.fromNormalization ∧
    Flat (f.fromNormalization ≫ p) ∧ IsSeparated (f.fromNormalization ≫ p) ∧
    UniversallyClosed (f.fromNormalization ≫ p) ∧ f.toNormalization.ker = ⊥ ∧
    ∃! t : I → (V ⟶ f.normalization),
      (∀ i, η ≫ t i = x i ≫ f.toNormalization) ∧
      (∀ i, t i ≫ f.fromNormalization ≫ p = 𝟙 _) := by
  have : Flat (η) := fraction_flat
  refine ⟨inferInstance, inferInstance, flat p f (by rw [hf]; infer_instance), inferInstance,
    inferInstance, f.ker_toNormalization, ?_⟩
  have hs (i : I) := extend_section (R := R) (K := K) (f.fromNormalization ≫ p)
    (x i ≫ f.toNormalization) (by
      rw [Category.assoc, ← Category.assoc f.toNormalization, f.toNormalization_fromNormalization,
        hf, ← Category.assoc, hx, Category.id_comp])
  choose t ht using fun i => (hs i).exists
  refine ⟨t, ⟨fun i => (ht i).1, fun i => (ht i).2⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact funext fun i => (hs i).unique ⟨hw i, hw' i⟩ (ht i)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
