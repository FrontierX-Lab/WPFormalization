import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverGenericFibre

/-! A surjective integral extension of the prescribed finite generic cover. -/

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

omit [ValuationRing R] [IsDomain R] in
theorem specializes (x : V) : (η) (IsLocalRing.closedPoint K) ⤳ x := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  intro t ht
  change algebraMap R K t ∈ (IsLocalRing.closedPoint K).asIdeal at ht
  rw [show (IsLocalRing.closedPoint K).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot] at ht
  rw [show t = 0 from IsFractionRing.injective R K (ht.trans (map_zero _).symm)]
  exact zero_mem _

omit [ValuationRing R] [IsDomain R] in
theorem onto {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V} [Flat p]
    (h : IsPullback u q p (η)) (f : X ⟶ Y) [Surjective f]
    (i : X ⟶ N) (j : N ⟶ D) [UniversallyClosed j] (he : i ≫ j = f ≫ u) : Surjective j := by
  constructor
  intro x
  obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap p (specializes (K := K) (p x))
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback h z _ hz'
  obtain ⟨w, hw⟩ := f.surjective y
  exact hz.mem_closed (j.isClosedMap.isClosed_range)
    ⟨i w, (congrArg (fun m => m w) he).trans ((congrArg u hw).trans hy)⟩

/-- A flat and universally closed model with the original generic fibre and the
original finite map, including unique extensions of every specified section.
The integral map to the target is surjective on the entire model. -/
theorem extend {I : Type} [IsReduced X]
    (p : D ⟶ V) [IsProper p] [Flat p] (q : Y ⟶ k) (u : Y ⟶ D)
    (h : IsPullback u q p (η)) (f : X ⟶ Y) [IsIntegralHom f] [Surjective f]
    (π : X ⟶ k) [Flat π] (hf : f ≫ q = π)
    (x : I → (k ⟶ X)) (hx : ∀ i, x i ≫ π = 𝟙 _) :
    ∃ (N : Scheme.{0}) (i : X ⟶ N) (j : N ⟶ D),
      i ≫ j = f ≫ u ∧ IsPullback i π (j ≫ p) (η) ∧ i.ker = ⊥ ∧
      IsReduced N ∧ IsIntegralHom j ∧ Surjective j ∧ Flat (j ≫ p) ∧
      IsSeparated (j ≫ p) ∧ UniversallyClosed (j ≫ p) ∧
      ∃! t : I → (V ⟶ N), (∀ l, η ≫ t l = x l ≫ i) ∧ (∀ l, t l ≫ j ≫ p = 𝟙 _) := by
  let : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  let F := f ≫ u
  have hF : F ≫ p = π ≫ η := by
    rw [show F = f ≫ u from rfl, Category.assoc, h.w, ← Category.assoc, hf]
  obtain ⟨hr, hi, hfl, hs, hc, hk, ht⟩ := model p F π hF x hx
  have hg := generic_fibre h f F rfl
  rw [hf] at hg
  exact ⟨F.normalization, F.toNormalization, F.fromNormalization,
    F.toNormalization_fromNormalization, hg, hk, hr, hi,
    onto h f _ _ F.toNormalization_fromNormalization, hfl, hs, hc, ht⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
