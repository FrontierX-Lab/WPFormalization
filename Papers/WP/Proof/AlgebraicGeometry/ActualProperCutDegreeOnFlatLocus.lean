import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatFundamentalCycleProjection

/-! A proper map need only be finite flat over the actual finite cut
for the degree of its inverse image to scale by the rank there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

private theorem proper_pullback_cut_finite (i : Z ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)]
    (f : X ⟶ Y) [IsFinite (pullback.snd f i)] :
    IsFinite (pullback.fst f i ≫ f ≫ p) := by
  rw [← Category.assoc, pullback.condition, Category.assoc]
  infer_instance

/-- Compute the degree of the actual inverse image of a finite cut.
The rank condition is imposed on the cut, so the proper map may have
positive-dimensional fibres elsewhere. -/
theorem actualFiniteClosedSubschemeCycle_pullback_degree_of_finiteFlat
    (i : Z ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsFinite (i ≫ p)]
    (f : X ⟶ Y) [IsProper f] [IsFinite (pullback.snd f i)] [Flat (pullback.snd f i)]
    (d : ℕ) (hd : ∀ z, (pullback.snd f i).finrank z = d) :
    letI : IsClosedImmersion (pullback.fst f i) :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
    letI : IsFinite (pullback.fst f i ≫ f ≫ p) := proper_pullback_cut_finite i p f
    actualProperCycleDegree (f ≫ p) (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
      (d : ℤ) * actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  let a := pullback.fst f i
  let b := pullback.snd f i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
  let : IsFinite (a ≫ f ≫ p) := proper_pullback_cut_finite i p f
  have hcomm : a ≫ f ≫ p = b ≫ i ≫ p := by
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  have hDegree (r s : pullback f i ⟶ Spec (CommRingCat.of K))
      [IsFinite r] [IsFinite s] (e : r = s) :
      actualProperCycleDegree r (actualFiniteSchemeFundamentalCycle r) =
        actualProperCycleDegree s (actualFiniteSchemeFundamentalCycle s) := by
    subst s
    rfl
  rw [actualFiniteClosedSubschemeCycle, actualProperCycleDegree_pushforward,
    actualFiniteClosedSubschemeCycle, actualProperCycleDegree_pushforward, hDegree _ _ hcomm]
  exact actualFiniteSchemeFundamentalCycle_finiteFlat_degree (i ≫ p) b d hd

end WP.AlgebraicGeometry
