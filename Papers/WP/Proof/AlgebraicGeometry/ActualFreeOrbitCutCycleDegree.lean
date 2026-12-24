import Papers.WP.Proof.AlgebraicGeometry.ActualFreeQuotientMorphismDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatClosedCutCycleProjection

/-! A free orbit chart determines the multiplier even on cuts outside the chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {A B G K : Type} [CommRing A] [CommRing B] [Group G] [Fintype G]
    [Field K] [IsAlgClosed K] [Infinite K] [Algebra K B] [Algebra.FiniteType K B]
    [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
    [SMulCommClass G K B] [Algebra.IsInvariant A B G]
    {X Y Z : Scheme.{0}} [PreconnectedSpace Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f]
    (u : Spec (CommRingCat.of B) ⟶ X) (v : Spec (CommRingCat.of A) ⟶ Y)
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap A B))) f v)
    (x : PrimeSpectrum A) (hinj : Function.Injective (algebraMap A B))
    (hfree : ∀ (ev : B →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b)

include sq x hinj hfree

/-- A single nonempty Cartesian invariant chart with free orbits on rational
points computes the rank of the original finite flat morphism everywhere. -/
theorem actualCover_finrank_of_freeOrbitChart (y : Y) : f.finrank y = Fintype.card G := by
  have hloc : IsLocallyConstant f.finrank := f.isLocallyConstant_finrank
  have h := Scheme.Hom.finrank_of_isPullback u _ f v sq x
  exact (hloc.apply_eq_of_preconnectedSpace y (v x)).trans
    (h.symm.trans (actualFreeAffineQuotient_finrank hinj hfree x))

/-- No disjointness of the cut from ramification is required. The ambient
cycle and its degree scale by exactly the order of the same group. -/
theorem actualClosedCutCycle_of_freeOrbitChart
    (i : Z ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsFinite (i ≫ p)] :
    let a := pullback.fst f i
    letI : IsClosedImmersion a :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
    ∃ h : IsFinite (a ≫ f ≫ p),
      letI : IsFinite (a ≫ f ≫ p) := h
      let c := actualFiniteClosedSubschemeCycle i p
      let b := actualFiniteClosedSubschemeCycle a (f ≫ p)
      actualProperCyclePushforward f b = (Fintype.card G : ℤ) • c ∧
        actualProperCycleDegree (f ≫ p) b =
          (Fintype.card G : ℤ) * actualProperCycleDegree p c := by
  have hd := actualCover_finrank_of_freeOrbitChart f u v sq x hinj hfree
  let a := pullback.fst f i
  have h : IsFinite (a ≫ f ≫ p) := by
    let : IsFinite (pullback.snd f i) :=
      MorphismProperty.pullback_snd (P := @IsFinite) f i inferInstance
    rw [← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  exact ⟨h, actualFiniteClosedSubschemeCycle_pullback_pushforward i p f _ hd,
    actualFiniteClosedSubschemeCycle_pullback_degree i p f _ hd⟩

end WP.NefFoundations
