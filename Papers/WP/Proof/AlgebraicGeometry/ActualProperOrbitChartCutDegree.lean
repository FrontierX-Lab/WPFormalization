import Papers.WP.Proof.AlgebraicGeometry.ActualFreeQuotientMorphismDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlagCommonDegree

/-! Projection of zero cycles supported in an orbit chart. The ambient proper
morphism need not be flat or finite away from the chosen finite cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}

/-- A cut moved into a free quotient chart has degree multiplied by the
group order even when the original proper map has exceptional fibres.
The comparison uses the entire scheme-theoretic cut with multiplicities. -/
theorem actualProperOrbitChartCut_degree
    {A B G : Type} [CommRing A] [CommRing B] [Group G] [Fintype G]
    [IsAlgClosed K] [Infinite K] [Algebra K B] [Algebra.FiniteType K B]
    [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
    [SMulCommClass G K B] [Algebra.IsInvariant A B G]
    (f : X ⟶ Y) [IsProper f] (u : Spec (CommRingCat.of B) ⟶ X)
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap A B))) f v)
    (hinj : Function.Injective (algebraMap A B))
    (hfree : ∀ (ev : B →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (i : Z ⟶ Y) [IsClosedImmersion i] [IsFinite (i ≫ p)]
    (j : Z ⟶ Spec (CommRingCat.of A)) (hj : j ≫ v = i) :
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
  subst i
  let q := Spec.map (CommRingCat.ofHom (algebraMap A B))
  obtain ⟨hFin, hEt, _⟩ := freeAction_invariantQuotient_finite_etale_surjective hinj hfree
  let : IsFinite q := hFin
  let : Etale q := hEt
  have hsq := (IsPullback.of_hasPullback f (j ≫ v)).of_right' sq
  let : IsFinite (pullback.snd f (j ≫ v)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hsq hFin
  let : Flat (pullback.snd f (j ≫ v)) :=
    MorphismProperty.of_isPullback (P := @Flat) hsq (inferInstance : Flat q)
  have hr (z : Z) : (pullback.snd f (j ≫ v)).finrank z = Fintype.card G :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq z).trans
      (actualFreeAffineQuotient_finrank hinj hfree (j z))
  let h : IsFinite (pullback.fst f (j ≫ v) ≫ f ≫ p) := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  have hpush := actualFiniteClosedSubschemeCycle_pullback_pushforward_on_cut (j ≫ v) p f _ hr
  refine ⟨h, hpush, ?_⟩
  rw [← actualProperCycleDegree_pushforward, hpush, map_zsmul]
  simp

end WP.NefFoundations
