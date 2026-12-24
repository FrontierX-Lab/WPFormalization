import Papers.WP.Proof.AlgebraicGeometry.ActualFreeQuotientMorphismDegree

/-! A morphism covered by affine invariant charts inherits the group degree on every fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.NefFoundations

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

private theorem property_of_cartesian_charts
    (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    {ι : Type} {S T : ι → Scheme.{0}}
    (u : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (q : ∀ i, S i ⟶ T i) (sq : ∀ i, IsPullback (u i) (q i) f (v i))
    (hv : ∀ y : Y, ∃ (i : ι) (x : T i), v i x = y) (hp : ∀ i, P (q i)) : P f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨i, x, rfl⟩ := hv y
  refine ⟨(v i).opensRange, ⟨x, rfl⟩,
    (P.arrow_mk_iso_iff (morphismRestrictOpensRange f (v i))).mpr ?_⟩
  rw [← P.cancel_left_of_respectsIso (sq i).isoPullback.hom, IsPullback.isoPullback_hom_snd]
  exact hp i

/-- Cartesian invariant charts with rationally free actions make the given
scheme map a finite étale surjection. Its rank is the group order, without
a connectedness hypothesis on either scheme. -/
theorem actualFreeOrbitCover_finiteEtale_degree
    {K G ι : Type} [Field K] [IsAlgClosed K] [Infinite K] [Group G] [Fintype G]
    (A B : ι → Type) [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    [∀ i, Algebra K (B i)] [∀ i, Algebra.FiniteType K (B i)]
    [∀ i, Algebra (A i) (B i)] [∀ i, MulSemiringAction G (B i)]
    [∀ i, SMulCommClass G (A i) (B i)] [∀ i, SMulCommClass G K (B i)]
    [∀ i, Algebra.IsInvariant (A i) (B i) G]
    (u : ∀ i, Spec (CommRingCat.of (B i)) ⟶ X)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (sq : ∀ i, IsPullback (u i) (Spec.map (CommRingCat.ofHom (algebraMap (A i) (B i)))) f (v i))
    (hv : ∀ y : Y, ∃ (i : ι) (x : PrimeSpectrum (A i)), v i x = y)
    (hinj : ∀ i, Function.Injective (algebraMap (A i) (B i)))
    (hfree : ∀ i (ev : B i →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B i, ev (g • b) ≠ ev b) :
    IsFinite f ∧ Etale f ∧ Surjective f ∧ ∀ y : Y, f.finrank y = Fintype.card G := by
  let q := fun i => Spec.map (CommRingCat.ofHom (algebraMap (A i) (B i)))
  have hq (i : ι) := freeAction_invariantQuotient_finite_etale_surjective (hinj i) (hfree i)
  let : IsFinite f := property_of_cartesian_charts f (@IsFinite) u v q sq hv
    (fun i => (hq i).1)
  let : Etale f := property_of_cartesian_charts f (@Etale) u v q sq hv
    (fun i => (hq i).2.1)
  have hs : Surjective f := property_of_cartesian_charts f (@Surjective) u v q sq hv
    (fun i => (hq i).2.2.1)
  refine ⟨inferInstance, inferInstance, hs, fun y => ?_⟩
  obtain ⟨i, x, rfl⟩ := hv y
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ (sq i) x]
  exact actualFreeAffineQuotient_finrank (hinj i) (hfree i) x

end WP.NefFoundations
