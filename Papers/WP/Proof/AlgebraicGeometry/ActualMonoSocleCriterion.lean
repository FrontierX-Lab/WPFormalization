import Papers.WP.Proof.AlgebraicGeometry.ActualSingleSocleTest

/-! Infinitesimal rigidity of affine monomorphisms under one-dimensional tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.SmallExtension

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y W : Scheme.{0}}

/-- Test only principal square-zero extensions supported on the closed point of
a local scheme. A lifting condition can ignore compatibility because the
morphism being tested is a monomorphism. -/
def Test (p : X ⟶ Y) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (a : R), a ≠ 0 → a * a = 0 →
    (∀ m ∈ IsLocalRing.maximalIdeal R, m * a = 0) →
    ∀ (s : Spec (CommRingCat.of R) ⟶ Y)
      (z : Spec (CommRingCat.of (R ⧸ Ideal.span {a})) ⟶ X),
      z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))) ≫ s →
        ∃ t : Spec (CommRingCat.of R) ⟶ X, t ≫ p = s

theorem test_pullback {p : X ⟶ Y} (h : Test p) {Z : Scheme.{0}}
    {u : W ⟶ X} {v : W ⟶ Z} {s : Z ⟶ Y} (hp : IsPullback u v p s) : Test v := by
  intro R _ _ a ha ha' hm g z hz
  have hw : (z ≫ u) ≫ p = Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {a}))) ≫ g ≫ s := by
    rw [Category.assoc, hp.w, ← Category.assoc, hz, Category.assoc]
  obtain ⟨w, hw'⟩ := h a ha ha' hm _ _ hw
  exact ⟨hp.lift w g hw', hp.lift_snd _ _ _⟩

private theorem eliminate (f : A →+* B) (hf : Function.Surjective f)
    (h : Test (Spec.map (CommRingCat.ofHom f)))
    (R : Type) [CommRing R] [IsLocalRing R] (u : A →+* R)
    (x : R) (hx : x ≠ 0) (hx' : x * x = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal R, m * x = 0)
    (he : (RingHom.ker f).map u = Ideal.span {x}) : False := by
  let I := Ideal.span {x}
  let q := Ideal.Quotient.mk I
  have hl : RingHom.ker f ≤ RingHom.ker (q.comp u) := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show (RingHom.ker f).map u ≤ I from he.le) (Ideal.mem_map_of_mem u ha)
  let v := f.liftOfSurjective hf ⟨q.comp u, hl⟩
  have hv : v.comp f = q.comp u := RingHom.liftOfSurjective_comp _ _ _
  have hs : Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom u) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) hv
  obtain ⟨w, hw⟩ := h x hx hx' hm _ _ hs
  have hw' : (Spec.preimage w).hom.comp f = u := by
    rw [← Spec.map_preimage w, ← Spec.map_comp] at hw
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hw)
  have hz : (RingHom.ker f).map u ≤ ⊥ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change u a = 0
    rw [← hw', RingHom.comp_apply, show f a = 0 from ha, map_zero]
  rw [he] at hz
  exact hx (Ideal.mem_bot.mp (hz (Ideal.mem_span_singleton_self _)))

/-- In the presence of a lift modulo an arbitrary square-zero ideal, testing the
single socle elements suffices to force an isomorphism. -/
theorem affine_kernel (f : A →+* B) [Mono (Spec.map (CommRingCat.ofHom f))]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom f))]
    (h : Test (Spec.map (CommRingCat.ofHom f)))
    (I : Ideal A) (hI : I ^ 2 = ⊥) (s : B →+* (A ⧸ I))
    (hs : s.comp f = Ideal.Quotient.mk I) : RingHom.ker f = ⊥ := by
  have hf := surjective_of_mono f I hI s hs
  let : Algebra A B := f.toAlgebra
  have hfp : Algebra.FinitePresentation A B :=
    RingHom.finitePresentation_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp
        (inferInstance : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom f))))
  have hfg : (RingHom.ker f).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B) hf
  have hle : RingHom.ker f ≤ I := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hs, RingHom.comp_apply, show f a = 0 from ha, map_zero]
  have hsq : RingHom.ker f ^ 2 = ⊥ := le_bot_iff.mp ((pow_le_pow_left' hle 2).trans hI.le)
  by_contra hn
  obtain ⟨R, iR, iL, u, x, hx, hx', hm, he⟩ := isolate_any _ hfg hn hsq
  exact eliminate f hf h R u x hx hx' hm he

end WP.AlgebraicGeometry.SmallExtension
