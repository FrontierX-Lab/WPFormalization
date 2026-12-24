import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedAtlasBoundaryReduction

/-! Converse for the small extension criterion over affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.SmallExtension

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y W : Scheme.{0}}

private theorem spec_lift (f : A →+* B) [Etale (Spec.map (CommRingCat.ofHom f))]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of B))
    (hz : z ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃ s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B),
      s ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ := by
  let m := (Spec.preimage z).hom
  have hm : m.comp f = Ideal.Quotient.mk I := by
    rw [← Spec.map_preimage z, ← Spec.map_comp] at hz
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hz)
  let : Algebra A B := f.toAlgebra
  have : Algebra.Etale A B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom f))))
  let u : B →ₐ[A] (A ⧸ I) := ⟨m, fun a => DFunLike.congr_fun hm a⟩
  obtain ⟨v, _⟩ := (Algebra.FormallyEtale.iff_comp_bijective.mp
    (inferInstance : Algebra.FormallyEtale A B) I hI).2 u
  refine ⟨Spec.map (CommRingCat.ofHom v.toRingHom), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext v.commutes)

theorem affine_lift (p : X ⟶ Spec (CommRingCat.of A)) [IsAffineHom p] [Etale p]
    (I : Ideal A) (hI : I ^ 2 = ⊥) (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ X)
    (hz : z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃ s : Spec (CommRingCat.of A) ⟶ X, s ≫ p = 𝟙 _ := by
  let : IsAffine X := isAffine_of_isAffineHom p
  let m := (Spec.preimage (X.isoSpec.inv ≫ p)).hom
  have he : Spec.map (CommRingCat.ofHom m) = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have : Etale (Spec.map (CommRingCat.ofHom m)) := by rw [he]; infer_instance
  obtain ⟨s, hs⟩ := spec_lift m I hI (z ≫ X.isoSpec.hom) (by
    rw [he, Category.assoc, Iso.hom_inv_id_assoc, hz])
  exact ⟨s ≫ X.isoSpec.inv, by rw [Category.assoc, ← he, hs]⟩

/-- The small extension condition precisely characterizes étaleness. -/
theorem etale_iff (p : X ⟶ Y) [Mono p] [IsAffineHom p] [LocallyOfFinitePresentation p] :
    Etale p ↔ Test p := by
  refine ⟨?_, etale p⟩
  intro h R _ _ a _ ha _ s z hz
  have hI : Ideal.span {a} ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, ha]
  obtain ⟨u, hu⟩ := affine_lift (pullback.snd p s) _ hI (pullback.lift _ _ hz)
    (pullback.lift_snd _ _ _)
  exact ⟨u ≫ pullback.fst p s, by rw [Category.assoc, pullback.condition,
    ← Category.assoc, hu, Category.id_comp]⟩

end WP.AlgebraicGeometry.SmallExtension
