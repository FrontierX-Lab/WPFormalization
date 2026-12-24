import Papers.WP.Proof.AlgebraicGeometry.ActualMonoSocleCriterion

/-! A one-dimensional small extension criterion for étale affine monomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.SmallExtension

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y W : Scheme.{0}}

private theorem test_iso (p : X ⟶ Y) (e : W ≅ X) (h : Test p) : Test (e.hom ≫ p) := by
  intro R _ _ a ha ha' hm s z hz
  obtain ⟨u, hu⟩ := h a ha ha' hm s (z ≫ e.hom) ((Category.assoc _ _ _).trans hz)
  exact ⟨u ≫ e.inv, by rw [Category.assoc, Iso.inv_hom_id_assoc, hu]⟩

private theorem spec_case (f : A →+* B) [Mono (Spec.map (CommRingCat.ofHom f))]
    [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom f))]
    (h : Test (Spec.map (CommRingCat.ofHom f))) (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of B))
    (hz : z ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by
  let s := (Spec.preimage z).hom
  have hs : s.comp f = Ideal.Quotient.mk I := by
    rw [← Spec.map_preimage z, ← Spec.map_comp] at hz
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hz)
  have hf := surjective_of_mono f I hI s hs
  have hker := affine_kernel f h I hI s hs
  have hle : RingHom.ker f ≤ RingHom.ker (RingHom.id A) := by rw [hker]; exact bot_le
  let v := f.liftOfSurjective hf ⟨RingHom.id A, hle⟩
  have hv : v.comp f = RingHom.id A := RingHom.liftOfSurjective_comp _ _ _
  let d := Spec.map (CommRingCat.ofHom f)
  let t := Spec.map (CommRingCat.ofHom v)
  have ht : t ≫ d = 𝟙 _ := by
    unfold t d
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) hv
  refine ⟨t, (cancel_mono d).mp ?_, ht⟩
  change (d ≫ t) ≫ d = 𝟙 _ ≫ d
  rw [Category.assoc, ht, Category.comp_id, Category.id_comp]

/-- An affine test with a section over a square-zero quotient is already an
isomorphism under the one-dimensional lifting condition. -/
theorem iso_of_test (p : X ⟶ Spec (CommRingCat.of A)) [Mono p] [IsAffineHom p]
    [LocallyOfFinitePresentation p] (h : Test p) (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ X)
    (hz : z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) : IsIso p := by
  let : IsAffine X := isAffine_of_isAffineHom p
  let m := (Spec.preimage (X.isoSpec.inv ≫ p)).hom
  have he : Spec.map (CommRingCat.ofHom m) = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have hm : Mono (Spec.map (CommRingCat.ofHom m)) := by rw [he]; infer_instance
  have hf : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom m)) := by
    rw [he]
    infer_instance
  have ht : Test (Spec.map (CommRingCat.ofHom m)) := by
    rw [he]
    exact test_iso p X.isoSpec.symm h
  have hi := spec_case m ht I hI (z ≫ X.isoSpec.hom) (by
    rw [he, Category.assoc, Iso.hom_inv_id_assoc, hz])
  rw [he] at hi
  rw [← X.isoSpec.hom_inv_id_assoc p]
  infer_instance

/-- For affine monomorphisms locally of finite presentation, all schemes may be
tested using only principal extensions killed by the local maximal ideal. -/
theorem etale (p : X ⟶ Y) [Mono p] [IsAffineHom p] [LocallyOfFinitePresentation p]
    (h : Test p) : Etale p := by
  apply EtaleTest.etale
  intro R _ I hI s z hz Z u v hp
  have hm : Mono v := hp.mono_snd_of_mono
  have ha : IsAffineHom v := MorphismProperty.of_isPullback hp (inferInstance : IsAffineHom p)
  have hf : LocallyOfFinitePresentation v :=
    MorphismProperty.of_isPullback hp (inferInstance : LocallyOfFinitePresentation p)
  have hi := iso_of_test v (test_pullback h hp) I hI (hp.lift _ _ hz) (hp.lift_snd _ _ _)
  infer_instance

end WP.AlgebraicGeometry.SmallExtension
