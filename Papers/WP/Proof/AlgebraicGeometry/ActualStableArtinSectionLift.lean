import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSmoothAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSmoothMarksOpen

/-! Section lifts through an Artinian thickening at actual smooth points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable

variable {A B : Type} [CommRing A] [CommRing B]
    {X : Scheme.{0}}

private theorem spec_lift (f : A →+* B) [Smooth (Spec.map (CommRingCat.ofHom f))]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of B))
    (hz : z ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃ s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B),
      s ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = z := by
  let m := (Spec.preimage z).hom
  have hm : m.comp f = Ideal.Quotient.mk I := by
    rw [← Spec.map_preimage z, ← Spec.map_comp] at hz
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hz)
  let : Algebra A B := f.toAlgebra
  have : Algebra.Smooth A B :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (inferInstance : Smooth (Spec.map (CommRingCat.ofHom f))))
  let u : B →ₐ[A] (A ⧸ I) := ⟨m, fun a => DFunLike.congr_fun hm a⟩
  obtain ⟨v, hv⟩ := Algebra.FormallySmooth.exists_lift I ⟨2, hI⟩ u
  refine ⟨Spec.map (CommRingCat.ofHom v.toRingHom), ?_, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext v.commutes)
  · rw [← Spec.map_comp]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_preimage z)
    exact CommRingCat.hom_ext (RingHom.ext fun b => DFunLike.congr_fun hv b)

variable [IsLocalRing A] [IsArtinianRing A]

theorem lift_smooth_section (p : X ⟶ Spec (CommRingCat.of A)) [Smooth p]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ X)
    (hz : z ≫ p = sp (Ideal.Quotient.mk I)) :
    ∃ s : Spec (CommRingCat.of A) ⟶ X,
      s ≫ p = 𝟙 _ ∧ sp (Ideal.Quotient.mk I) ≫ s = z := by
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro h
    rw [h, pow_two, Ideal.top_mul] at hI
    exact top_ne_bot hI)
  let : Subsingleton ↥(Spec (CommRingCat.of A)) := Ring.KrullDimLE.subsingleton_primeSpectrum A
  let i := sp (Ideal.Quotient.mk I)
  have hi : Function.Injective i :=
    PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of (A ⧸ I))))
  obtain ⟨R, j, hj, b, hb⟩ := Scheme.exists_Spec_apply_eq (z y)
  have hsub : Set.range z ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    exact ⟨b, hb.trans (congrArg z (hi (Subsingleton.elim (i y) (i v))))⟩
  let v := IsOpenImmersion.lift j z hsub
  have hv : v ≫ j = z := IsOpenImmersion.lift_fac _ _ _
  let a := (Spec.preimage (j ≫ p)).hom
  have ha : sp a = j ≫ p := Spec.map_preimage _
  have : Smooth (sp a) := by rw [ha]; infer_instance
  obtain ⟨t, ht, ht'⟩ := spec_lift a I hI v
    (by change v ≫ sp a = _; rw [ha, ← Category.assoc, hv, hz])
  change t ≫ sp a = _ at ht
  exact ⟨t ≫ j, by rw [Category.assoc, ← ha, ht], by rw [← Category.assoc, ht', hv]⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
