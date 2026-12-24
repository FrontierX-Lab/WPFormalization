import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentRelativeSchemeIso

/-! The section test over square-zero quotients with the specified reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {A B : Type} [CommRing A] [CommRing B]
    {X : Scheme.{0}}

private theorem spec_lift (f : A →+* B) [Etale (Spec.map (CommRingCat.ofHom f))]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of B))
    (hz : z ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃! s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B),
      s ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = z := by
  let m := (Spec.preimage z).hom
  have hm : m.comp f = Ideal.Quotient.mk I := by
    rw [← Spec.map_preimage z, ← Spec.map_comp] at hz
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hz)
  let : Algebra A B := f.toAlgebra
  have : Algebra.Etale A B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom f))))
  let u : B →ₐ[A] (A ⧸ I) := ⟨m, fun a => DFunLike.congr_fun hm a⟩
  have hbij := Algebra.FormallyEtale.iff_comp_bijective.mp
    (inferInstance : Algebra.FormallyEtale A B) I hI
  obtain ⟨v, hv⟩ := hbij.2 u
  refine ⟨Spec.map (CommRingCat.ofHom v.toRingHom), ⟨?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext v.commutes)
  · rw [← Spec.map_comp]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_preimage z)
    exact CommRingCat.hom_ext (RingHom.ext fun b => DFunLike.congr_fun hv b)
  rintro t ⟨ht, ht'⟩
  have hu : (Spec.preimage t).hom.comp f = RingHom.id A := by
    rw [← Spec.map_preimage t, ← Spec.map_comp, ← Spec.map_id] at ht
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ht)
  let w : B →ₐ[A] A := ⟨(Spec.preimage t).hom, fun a => DFunLike.congr_fun hu a⟩
  have he : w = v := by
    apply hbij.1
    rw [hv]
    rw [← Spec.map_preimage t, ← Spec.map_comp, ← Spec.map_preimage z] at ht'
    have h₀ := congrArg CommRingCat.Hom.hom (Spec.map_injective ht')
    exact AlgHom.ext fun b => DFunLike.congr_fun h₀ b
  rw [← he]
  exact (Spec.map_preimage t).symm

theorem affine_section (p : X ⟶ Spec (CommRingCat.of A)) [IsAffine X] [Etale p]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ X)
    (hz : z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃! s : Spec (CommRingCat.of A) ⟶ X,
      s ≫ p = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = z := by
  let m := (Spec.preimage (X.isoSpec.inv ≫ p)).hom
  have he : Spec.map (CommRingCat.ofHom m) = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have : Etale (Spec.map (CommRingCat.ofHom m)) := by rw [he]; infer_instance
  obtain ⟨s, ⟨hs, hr⟩, hu⟩ := spec_lift m I hI (z ≫ X.isoSpec.hom) (by
    rw [he, Category.assoc, Iso.hom_inv_id_assoc, hz])
  refine ⟨s ≫ X.isoSpec.inv, ⟨by rw [Category.assoc, ← he, hs], ?_⟩, ?_⟩
  · rw [← Category.assoc, hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rintro t ⟨ht, ht'⟩
  have hh := hu (t ≫ X.isoSpec.hom)
    ⟨by rw [he, Category.assoc, Iso.hom_inv_id_assoc, ht], by rw [← Category.assoc, ht']⟩
  rw [← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end WP.AlgebraicGeometry.LocalArtinEtale
