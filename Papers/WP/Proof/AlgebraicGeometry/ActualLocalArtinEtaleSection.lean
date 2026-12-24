import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleUniqueSection

/-! A section over a small local Artin quotient lifts uniquely to an
étale test without any affineness restriction on the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    {X : Scheme.{0}}

set_option maxHeartbeats 750000 in
-- Every lift has the same underlying point, so the original affine neighbourhood suffices.
theorem unique_section (p : X ⟶ Spec (CommRingCat.of A)) [Etale p]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ X)
    (hz : z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃! s : Spec (CommRingCat.of A) ⟶ X,
      s ≫ p = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = z := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro h
    rw [h, pow_two, Ideal.top_mul] at hI
    exact top_ne_bot hI)
  let _ : Subsingleton ↥(Spec (CommRingCat.of A)) :=
    actualSpec_subsingleton_of_nilpotent_maximalIdeal
      ((isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance)
  have hi : Function.Injective i :=
    PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of (A ⧸ I))))
  obtain ⟨k, b, hb⟩ := X.affineCover.exists_eq (z y)
  let j := X.affineCover.f k
  have hsub : Set.range z ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    exact ⟨b, hb.trans (congrArg z (hi (Subsingleton.elim (i y) (i v))))⟩
  let v := IsOpenImmersion.lift j z hsub
  have hv : v ≫ j = z := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := affine_section (j ≫ p) I hI v
    (by rw [← Category.assoc, hv, hz])
  refine ⟨t ≫ j, ⟨by rw [Category.assoc, ht], by rw [← Category.assoc, ht', hv]⟩, ?_⟩
  rintro r ⟨hr, hr'⟩
  have hsub' : Set.range r ⊆ Set.range j := by
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u (i y), ← Scheme.Hom.comp_apply]
    rw [show i ≫ r = z from hr']
    exact hsub ⟨y, rfl⟩
  let a := IsOpenImmersion.lift j r hsub'
  have ha : a ≫ j = r := IsOpenImmersion.lift_fac _ _ _
  have he : a = t := hu a ⟨by rw [← Category.assoc, ha, hr], by
    apply (cancel_mono j).mp
    rw [Category.assoc, ha, hr', hv]⟩
  exact ha.symm.trans (congrArg (· ≫ j) he)

end WP.AlgebraicGeometry.LocalArtinEtale
