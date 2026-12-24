import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleAffine

/-! Detection of étale morphisms of locally finite type complex schemes
by the one-dimensional small extension criterion with residue field ℂ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of ℂ))

theorem restriction (h : Condition p q) (i : Z ⟶ X) [IsOpenImmersion i] :
    Condition (i ≫ p) q := by
  intro A _ _ _ σ ρ he x hx hxm hk s hs z hz
  let I := Ideal.span ({x} : Set A)
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h σ ρ he x hx hxm hk s hs (z ≫ i)
    ((Category.assoc _ _ _).trans hz)
  have hI : I ≤ IsLocalRing.maximalIdeal A :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  let _ : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hI.trans_lt (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let _ : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let w : Spec (CommRingCat.of (A ⧸ I)) := IsLocalRing.closedPoint _
  have hr : Set.range t ⊆ Set.range i := by
    let _ : Subsingleton (Spec (CommRingCat.of A)) :=
      Ring.KrullDimLE.subsingleton_primeSpectrum A
    rintro _ ⟨y, rfl⟩
    refine ⟨z w, ?_⟩
    rw [Subsingleton.elim y (j w)]
    exact congrArg (fun f : Spec (CommRingCat.of (A ⧸ I)) ⟶ X => f w) ht'.symm
  let v := IsOpenImmersion.lift i t hr
  have hv : v ≫ i = t := IsOpenImmersion.lift_fac _ _ _
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, hv, ht]
  · apply (cancel_mono i).mp
    rw [Category.assoc, hv, ht']
  · intro u hU
    apply (cancel_mono i).mp
    rw [hv]
    exact hu (u ≫ i) ⟨(Category.assoc _ _ _).trans hU.1,
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) hU.2)⟩

theorem baseChange (h : Condition p q) (g : Z ⟶ Y) :
    Condition (pullback.snd p g) (g ≫ q) := by
  intro A _ _ _ σ ρ he x hx hxm hk s hs z hz
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h σ ρ he x hx hxm hk (s ≫ g)
    ((Category.assoc _ _ _).trans hs) (z ≫ pullback.fst p g)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.assoc])
  refine ⟨pullback.lift t s ht, ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ht']
    · rw [Category.assoc, pullback.lift_snd, hz]
  · intro u hU
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hu (u ≫ pullback.fst p g)
        ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hU.1],
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst p g) hU.2)⟩
    · rw [pullback.lift_snd, hU.1]

private theorem over_affine {B : CommRingCat.{0}}
    (p : X ⟶ Spec B) (q : Spec B ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType q] [LocallyOfFiniteType p] (h : Condition p q) : Etale p := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) X.affineCover).mpr
  intro i
  exact affine (X.affineCover.f i ≫ p) q (restriction p q h _)

/-- For locally finite type complex schemes, unique lifting along the one-dimensional
small extensions of local Artin complex algebras with residue ℂ suffices for étaleness. -/
theorem etale [LocallyOfFiniteType q] [LocallyOfFiniteType p] (h : Condition p q) :
    Etale p := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) Y.affineCover).mpr
  intro i
  exact over_affine (pullback.snd p (Y.affineCover.f i)) (Y.affineCover.f i ≫ q)
    (baseChange p q h _)

end WP.AlgebraicGeometry.LocalArtinEtale
