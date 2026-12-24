import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Reduction of unobstructedness to flat lifts of the unmarked total space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable

variable {X : Scheme.{0}} {g n : ℕ} {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    {I : Ideal A} (hI : I ^ 2 = ⊥)
    (σ : ℂ →+* A) (ρ : A →+* ℂ) (he : ρ.comp σ = RingHom.id ℂ)
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of (A ⧸ I))) g n)
    {p : X ⟶ Spec (CommRingCat.of A)} [Flat p] [LocallyOfFiniteType p]
    {a : D.prestable.curve ⟶ X}
    (h : IsPullback a D.prestable.projection p (sp (Ideal.Quotient.mk I)))

local notation "j" => sp (Ideal.Quotient.mk I)

include hI h he in
theorem lift_family :
    ∃ (L : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
      (b : D.prestable.curve ⟶ L.prestable.curve),
      IsPullback b D.prestable.projection L.prestable.projection j ∧
      ∀ i, D.prestable.marks i ≫ b = j ≫ L.prestable.marks i := by
  let : Subsingleton ↥(Spec (CommRingCat.of A)) := Ring.KrullDimLE.subsingleton_primeSpectrum A
  obtain ⟨v, _⟩ := field_factor hI (sp ρ)
  have hj : Function.Surjective j :=
    fun _ => ⟨v (IsLocalRing.closedPoint ℂ), Subsingleton.elim _ _⟩
  let : Surjective j := (surjective_iff _).mpr hj
  let : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  let : IsClosedImmersion a :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance
  let : IsProper D.prestable.projection := D.prestable.proper
  let : IsProper (a ≫ p) := by rw [h.w]; infer_instance
  let : IsProper p := proper_of_thickening a p
  have hn : HasActualNodalFieldFibres p := fun _ _ y => (lift_fibres hI D h y).some.nodal
  choose t ht hm hs using lift_mark hI σ ρ he D h
  let E : PointedPrestableFamily (Spec (CommRingCat.of A)) g n :=
    { curve := X
      projection := p
      proper := inferInstance
      flat := inferInstance
      lfp := inferInstance
      connected := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y =>
        (actualStableScalarModel_prestableFieldFibre_at_image D j p hn h.flip.isoPullback
          h.flip.isoPullback_hom_fst y (hj _)).1⟩
      reduced := geometricallyReduced_of_actualNodalFieldFibres p hn
      geometricFibres := fun _ _ y => (lift_fibres hI D h y).some
      marks := t
      section_eq := ht
      disjoint := by
        intro i k hik
        apply Set.disjoint_left.mpr
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hj x
        obtain ⟨y, rfl⟩ := hj y
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hm, ← hm,
          Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hy
        exact Set.disjoint_left.mp (D.prestable.disjoint hik) ⟨x, rfl⟩
          ⟨y, a.isClosedEmbedding.injective hy⟩
      smoothMarks := fun i => (hs i).some }
  have hE : HasFiniteGeometricAutomorphisms E := fun _ _ _ y =>
    actualStableScalarModel_finiteMarkedAutomorphisms_at_image D j p h.flip.isoPullback
      h.flip.isoPullback_hom_fst t ht (fun i => by rw [h.flip.isoPullback_hom_snd, hm]) y (hj _)
  exact ⟨⟨E, hE⟩, a, h, hm⟩

/-- No lifts of markings or properness, separatedness, finiteness of automorphisms
or geometric conditions are needed on the thickening. -/
theorem Unobstructed.of_flat_lifts
    (lift : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
      (s : ℂ →+* R) (r : R →+* ℂ), r.comp s = RingHom.id ℂ →
      ∀ x : R, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal R →
        (∀ b ∈ IsLocalRing.maximalIdeal R, b * x = 0) →
        ∀ F : StableMarkedCurveFamily (Spec (CommRingCat.of (R ⧸ Ideal.span {x}))) g n,
          ∃ (Z : Scheme.{0}) (f : Z ⟶ Spec (CommRingCat.of R)) (i : F.prestable.curve ⟶ Z),
            Flat f ∧ LocallyOfFiniteType f ∧
            IsPullback i F.prestable.projection f (sp (Ideal.Quotient.mk (Ideal.span {x})))) :
    Unobstructed g n := by
  intro R _ _ _ s r hrs x hx hm hk F
  obtain ⟨Z, f, i, hf, ht, hi⟩ := lift s r hrs x hx hm hk F
  have hsq : (Ideal.span ({x} : Set R)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, hk x hm]
  exact lift_family hsq s r hrs F hi

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
