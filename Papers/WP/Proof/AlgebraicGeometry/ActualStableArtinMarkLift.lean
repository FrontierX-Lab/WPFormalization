import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinProper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Lifting each ordered section into the smooth locus of a lifted curve. -/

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
theorem lift_mark (i : Fin n) :
    ∃ t : Spec (CommRingCat.of A) ⟶ X, t ≫ p = 𝟙 _ ∧
      D.prestable.marks i ≫ a = j ≫ t ∧ Nonempty (SmoothSectionNeighbourhood p t) := by
  let : Subsingleton ↥(Spec (CommRingCat.of A)) := Ring.KrullDimLE.subsingleton_primeSpectrum A
  let : LocallyOfFinitePresentation p := inferInstance
  obtain ⟨v, hv⟩ := field_factor hI (sp ρ)
  have hu : (v ≫ j) ≫ sp σ = 𝟙 _ := by
    rw [hv, ← sp_comp, he]
    exact Spec.map_id _
  let E := cartesianStableFamily D v
  let e := (IsPullback.of_hasPullback D.prestable.projection v).paste_horiz h
  let z := D.prestable.marks i ≫ a
  let U := p.smoothLocus
  have hi : Function.Injective j :=
    PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hr : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [show y = v (IsLocalRing.closedPoint ℂ) from hi (Subsingleton.elim _ _)]
    have hw : E.prestable.marks i ≫ pullback.fst D.prestable.projection v ≫ a = v ≫ z := by
      change cartesianMarks _ _ _ D.prestable.section_eq i ≫ _ = _
      rw [← Category.assoc, cartesianMarks_fst, Category.assoc]
    rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]
    exact PencilGrad.smooth_mark (sp σ) hu e (E.prestable.smoothMarks i)
  let b := IsOpenImmersion.lift U.ι z hr
  have hb : b ≫ U.ι = z := IsOpenImmersion.lift_fac _ _ _
  let : Smooth (U.ι ≫ p) := smoothLocus_openRestriction_smooth p
  obtain ⟨s, hs, ht⟩ := lift_smooth_section (U.ι ≫ p) I hI b (by
    rw [← Category.assoc, hb, show z = _ from rfl, Category.assoc, h.w, ← Category.assoc,
      D.prestable.section_eq, Category.id_comp])
  exact ⟨s ≫ U.ι, (Category.assoc _ _ _).trans hs, by rw [← Category.assoc, ht, hb],
    ⟨⟨_, U.ι, s, rfl⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
