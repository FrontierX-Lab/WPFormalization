import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCoverKernel

/-! Affine pullback and kernel conditions for a quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

abbrev sp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (I : Ideal A) (f : A →+* B) (g : B →+* C) (u : A ⧸ I →+* C)

theorem quotient_pullback (e : g.comp f = u.comp (Ideal.Quotient.mk I))
    (hs : Function.Surjective g) (hk : ∀ b, g b = 0 ↔ b ∈ I.map f) :
    IsPullback (sp g) (sp u) (sp f) (sp (Ideal.Quotient.mk I)) := by
  let a := CommRingCat.ofHom f
  let b := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let c := CommRingCat.ofHom g
  let d := CommRingCat.ofHom u
  have w : a ≫ c = b ≫ d := CommRingCat.hom_ext e
  have h (s : PushoutCocone a b) : RingHom.ker g ≤ RingHom.ker s.inl.hom := by
    rw [show RingHom.ker g = I.map f by ext z; exact hk z]
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change s.inl (f x) = 0
    have hx' : s.inl (f x) = s.inr (Ideal.Quotient.mk I x) :=
      ConcreteCategory.congr_hom s.condition x
    rw [hx', Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let l (s : PushoutCocone a b) : CommRingCat.of C ⟶ s.pt :=
    CommRingCat.ofHom (RingHom.liftOfSurjective g hs ⟨s.inl.hom, h s⟩)
  have hl (s : PushoutCocone a b) (z : B) : l s (g z) = s.inl z :=
    RingHom.liftOfSurjective_comp_apply _ _ _ z
  apply isPullback_SpecMap_of_isPushout a b c d
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w l ?_ ?_ ?_⟩⟩
  · exact fun s => CommRingCat.hom_ext (RingHom.ext (hl s))
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change l s (u (Ideal.Quotient.mk I y)) = s.inr _
    have hy : g (f y) = u (Ideal.Quotient.mk I y) := DFunLike.congr_fun e y
    rw [← hy, hl]
    exact ConcreteCategory.congr_hom s.condition y
  · intro s t h₁ _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨y, rfl⟩ := hs z
    exact (ConcreteCategory.congr_hom h₁ y).trans (hl s y).symm

theorem quotient_properties
    (H : IsPullback (sp g) (sp u) (sp f) (sp (Ideal.Quotient.mk I))) :
    Function.Surjective g ∧ ∀ b, g b = 0 ↔ b ∈ I.map f := by
  let _ : IsClosedImmersion (sp (Ideal.Quotient.mk I)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hc : IsClosedImmersion (sp g) := MorphismProperty.of_isPullback H.flip inferInstance
  have h : IsPullback (CommRingCat.ofHom g).op (CommRingCat.ofHom u).op
      (CommRingCat.ofHom f).op (CommRingCat.ofHom (Ideal.Quotient.mk I)).op :=
    IsPullback.of_map_of_faithful Scheme.Spec H
  refine ⟨?_, SocleCover.quotient_kernel I _ _ h.unop.flip⟩
  intro z
  obtain ⟨t, ht⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (sp g)).2
    ((Scheme.ΓSpecIso _).inv z)
  refine ⟨(Scheme.ΓSpecIso _).hom t, ?_⟩
  change ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom g) t = z
  rw [← Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso _).hom ((sp g).appTop t) = z
  rw [ht]
  exact (Scheme.ΓSpecIso (CommRingCat.of C)).commRingCatIsoToRingEquiv.apply_symm_apply z

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
