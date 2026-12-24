import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Pullback of the closed subscheme of an affine ideal is the closed
subscheme of the extended ideal, with the same quotient structure. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A]

private def extendedIdealQuotientMap (I : Ideal R) (θ : R →+* A) :
    R ⧸ I →+* A ⧸ I.map θ :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map θ)).comp θ) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem θ ha)

private theorem extendedIdealQuotient_isPushout (I : Ideal R) (θ : R →+* A) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom θ)
      (CommRingCat.ofHom (extendedIdealQuotientMap I θ))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map θ))) := by
  let f := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let g := CommRingCat.ofHom θ
  let u := CommRingCat.ofHom (extendedIdealQuotientMap I θ)
  let v := CommRingCat.ofHom (Ideal.Quotient.mk (I.map θ))
  have h : f ≫ u = g ≫ v := by
    exact CommRingCat.hom_ext (RingHom.ext (fun _ => rfl))
  let d (s : PushoutCocone f g) : CommRingCat.of (A ⧸ I.map θ) ⟶ s.pt := by
    have hs : I.map θ ≤ RingHom.ker s.inr.hom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change s.inr (θ x) = 0
      have hx' : s.inl (Ideal.Quotient.mk I x) = s.inr (θ x) :=
        ConcreteCategory.congr_hom s.condition x
      rw [← hx', Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact CommRingCat.ofHom (Ideal.Quotient.lift (I.map θ) s.inr.hom
      fun x hx => RingHom.mem_ker.mp (hs hx))
  refine ⟨⟨h⟩, ⟨PushoutCocone.IsColimit.mk h d ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (ConcreteCategory.congr_hom s.condition r).symm
  · intro s
    exact CommRingCat.hom_ext (RingHom.ext (fun _ => rfl))
  · intro s m _ hr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ConcreteCategory.congr_hom hr a

/-- The genuine pullback ideal of the quotient is the kernel of the quotient
of the coefficient ring by the extended original ideal. -/
theorem actualAffineIdealQuotientBaseChange (I : Ideal R) (θ : R →+* A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap
        (Spec.map (CommRingCat.ofHom θ)) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map θ)))).ker := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f := Spec.map (CommRingCat.ofHom θ)
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map θ)))
  let : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h := (isPullback_SpecMap_of_isPushout _ _ _ _ (extendedIdealQuotient_isPushout I θ)).flip
  let e := h.isoPullback
  have he : e.hom ≫ pullback.fst f i = j := h.isoPullback_hom_fst
  change i.ker.comap f = j.ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f,
    ← he, Scheme.Hom.ker_comp_of_isIso]

end WP.AlgebraicGeometry
