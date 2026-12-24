import Papers.WP.Proof.AlgebraicGeometry.ActualSocleAffineThickening
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGlueReduction

/-! Compatibility of any two flat affine lifts of a smooth overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {A B C E : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing E]

theorem smooth_arrow (p : A →+* B) (r : A →+* C) [Smooth (sp r)]
    (a : B →+* E) (b : C →+* E) (ha : Function.Surjective a)
    (hn : IsNilpotent (RingHom.ker a)) (h : b.comp r = a.comp p) :
    ∃ f : C →+* B, f.comp r = p ∧ a.comp f = b := by
  let : Algebra A B := p.toAlgebra
  let : Algebra A C := r.toAlgebra
  let : Algebra A E := (a.comp p).toAlgebra
  let : Algebra.Smooth A C :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (inferInstance : Smooth (sp r)))
  let u : B →ₐ[A] E := ⟨a, fun _ => rfl⟩
  let v : C →ₐ[A] E := ⟨b, fun x => DFunLike.congr_fun h x⟩
  let f := Algebra.FormallySmooth.liftOfSurjective v u ha hn
  exact ⟨f.toRingHom, RingHom.ext f.commutes,
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply v u ha hn)⟩

variable {Z X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]

private theorem natural (a : Z ⟶ X) :
    sp a.appTop.hom = Z.isoSpec.inv ≫ a ≫ X.isoSpec.hom := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality, ← Scheme.isoSpec_hom,
    Iso.inv_hom_id_assoc]
  rfl

theorem exists_map {I : Ideal A} (hI : I ^ 2 = ⊥)
    {q : Z ⟶ Spec (CommRingCat.of (A ⧸ I))} {p : X ⟶ Spec (CommRingCat.of A)}
    {r : Y ⟶ Spec (CommRingCat.of A)} [Smooth r]
    {a : Z ⟶ X} {b : Z ⟶ Y}
    (ha : IsPullback a q p (sp (Ideal.Quotient.mk I)))
    (hb : IsPullback b q r (sp (Ideal.Quotient.mk I))) :
    ∃ f : X ⟶ Y, f ≫ r = p ∧ a ≫ f = b := by
  have : IsClosedImmersion (sp (Ideal.Quotient.mk I)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  have hs : Function.Surjective a.appTop.hom :=
    (isClosedImmersion_iff_isAffineHom.mp inferInstance).2 ⊤ (isAffineOpen_top _)
  have hn : IsNilpotent (RingHom.ker a.appTop.hom) := by
    have he : RingHom.ker a.appTop.hom = I.map (SocleCover.scalars p ⊤).hom :=
      Ideal.ext fun d => SocleCover.closed_equation p a I ha (isAffineOpen_top _) d
    exact ⟨2, by rw [he, ← Ideal.map_pow, hI, Ideal.map_bot]; rfl⟩
  let p' := (Spec.preimage (X.isoSpec.inv ≫ p)).hom
  let r' := (Spec.preimage (Y.isoSpec.inv ≫ r)).hom
  have hp : sp p' = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have hr : sp r' = Y.isoSpec.inv ≫ r := Spec.map_preimage _
  let : Smooth (sp r') := by rw [hr]; infer_instance
  have h : b.appTop.hom.comp r' = a.appTop.hom.comp p' := by
    apply sp_inj
    rw [sp_comp, sp_comp, hp, hr, natural, natural]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ha.w, hb.w]
  obtain ⟨f, hf, hf'⟩ := smooth_arrow p' r' _ _ hs hn h
  refine ⟨X.isoSpec.hom ≫ sp f ≫ Y.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hr, ← sp_comp, hf, hp, Iso.hom_inv_id_assoc]
  have he := congrArg sp hf'
  rw [sp_comp, natural, natural] at he
  apply (cancel_epi Z.isoSpec.inv).mp
  apply (cancel_mono Y.isoSpec.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
