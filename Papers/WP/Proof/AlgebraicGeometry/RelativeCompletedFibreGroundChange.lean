import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleGroundCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeCoefficientEquiv

/-! The actual completed fibre model transports along an isomorphism of its field ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

variable {K L : Type u} [Field K] [Field L] {X Y : Scheme.{u}}

/-- Changing the ground field morphism composes the actual completed-stalk scalar map. -/
theorem groundCompletedStalkScalar_changeGround (p : X ⟶ Spec (CommRingCat.of L))
    (a : K →+* L) (x : X) :
    groundCompletedStalkScalar (p ≫ Spec.map (CommRingCat.ofHom a)) x =
      (groundCompletedStalkScalar p x).comp a := by
  have h : Spec.preimage (X.fromSpecStalk x ≫ (p ≫ Spec.map (CommRingCat.ofHom a))) =
      CommRingCat.ofHom a ≫ Spec.preimage (X.fromSpecStalk x ≫ p) := by
    apply Spec.map_inj.mp
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]
  have hStalk : groundStalkScalar (p ≫ Spec.map (CommRingCat.ofHom a)) x = (groundStalkScalar p x).comp a :=
    congrArg CommRingCat.Hom.hom h
  rw [groundCompletedStalkScalar, groundCompletedStalkScalar, hStalk, RingHom.comp_assoc]

/-- A split completed fibre model over a field stays the same original split node after comparison over an isomorphic ground. -/
theorem splitNodeCompletedStalkModel_changeGround (p : X ⟶ Spec (CommRingCat.of L))
    (q : Y ⟶ Spec (CommRingCat.of K)) (e : X ≅ Y) (a : K ≃+* L) (x : X)
    (hGround : e.hom ≫ q = p ≫ Spec.map a.toCommRingCatIso.hom)
    [IsNoetherianRing (Y.presheaf.stalk (e.hom x))] :
    letI := (groundCompletedStalkScalar p x).toAlgebra
    letI := (groundCompletedStalkScalar q (e.hom x)).toAlgebra
    Nonempty (SplitNodeFormalRing L ≃ₐ[L]
      AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)) →
    Nonempty (SplitNodeFormalRing K ≃ₐ[K]
      AdicCompletion (maximalIdeal (Y.presheaf.stalk (e.hom x))) (Y.presheaf.stalk (e.hom x))) := by
  intro hModel
  let : Algebra L (AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)) :=
    (groundCompletedStalkScalar p x).toAlgebra
  let : Algebra K (AdicCompletion (maximalIdeal (Y.presheaf.stalk (e.hom x))) (Y.presheaf.stalk (e.hom x))) :=
    (groundCompletedStalkScalar q (e.hom x)).toAlgebra
  let : Etale e.hom := inferInstance
  have hres : Function.Surjective (ResidueField.map (e.hom.stalkMap x).hom) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.residueFieldMap x)).2
  let E := relativeEtaleStalkCompletionEquiv e.hom x hres
  obtain ⟨F⟩ := hModel
  let G := (splitNodeFormalRing_coeffEquiv a).trans (F.toRingEquiv.trans E.symm)
  refine ⟨AlgEquiv.ofRingEquiv (f := G) (fun c => ?_)⟩
  apply E.injective
  change E (E.symm (F (splitNodeFormalRing_coeffEquiv a (Ideal.Quotient.mk _ (MvPowerSeries.C c))))) =
    E (groundCompletedStalkScalar q (e.hom x) c)
  rw [RingEquiv.apply_symm_apply, splitNodeFormalRing_coeffEquiv_mk_C]
  have hF : F (Ideal.Quotient.mk _ (MvPowerSeries.C (a c))) = groundCompletedStalkScalar p x (a c) := F.commutes (a c)
  rw [hF, show E (groundCompletedStalkScalar q (e.hom x) c) = groundCompletedStalkScalar (e.hom ≫ q) x c from
    relativeEtaleStalkCompletionEquiv_ground e.hom q x hres c, hGround]
  change groundCompletedStalkScalar p x (a c) =
    groundCompletedStalkScalar (p ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) x c
  exact (RingHom.congr_fun (groundCompletedStalkScalar_changeGround p a.toRingHom x) c).symm

end WP.AlgebraicGeometry
