import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalRefinementScalarChange

/-! Replacing an actual framed affine presentation by its canonical
restriction preserves the normalizing coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B]

/-- Restriction to the same affine coefficient ring, in its actual tensor
presentation, carries the original fundamental map by the tensor unit. -/
theorem extensionFundamental_sameRing (L : ActualRelativeAffineCanonicalLine R B) :
    (TensorProduct.lid B L.coefficientModule).toLinearMap.comp (L.extensionFundamental (T := B)) =
      L.fundamental := by
  apply LinearMap.ext_on_range (span_range_derivation R B)
  intro b
  change (TensorProduct.lid B L.coefficientModule)
    (AlgebraTensorModule.lTensor B B L.fundamental
      ((tensorKaehlerEquivOfFormallyEtale R B B).symm (D R B b))) = L.fundamental (D R B b)
  have h := tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R B B b
  rw [show algebraMap B B b = b from rfl] at h
  rw [h]
  change (1 : B) • L.fundamental (D R B b) = L.fundamental (D R B b)
  rw [one_smul]

/-- Comparing an actual affine presentation to its genuine restriction
in the transported frame gives the identity coefficient on that ring. -/
theorem extensionTransition_affineRestriction_one (L : ActualRelativeAffineCanonicalLine R A)
    (e : A ≃ₗ[A] L.coefficientModule) :
    L.extensionTransition (T := B) (L.affineRestriction (T := B)) e
      (extensionFrame (T := B) e ≪≫ₗ (L.affineRestrictionIso (T := B)).val) = 1 := by
  let N := L.affineRestriction (T := B)
  let t := L.affineRestrictionIso (T := B)
  let u := TensorProduct.lid B N.coefficientModule
  let fr := extensionFrame (T := B) e
  let fr' := fr ≪≫ₗ t.val
  let C := (L.extensionCompare (T := B) N).val
  have hC : C = t.val ≪≫ₗ u.symm := by
    apply LinearEquiv.toLinearMap_injective
    apply L.extensionFundamental_comp_injective (extensionFrame (T := B) fr')
    apply LinearMap.ext
    intro ω
    have hp := DFunLike.congr_fun (L.extensionCompare (T := B) N).property ω
    change C (L.extensionFundamental (T := B) ω) = N.extensionFundamental (T := B) ω at hp
    change C (L.extensionFundamental (T := B) ω) =
      u.symm (t.val (L.extensionFundamental (T := B) ω))
    rw [hp]
    apply u.injective
    rw [LinearEquiv.apply_symm_apply]
    have hu : u (N.extensionFundamental (T := B) ω) = N.fundamental ω :=
      DFunLike.congr_fun (extensionFundamental_sameRing N) ω
    have ht := DFunLike.congr_fun t.property ((tensorKaehlerEquivOfFormallyEtale R A B).symm ω)
    change t.val (L.extensionFundamental (T := B) ω) =
      N.fundamental (tensorKaehlerEquivOfFormallyEtale R A B
        ((tensorKaehlerEquivOfFormallyEtale R A B).symm ω)) at ht
    rw [LinearEquiv.apply_symm_apply] at ht
    exact hu.trans ht.symm
  apply Units.ext
  change (extensionFrame (T := B) fr').symm (C (fr 1)) = (1 : B)
  apply (extensionFrame (T := B) fr').injective
  rw [LinearEquiv.apply_symm_apply, hC, LinearEquiv.trans_apply, extensionFrame_apply]
  apply u.injective
  rw [LinearEquiv.apply_symm_apply]
  change t.val (fr 1) = (1 : B) • fr' 1
  rw [one_smul]
  rfl

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
