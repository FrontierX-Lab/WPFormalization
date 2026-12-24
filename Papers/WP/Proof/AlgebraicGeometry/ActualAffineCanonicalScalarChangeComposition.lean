import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalRefinementScalarChange

/-! Composition of normalized scalar comparisons for the original
canonical coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R S T A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]
  [CommRing B] [CommRing C] [Algebra R A] [Algebra S B] [Algebra T C] [Algebra A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  {L : ActualRelativeAffineCanonicalLine R A} {M : ActualRelativeAffineCanonicalLine S B}
  {N : ActualRelativeAffineCanonicalLine T C}

/-- Successive coefficient comparisons give one comparison over the
composite scalar map, by tensor cancellation. -/
def composeScalarChangeCoefficient
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule) :
    C ⊗[A] L.coefficientModule ≃ₗ[C] N.coefficientModule :=
  (AlgebraTensorModule.cancelBaseChange A B C C L.coefficientModule).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl C C) e ≪≫ₗ d

/-- The composite comparison applies the first comparison with original
coefficient one and then applies the second comparison. -/
theorem composeScalarChangeCoefficient_tmul
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule)
    (c : C) (a : L.coefficientModule) :
    composeScalarChangeCoefficient e d (c ⊗ₜ[A] a) =
      d (c ⊗ₜ[B] e (1 ⊗ₜ[A] a)) := by
  simp only [composeScalarChangeCoefficient, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]

/-- The composite affine scalar comparison transports the original
normalized frame to the frame obtained by successive transport. -/
theorem composeScalarChangeCoefficient_frame_one
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule)
    (frame : A ≃ₗ[A] L.coefficientModule) :
    (extensionFrame (T := C) frame ≪≫ₗ composeScalarChangeCoefficient e d) 1 =
      (extensionFrame (T := C) (extensionFrame (T := B) frame ≪≫ₗ e) ≪≫ₗ d) 1 := by
  simp only [LinearEquiv.trans_apply, extensionFrame_apply, composeScalarChangeCoefficient_tmul]

variable [Algebra R S] [Algebra S T] [Algebra R T] [Algebra R B] [Algebra R C] [Algebra S C]
  [IsScalarTower R S B] [IsScalarTower R A B] [IsScalarTower S T C] [IsScalarTower S B C]
  [IsScalarTower R T C] [IsScalarTower R A C]
  [Algebra.IsPushout R S A B] [Algebra.IsPushout S T B C] [Algebra.IsPushout R T A C]

/-- Composing the normalized affine scalar comparisons preserves the
original fundamental map under the composite ground change. -/
theorem composeScalarChangeCoefficient_preservesFundamental
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule)
    (he : PreservesBaseChangedFundamental L M e) (hd : PreservesBaseChangedFundamental M N d) :
    PreservesBaseChangedFundamental L N (composeScalarChangeCoefficient e d) := by
  apply preservesBaseChangedFundamental_of_derivatives
  intro a
  have h₁ : e ((1 : B) ⊗ₜ[A] L.fundamental (D R A a)) =
      M.fundamental (D S B (algebraMap A B a)) := by
    have h := DFunLike.congr_fun he ((1 : B) ⊗ₜ[A] D R A a)
    change e ((1 : B) ⊗ₜ[A] L.fundamental (D R A a)) =
      M.fundamental (tensorKaehlerEquiv R S A B ((1 : B) ⊗ₜ[A] D R A a)) at h
    simpa only [tensorKaehlerEquiv_tmul_D, one_smul] using h
  have h₂ : d ((1 : C) ⊗ₜ[B] M.fundamental (D S B (algebraMap A B a))) =
      N.fundamental (D T C (algebraMap A C a)) := by
    have h := DFunLike.congr_fun hd ((1 : C) ⊗ₜ[B] D S B (algebraMap A B a))
    change d ((1 : C) ⊗ₜ[B] M.fundamental (D S B (algebraMap A B a))) =
      N.fundamental (tensorKaehlerEquiv S T B C ((1 : C) ⊗ₜ[B] D S B (algebraMap A B a))) at h
    simpa only [tensorKaehlerEquiv_tmul_D, one_smul, ← IsScalarTower.algebraMap_apply A B C] using h
  rw [composeScalarChangeCoefficient_tmul, h₁, h₂]

variable {P : ActualRelativeAffineCanonicalLine T C}

/-- The direct and successive normalized scalar comparisons agree after
the actual canonical comparison of their target presentations. -/
theorem compare_direct_composeScalarChange
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule)
    (q : C ⊗[A] L.coefficientModule ≃ₗ[C] P.coefficientModule)
    (he : PreservesBaseChangedFundamental L M e) (hd : PreservesBaseChangedFundamental M N d)
    (hq : PreservesBaseChangedFundamental L P q) (frame : A ≃ₗ[A] L.coefficientModule) :
    q ≪≫ₗ (compare P N).val = composeScalarChangeCoefficient e d := by
  let ed := composeScalarChangeCoefficient e d
  have hL : (compare L L).val = LinearEquiv.refl A L.coefficientModule := by
    apply LinearEquiv.toLinearMap_injective
    apply L.fundamental_comp_injective frame
    exact (compare L L).property
  have h := compare_scalarBaseChange q ed hq
    (composeScalarChangeCoefficient_preservesFundamental e d he hd)
    (extensionFrame (T := C) frame ≪≫ₗ ed)
  rw [hL, AlgebraTensorModule.congr_refl, LinearEquiv.refl_trans] at h
  exact h

/-- The normalized frame obtained by successive scalar changes gives
coefficient one against the directly transported frame. -/
theorem compare_direct_composeScalarChange_frame_one
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (d : C ⊗[B] M.coefficientModule ≃ₗ[C] N.coefficientModule)
    (q : C ⊗[A] L.coefficientModule ≃ₗ[C] P.coefficientModule)
    (he : PreservesBaseChangedFundamental L M e) (hd : PreservesBaseChangedFundamental M N d)
    (hq : PreservesBaseChangedFundamental L P q) (frame : A ≃ₗ[A] L.coefficientModule) :
    let u := extensionFrame (T := C) frame ≪≫ₗ q
    let v := extensionFrame (T := C) (extensionFrame (T := B) frame ≪≫ₗ e) ≪≫ₗ d
    v.symm ((compare P N).val (u 1)) = 1 := by
  intro u v
  have h := DFunLike.congr_fun (compare_direct_composeScalarChange e d q he hd hq frame)
    (extensionFrame (T := C) frame 1)
  have hv : (compare P N).val (u 1) = v 1 :=
    h.trans (composeScalarChangeCoefficient_frame_one e d frame)
  rw [hv, LinearEquiv.symm_apply_apply]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
