import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension

/-! The actual affine comparisons of framed original line modules give
units whose multiplication and restriction are detected by the same
fundamental differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A B C T U : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [CommRing T] [CommRing U] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U]
  [Algebra A T] [Algebra B T] [Algebra C T] [Algebra A U] [Algebra B U] [Algebra T U]
  [IsScalarTower R A T] [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R A U] [IsScalarTower R B U] [IsScalarTower R T U]
  [IsScalarTower A T U] [IsScalarTower B T U]
  [Algebra.Etale A T] [Algebra.Etale B T] [Algebra.Etale C T]
  [Algebra.Etale A U] [Algebra.Etale B U] [Algebra.Etale T U]


/-- A frame on the original module extends to the same frame over the
actual coefficient ring. -/
def extensionFrame {M : Type} [AddCommGroup M] [Module A M] (e : A ≃ₗ[A] M) :
    T ≃ₗ[T] T ⊗[A] M :=
  (TensorProduct.AlgebraTensorModule.rid A T T).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e

omit [Algebra.Etale A T] in
@[simp] theorem extensionFrame_apply {M : Type} [AddCommGroup M] [Module A M]
    (e : A ≃ₗ[A] M) (t : T) : extensionFrame (T := T) e t = t ⊗ₜ[A] e 1 := by
  simp [extensionFrame]

/-- The original affine comparison preserves composition on the same
coefficient ring. -/
theorem extensionCompare_trans (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B) (N : ActualRelativeAffineCanonicalLine R C)
    (e : C ≃ₗ[C] N.coefficientModule) :
    (L.extensionCompare (T := T) M).val ≪≫ₗ (M.extensionCompare (T := T) N).val =
      (L.extensionCompare (T := T) N).val := by
  let g := L.extensionCompare (T := T) M
  let f := M.extensionCompare (T := T) N
  let h := L.extensionCompare (T := T) N
  apply LinearEquiv.toLinearMap_injective
  apply L.extensionFundamental_comp_injective (extensionFrame (T := T) e)
  apply LinearMap.ext
  intro ω
  change f.val (g.val (L.extensionFundamental (T := T) ω)) =
    h.val (L.extensionFundamental (T := T) ω)
  rw [show g.val (L.extensionFundamental (T := T) ω) = _ from DFunLike.congr_fun g.property ω,
    show f.val (M.extensionFundamental (T := T) ω) = _ from DFunLike.congr_fun f.property ω]
  exact (DFunLike.congr_fun h.property ω).symm

/-- The comparison of the same exact affine line is the identity on its
literal coefficient extension. -/
theorem extensionCompare_refl (L : ActualRelativeAffineCanonicalLine R A)
    (e : A ≃ₗ[A] L.coefficientModule) :
    (L.extensionCompare (T := T) L).val = LinearEquiv.refl T (T ⊗[A] L.coefficientModule) := by
  let g := L.extensionCompare (T := T) L
  apply LinearEquiv.toLinearMap_injective
  apply L.extensionFundamental_comp_injective (extensionFrame (T := T) e)
  apply LinearMap.ext
  intro ω
  exact DFunLike.congr_fun g.property ω

/-- The geometric affine comparison, expressed in the two module frames. -/
def framedExtensionCompare (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule) : T ≃ₗ[T] T :=
  extensionFrame (T := T) e ≪≫ₗ (L.extensionCompare (T := T) M).val ≪≫ₗ
    (extensionFrame (T := T) f).symm

private theorem unitFrame_value (a : T ≃ₗ[T] T) (r : T) : a r = r * a 1 := by
  have h := a.map_smul r (1 : T)
  simpa only [smul_eq_mul, mul_one] using h

/-- The original coefficient of a unit-line isomorphism is an actual unit. -/
def linearFrameCoefficient (a : T ≃ₗ[T] T) : Tˣ where
  val := a 1
  inv := a.symm 1
  val_inv := by
    simpa only [unitFrame_value a.symm (a 1)] using a.symm_apply_apply 1
  inv_val := by
    simpa only [unitFrame_value a (a.symm 1)] using a.apply_symm_apply 1

/-- Composition of actual unit frames multiplies their original units. -/
theorem linearFrameCoefficient_trans (a b : T ≃ₗ[T] T) :
    linearFrameCoefficient (a ≪≫ₗ b) = linearFrameCoefficient a * linearFrameCoefficient b := by
  apply Units.ext
  change b (a 1) = a 1 * b 1
  exact unitFrame_value b _

/-- The underlying scalar of the actual transition on the original
coefficient ring. -/
def extensionTransition (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule) : Tˣ :=
  linearFrameCoefficient (L.framedExtensionCompare (T := T) M e f)

/-- Composing the actual framed comparisons reproduces the original triple
comparison on the same literal coefficient ring. -/
theorem extensionTransition_trans (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B) (N : ActualRelativeAffineCanonicalLine R C)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule)
    (g : C ≃ₗ[C] N.coefficientModule) :
    L.extensionTransition (T := T) M e f * M.extensionTransition (T := T) N f g =
      L.extensionTransition (T := T) N e g := by
  unfold extensionTransition
  rw [← linearFrameCoefficient_trans]
  congr 1
  unfold framedExtensionCompare
  rw [← L.extensionCompare_trans (T := T) M N g]
  apply LinearEquiv.ext
  intro t
  simp

/-- The diagonal transition is the unit on the actual extension. -/
theorem extensionTransition_refl (L : ActualRelativeAffineCanonicalLine R A)
    (e : A ≃ₗ[A] L.coefficientModule) : L.extensionTransition (T := T) L e e = 1 := by
  apply Units.ext
  let frame := extensionFrame (T := T) e
  change frame.symm ((L.extensionCompare (T := T) L).val (frame 1)) = 1
  rw [L.extensionCompare_refl (T := T) e]
  exact frame.symm_apply_apply 1

/-- The exact comparison of the two frames restricts along the original
coefficient-ring extension, with the same original unit. -/
theorem extensionTransition_restrict (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule) :
    algebraMap T U (L.extensionTransition (T := T) M e f : T) =
      (L.extensionTransition (T := U) M e f : U) := by
  let lT := extensionFrame (T := T) e
  let rT := extensionFrame (T := T) f
  let lU := extensionFrame (T := U) e
  let rU := extensionFrame (T := U) f
  let cT := (L.extensionCompare (T := T) M).val
  let cU := (L.extensionCompare (T := U) M).val
  let t := rT.symm (cT (lT 1))
  have ht : cT (lT 1) = rT t := (rT.apply_symm_apply _).symm
  have h := DFunLike.congr_fun (L.extensionCompare_cancelBaseChange (T := T) M rU)
    ((1 : U) ⊗ₜ[T] lT 1)
  change cU (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule
      ((1 : U) ⊗ₜ[T] lT 1)) =
    TensorProduct.AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule
      ((1 : U) ⊗ₜ[T] cT (lT 1)) at h
  rw [ht] at h
  simp only [lT, rT, extensionFrame_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    Algebra.smul_def, mul_one, map_one] at h
  have hU : cU (lU 1) = rU (algebraMap T U t) := by
    simpa only [lU, rU, extensionFrame_apply] using h
  change algebraMap T U t = rU.symm (cU (lU 1))
  rw [hU, rU.symm_apply_apply]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
