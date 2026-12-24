import Papers.WP.Proof.AlgebraicGeometry.ActualFlatGenericFieldLocalization

/-! A generic logarithmic differential has a uniquely determined comparison
coefficient in a given source frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct nonZeroDivisors
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V A B L : Type} [CommRing V] [CommRing A] [CommRing B] [Field L]
    [Algebra V A] [Algebra V B] [Algebra A L] [Algebra B L] [Algebra V L]
    [IsScalarTower V A L] [IsScalarTower V B L]

/-- Extend a given coefficient map on relative differentials to the generic field. -/
def actualGenericDerivative (L : Type) [Field L] [Algebra A L] [Algebra V L]
    [IsScalarTower V A L] [Algebra.FormallyEtale A L] (f : Ω[A⁄V] →ₗ[A] A) :
    Ω[L⁄V] →ₗ[L] L :=
  (AlgebraTensorModule.rid A L L).toLinearMap.comp
    ((AlgebraTensorModule.lTensor L L f).comp
      (tensorKaehlerEquivOfFormallyEtale V A L).symm.toLinearMap)

theorem actualGenericDerivative_apply [Algebra.FormallyEtale A L]
    (f : Ω[A⁄V] →ₗ[A] A) (a : A) :
    actualGenericDerivative L f (D V L (algebraMap A L a)) = algebraMap A L (f (D V A a)) := by
  unfold actualGenericDerivative
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,AlgebraTensorModule.lTensor_tmul,
    AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]

/-- The source Kähler frame becomes a basis of the generic differential line. -/
def actualGenericDerivativeEquiv (L : Type) [Field L] [Algebra B L] [Algebra V L]
    [IsScalarTower V B L] [Algebra.FormallyEtale B L] (e : Ω[B⁄V] ≃ₗ[B] B) :
    Ω[L⁄V] ≃ₗ[L] L :=
  (tensorKaehlerEquivOfFormallyEtale V B L).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl L L) e ≪≫ₗ AlgebraTensorModule.rid B L L

theorem actualGenericDerivativeEquiv_apply [Algebra.FormallyEtale B L]
    (e : Ω[B⁄V] ≃ₗ[B] B) (b : B) :
    actualGenericDerivativeEquiv L e (D V L (algebraMap B L b)) =
      algebraMap B L (e (D V B b)) := by
  unfold actualGenericDerivativeEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.congr_tmul,
    AlgebraTensorModule.rid_tmul, LinearEquiv.refl_apply, Algebra.smul_def, mul_one]

private theorem compare {M : Type} [AddCommGroup M] [Module L M]
    (e : M ≃ₗ[L] L) (f : M →ₗ[L] L) (hf : ∃ x, f x ≠ 0) :
    ∃! z : L, ∀ x, e x = z * f x := by
  let v := e.symm 1
  have h (x : M) : f x = e x * f v := by
    have hu : e x • v = x := by
      apply e.injective
      rw [map_smul,show e v = 1 from e.apply_symm_apply _,smul_eq_mul,mul_one]
    exact (congrArg f hu.symm).trans (map_smul f _ _)
  have hn : f v ≠ 0 := by
    obtain ⟨x,hx⟩ := hf
    intro he
    exact hx (by rw [h x,he,mul_zero])
  refine ⟨(f v)⁻¹,fun x => ?_,fun z hz => ?_⟩
  · rw [h x,mul_left_comm,inv_mul_cancel₀ hn,mul_one]
  · have he : z * f v = 1 := (hz v).symm.trans (e.apply_symm_apply _)
    exact eq_inv_of_mul_eq_one_left he

variable [Algebra.EssFiniteType V A] [IsFractionRing B L]

/-- For the original relative canonical presentation, a generic comparison
coefficient exists with no assumed differential identity. -/
theorem actualGenericLogarithmicCoefficient_exists
    (M : Submonoid A) [IsLocalization M L]
    (C : ActualRelativeAffineCanonicalLine V A) (e : A ≃ₗ[A] C.coefficientModule)
    (q : Ω[B⁄V] ≃ₗ[B] B) (φ : A →+* B)
    (hφ : ∀ a, algebraMap B L (φ a) = algebraMap A L a)
    (t : A) (ht : algebraMap A L t ≠ 0) :
    ∃! z : L, ∀ a, algebraMap B L (q (D V B (φ a))) = z * algebraMap B L
      (φ (t * actualCanonicalFrameDerivative C e a)) := by
  let _ : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization B⁰
  let _ : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization M
  let f := e.symm.toLinearMap.comp C.fundamental
  let H := actualGenericDerivative L f
  let J := algebraMap A L t • H
  have hg (a : A) : J (D V L (algebraMap A L a)) =
      algebraMap B L (φ (t * actualCanonicalFrameDerivative C e a)) := by
    rw [hφ,map_mul]
    change algebraMap A L t * actualGenericDerivative L f (D V L (algebraMap A L a)) = _
    rw [actualGenericDerivative_apply]
    rfl
  obtain ⟨a,ha⟩ := actualCanonicalFrameDerivative_nonzeroAtGeneric (L := L) C e M
  have hne : algebraMap B L (φ (t * actualCanonicalFrameDerivative C e a)) ≠ 0 := by
    rw [hφ,map_mul]
    exact mul_ne_zero ht ha
  have hJ : ∃ x, J x ≠ 0 := ⟨D V L (algebraMap A L a),by rw [hg]; exact hne⟩
  obtain ⟨z,hz,_⟩ := compare (actualGenericDerivativeEquiv L q) J hJ
  have he (r : A) : algebraMap B L (q (D V B (φ r))) = z * algebraMap B L
      (φ (t * actualCanonicalFrameDerivative C e r)) := by
    rw [← actualGenericDerivativeEquiv_apply, hφ, hz, hg]
  exact ⟨z,he,fun u hu => mul_right_cancel₀ hne ((hu a).symm.trans (he a))⟩

end WP.AlgebraicGeometry.MarkedCurves
