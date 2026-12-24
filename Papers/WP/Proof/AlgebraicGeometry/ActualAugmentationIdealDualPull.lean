import Papers.WP.Proof.AlgebraicGeometry.AffineAugmentationIdealBaseChange
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCoefficientCokernel

/-! Pulling back the dual of a section ideal by arbitrary changes of base.
The ideal comparison uses the split augmentation, so the new ground ring
need not be flat. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

section Ideal

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    {I : Ideal A} {J : Ideal D} (E : D ⊗[A] I ≃ₗ[D] J)

private def extend (τ : Module.Dual A I) : Module.Dual D J :=
  (AlgebraTensorModule.rid A D D).toLinearMap.comp
    ((LinearMap.baseChange D τ).comp E.symm.toLinearMap)

private theorem extend_tmul (τ : Module.Dual A I) (s : D) (x : I) :
    extend E τ (E (s ⊗ₜ[A] x)) = algebraMap A D (τ x) * s := by
  change AlgebraTensorModule.rid A D D
    (LinearMap.baseChange D τ (E.symm (E (s ⊗ₜ[A] x)))) = _
  rw [E.symm_apply_apply, LinearMap.baseChange_tmul]
  exact Algebra.smul_def _ _

/-- Two functions on the new ideal agree if they have the same pairings
on all elements of the original ideal. -/
theorem actualIdealDualPull_ext (τ η : Module.Dual D J)
    (h : ∀ x : I, τ (E ((1 : D) ⊗ₜ[A] x)) = η (E ((1 : D) ⊗ₜ[A] x))) :
    τ = η := by
  ext z
  obtain ⟨y,rfl⟩ := E.surjective z
  induction y using TensorProduct.inductionOn with
  | tmul s x =>
    have hs : s ⊗ₜ[A] x = s • ((1 : D) ⊗ₜ[A] x) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul, h]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

/-- Pullback of a dual functional along the actual ideal comparison. -/
def actualIdealDualPull : Module.Dual A I →ₛₗ[algebraMap A D] Module.Dual D J where
  toFun := extend E
  map_add' τ η := by
    apply actualIdealDualPull_ext E
    intro x
    rw [LinearMap.add_apply, extend_tmul, extend_tmul, extend_tmul,
      LinearMap.add_apply, map_add, add_mul]
  map_smul' a τ := by
    apply actualIdealDualPull_ext E
    intro x
    rw [LinearMap.smul_apply, extend_tmul, extend_tmul,
      LinearMap.smul_apply, smul_eq_mul, map_mul, mul_assoc, smul_eq_mul]

/-- The original pairing is unchanged after the new coefficient map. -/
theorem actualIdealDualPull_pairing (τ : Module.Dual A I) (x : I) :
    actualIdealDualPull E τ (E ((1 : D) ⊗ₜ[A] x)) = algebraMap A D (τ x) :=
  (extend_tmul E τ _ _).trans (mul_one _)

/-- Coefficients pull back to the original coefficients of the new dual. -/
theorem actualIdealDualPull_coefficient
    (he : ∀ x : I, (E ((1 : D) ⊗ₜ[A] x)).val = algebraMap A D x.val) (a : A) :
    actualIdealDualPull E (idealDualCoefficientInclusion I a) =
      idealDualCoefficientInclusion J (algebraMap A D a) := by
  apply actualIdealDualPull_ext E
  intro x
  rw [actualIdealDualPull_pairing]
  change algebraMap A D (a * x.val) = algebraMap A D a * (E ((1 : D) ⊗ₜ[A] x)).val
  rw [he, map_mul]

end Ideal

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] (ε : A →ₐ[R] R)

private abbrev I := RingHom.ker ε.toRingHom
private abbrev J := RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom

/-- Genuine pullback for the ideal dual of an arbitrary affine section. -/
def actualAugmentationIdealDualPull :
    Module.Dual A (I ε) →ₛₗ[algebraMap A (T ⊗[R] A)] Module.Dual (T ⊗[R] A) (J (T := T) ε) :=
  actualIdealDualPull (affineAugmentationIdealBaseChange (T := T) ε)

/-- The affine pullback preserves evaluation on every original ideal element. -/
theorem actualAugmentationIdealDualPull_pairing (τ : Module.Dual A (I ε)) (x : I ε) :
    actualAugmentationIdealDualPull (T := T) ε τ
      (affineAugmentationIdealBaseChange ε ((1 : T ⊗[R] A) ⊗ₜ[A] x)) =
      (1 : T) ⊗ₜ[R] τ x :=
  actualIdealDualPull_pairing _ τ x

/-- The pullback also preserves the coefficient inclusion over every ground ring. -/
theorem actualAugmentationIdealDualPull_coefficient (a : A) :
    actualAugmentationIdealDualPull (T := T) ε (idealDualCoefficientInclusion (I ε) a) =
      idealDualCoefficientInclusion (J (T := T) ε) ((1 : T) ⊗ₜ[R] a) := by
  refine actualIdealDualPull_coefficient (affineAugmentationIdealBaseChange ε) ?_ a
  intro x
  rw [Algebra.TensorProduct.one_def, affineAugmentationIdealBaseChange_tmul, one_mul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
