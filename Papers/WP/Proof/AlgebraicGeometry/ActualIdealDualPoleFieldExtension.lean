import Papers.WP.Proof.AlgebraicGeometry.ActualAugmentationIdealDualPull
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Detecting a normalized pole after an arbitrary extension of the residue
field. A linear retraction fixing one descends a proposed scalar witness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A K : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Algebra (ResidueField R) K]
    [IsScalarTower R (ResidueField R) K]

private theorem existsRetraction :
    ∃ f : K →ₗ[R] ResidueField R, f 1 = 1 := by
  let u := Algebra.linearMap (ResidueField R) K
  have hu : Function.Injective u := (algebraMap (ResidueField R) K).injective
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  have h := DFunLike.congr_fun hv 1
  change v (algebraMap (ResidueField R) K 1) = 1 at h
  rw [map_one] at h
  exact ⟨v.restrictScalars R,h⟩

omit [Algebra (ResidueField R) K] [IsScalarTower R (ResidueField R) K] in
private theorem retraction_mul (f : K →ₗ[R] ResidueField R) (b : K ⊗[R] A) (a : A) :
    f.rTensor A (b * ((1 : K) ⊗ₜ[R] a)) =
      f.rTensor A b * ((1 : ResidueField R) ⊗ₜ[R] a) := by
  induction b using TensorProduct.inductionOn with
  | tmul s z =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add b c hb hc => rw [add_mul, map_add, map_add, add_mul, hb, hc]

/-- If a dual functional on the special fibre differs from every scalar, it
continues to do so over any larger field, including for new coefficients. -/
theorem actualIdealDualPole_nonScalar_fieldExtension (I : Ideal A) (τ : Module.Dual A I)
    (hτ : ∀ r : A, ∃ x : I, (1 : ResidueField R) ⊗ₜ[R] (τ x - r * x.val) ≠ 0)
    (b : K ⊗[R] A) :
    ∃ x : I, (1 : K) ⊗ₜ[R] τ x ≠ b * ((1 : K) ⊗ₜ[R] x.val) := by
  obtain ⟨f,hf⟩ := existsRetraction (R := R) (K := K)
  obtain ⟨r,hr⟩ := TensorProduct.mk_surjective R A (ResidueField R)
    residue_surjective (f.rTensor A b)
  change (1 : ResidueField R) ⊗ₜ[R] r = f.rTensor A b at hr
  obtain ⟨x,hx⟩ := hτ r
  refine ⟨x,fun h => hx ?_⟩
  have he := congrArg (f.rTensor A) h
  rw [LinearMap.rTensor_tmul, hf, retraction_mul, ← hr,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul] at he
  rw [tmul_sub, he, sub_self]

variable {D : Type} [CommRing D]

/-- A geometric detection of the original pole implies non-scalarity on the
actual residue fibre, before taking any algebraic closure. -/
theorem actualIdealDualPole_nonScalar_residue (I : Ideal A) (τ : Module.Dual A I)
    (π : A →+* D) (hπ : ∀ r : R, ¬ IsUnit r → π (algebraMap R A r) = 0)
    (hτ : ∀ r : A, ∃ x : I, π (τ x - r * x.val) ≠ 0) (r : A) :
    ∃ x : I, (1 : ResidueField R) ⊗ₜ[R] (τ x - r * x.val) ≠ 0 := by
  obtain ⟨x,hx⟩ := hτ r
  refine ⟨x,fun h => hx ?_⟩
  have he := congrArg (quotTensorEquivQuotSMul A (maximalIdeal R)) h
  rw [quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero,
    Ideal.smul_top_eq_map] at he
  have hle : (maximalIdeal R).map (algebraMap R A) ≤ RingHom.ker π := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun a ha => hπ a ha
  exact hle he

end WP.AlgebraicGeometry.MarkedCurves
