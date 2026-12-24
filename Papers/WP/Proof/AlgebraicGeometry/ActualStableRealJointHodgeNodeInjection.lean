import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeKoszul

/-! The fundamental differential is injective on the universal smoothing and its étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R : Type} [CommRing R] {a : R}

private theorem on_base (ha : a ∈ nonZeroDivisors R) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    Function.Injective (actualEtaleNodeFundamentalDifferential R a (N R a)) := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  apply (injective_iff_map_eq_zero _).mpr
  intro ω hω
  obtain ⟨z,rfl⟩ := actualEtaleNodeDifferentialProjection_surjective R a (N R a) ω
  rw [actualEtaleNodeFundamentalDifferential_wedge] at hω
  have he := (map_eq_zero_iff _ (actualEtaleNodeAdjunctionFrame R a (N R a)).injective).mp hω
  change z 0 * actualNodeOrderedCoordinate R a 0 - z 1 * actualNodeOrderedCoordinate R a 1 = 0 at he
  obtain ⟨r,hr,hr'⟩ := coordinates_exact ha _ _ (sub_eq_zero.mp he)
  rw [← LinearMap.mem_ker,actualEtaleNodeDifferentialProjection_ker]
  refine ⟨r,?_⟩
  ext i
  fin_cases i
  · exact hr
  · exact hr'

theorem fundamental_injective (ha : a ∈ nonZeroDivisors R) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    Function.Injective (actualNodeFundamentalDifferential R a) := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  let e := tensorKaehlerEquivOfFormallyEtale R (N R a) (N R a)
  intro x y he
  apply (TensorProduct.lid (N R a) Ω[N R a⁄R]).symm.injective
  apply e.injective
  apply on_base ha
  change actualEtaleNodeFundamentalDifferential R a (N R a) (e ((1 : N R a) ⊗ₜ[N R a] x)) =
    actualEtaleNodeFundamentalDifferential R a (N R a) (e ((1 : N R a) ⊗ₜ[N R a] y))
  simp only [actualEtaleNodeFundamentalDifferential,LinearMap.comp_apply,LinearEquiv.coe_coe,
    e,LinearEquiv.symm_apply_apply,TensorProduct.AlgebraTensorModule.lTensor_tmul,he]

variable (B : Type) [CommRing B] [Algebra (N R a) B] [Algebra R B]
    [IsScalarTower R (N R a) B] [Algebra.Etale (N R a) B]

theorem etale_injective (ha : a ∈ nonZeroDivisors R) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    Function.Injective (actualEtaleNodeFundamentalDifferential R a B) := by
  let := actualUniversalNodeNativeAdjunctionModule R a
  let e := tensorKaehlerEquivOfFormallyEtale R (N R a) B
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := B)
    (actualNodeFundamentalDifferential R a) (fundamental_injective ha)).comp e.symm.injective

theorem universal (K : Type) [CommRing K] :
    letI := actualUniversalNodeNativeAdjunctionModule (Polynomial K) Polynomial.X
    Function.Injective (actualNodeFundamentalDifferential (Polynomial K) Polynomial.X) :=
  fundamental_injective (isRegular_iff_mem_nonZeroDivisors.mp Polynomial.isRegular_X)

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
