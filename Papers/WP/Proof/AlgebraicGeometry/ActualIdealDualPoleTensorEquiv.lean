import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPoleTensorRelations
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestrictionPullback

/-! The tensor-product comparison for an ideal dual is an isomorphism
whenever a primitive normalized pole remains primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    {I : Ideal A} {J : Ideal D} (E : D ⊗[A] I ≃ₗ[D] J)
    (he : ∀ x : I, (E ((1 : D) ⊗ₜ[A] x)).val = algebraMap A D x.val)
    (τ : Module.Dual A I)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (e' : IdealDualCoefficientCokernel J ≃ₗ[D ⧸ J] D ⧸ J)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))
    (hu' : IsUnit (e' (idealDualCanonicalQuotient J (actualIdealDualPull E τ))))
    (hi : Function.Injective (idealDualCoefficientInclusion J))

private abbrev φ := actualIdealDualPull E

private def linear : Module.Dual A I →ₗ[A] Module.Dual D J where
  toFun := φ E
  map_add' := map_add _
  map_smul' r t := by
    change φ E (r • t) = r • φ E t
    rw [map_smulₛₗ, IsScalarTower.algebraMap_smul]

private abbrev L := LinearMap.liftBaseChange D (linear E)
private abbrev F := (1 : D) ⊗ₜ[A] idealDualCoefficientInclusion I 1
private abbrev T := (1 : D) ⊗ₜ[A] τ

include he in
private theorem eval (r u : D) :
    L E (r • F + u • T τ) = idealDualCoefficientInclusion J r + u • φ E τ := by
  have h (η : Module.Dual A I) : L E ((1 : D) ⊗ₜ[A] η) = φ E η := by
    rw [L, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  rw [map_add, map_smul, map_smul, F, T, h, h, φ,
    actualIdealDualPull_coefficient E he, map_one, ← map_smul, smul_eq_mul, mul_one]

include he hu hu' hi

/-- The original tensor map is bijective. Its injectivity uses precisely the
relations in the new ideal transported from the old one. -/
theorem actualIdealDualPoleTensor_bijective : Function.Bijective (L E) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r,u,rfl⟩ := actualIdealDualPoleTensor_generators I τ e hu z
    rw [eval E he τ] at hz
    obtain ⟨x,rfl,hx⟩ :=
      (actualIdealDualPole_relations_iff J (φ E τ) e' hu' hi r u).mp hz
    rw [actualIdealDualPoleTensor_relation E he τ, ← add_smul, hx, zero_smul]
  · intro η
    obtain ⟨r,u,rfl⟩ := actualIdealDual_generated_by_pole _ _ e' hu' η
    exact ⟨_,eval E he τ r u⟩

/-- The tensor-product comparison over an arbitrary specialization agrees
on each original functional with the semilinear dual pairing. -/
theorem actualIdealDualPoleTensor_equiv :
    ∃ b : D ⊗[A] Module.Dual A I ≃ₗ[D] Module.Dual D J,
      ∀ η, b ((1 : D) ⊗ₜ[A] η) = actualIdealDualPull E η := by
  refine ⟨LinearEquiv.ofBijective (L E)
    (actualIdealDualPoleTensor_bijective E he τ e e' hu hu' hi),?_⟩
  intro η
  change L E ((1 : D) ⊗ₜ[A] η) = _
  rw [L, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- The resulting square of the actual symmetric projectivizations is Cartesian. -/
theorem actualIdealDualPoleProj_isPullback
    (hs : Submodule.span D (Set.range (φ E)) = ⊤) :
    IsPullback (intrinsicSymmetricProjRestriction (algebraMap A D) (φ E) hs)
      (intrinsicSymmetricProj_toBase D (Module.Dual D J))
      (intrinsicSymmetricProj_toBase A (Module.Dual A I))
      (Spec.map (CommRingCat.ofHom (algebraMap A D))) := by
  obtain ⟨b,hb⟩ := actualIdealDualPoleTensor_equiv E he τ e e' hu hu' hi
  exact intrinsicSymmetricProjRestriction_isPullback _ hs b hb

end WP.AlgebraicGeometry.MarkedCurves
