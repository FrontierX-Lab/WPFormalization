import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricAlgebraGrading

/-! The actual homogeneous presentation of the symmetric algebra is natural in the original module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open WP.Geometry

namespace WP.AlgebraicGeometry

variable {R M N P : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- An original module homomorphism induces the actual map of its homogeneous symmetric presentation. -/
def symmetricPresentationMap (f : M →ₗ[R] N) :
    SymmetricPresentation R M →ₐ[R] SymmetricPresentation R N :=
  ((symmetricPresentationEquiv R N).toAlgHom.comp
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp f))).comp
      (symmetricPresentationEquiv R M).symm.toAlgHom

@[simp]
theorem symmetricPresentationMap_generator (f : M →ₗ[R] N) (x : M) :
    symmetricPresentationMap f (symmetricPresentationGenerator R M x) =
      symmetricPresentationGenerator R N (f x) := by
  rw [← symmetricPresentationEquiv_ι]
  change symmetricPresentationEquiv R N
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp f)
        ((symmetricPresentationEquiv R M).symm
          (symmetricPresentationEquiv R M (SymmetricAlgebra.ι R M x)))) = _
  rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    symmetricPresentationEquiv_ι]

@[simp]
theorem symmetricPresentationMap_id :
    symmetricPresentationMap (LinearMap.id : M →ₗ[R] M) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro x
  change symmetricPresentationMap LinearMap.id (symmetricPresentationGenerator R M x) = _
  exact symmetricPresentationMap_generator LinearMap.id x

theorem symmetricPresentationMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    symmetricPresentationMap (g.comp f) = (symmetricPresentationMap g).comp (symmetricPresentationMap f) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro x
  change symmetricPresentationMap (g.comp f) (symmetricPresentationGenerator R M x) =
    symmetricPresentationMap g (symmetricPresentationMap f (symmetricPresentationGenerator R M x))
  simp only [symmetricPresentationMap_generator, LinearMap.comp_apply]

/-- The actual symmetric presentation map preserves all homogeneous degrees. -/
theorem symmetricPresentationMap_mem (f : M →ₗ[R] N) (n : ℕ)
    {x : SymmetricPresentation R M} (hx : x ∈ symmetricPresentationGrading R M n) :
    symmetricPresentationMap f x ∈ symmetricPresentationGrading R N n := by
  apply polynomialQuotient_component_map (symmetricLinearityIdeal R M) (symmetricLinearityIdeal R N)
    (symmetricPresentationMap f) _ n x hx
  intro i
  change symmetricPresentationMap f (symmetricPresentationGenerator R M i) ∈ symmetricPresentationGrading R N 1
  rw [symmetricPresentationMap_generator, symmetricPresentation_degreeOne]
  exact ⟨f i, rfl⟩

/-- Isomorphic original modules have naturally isomorphic homogeneous symmetric presentations. -/
def symmetricPresentationLinearEquiv (e : M ≃ₗ[R] N) :
    SymmetricPresentation R M ≃ₐ[R] SymmetricPresentation R N :=
  AlgEquiv.ofAlgHom (symmetricPresentationMap e.toLinearMap) (symmetricPresentationMap e.symm.toLinearMap)
    (by rw [← symmetricPresentationMap_comp, LinearEquiv.comp_symm, symmetricPresentationMap_id])
    (by rw [← symmetricPresentationMap_comp, LinearEquiv.symm_comp, symmetricPresentationMap_id])

theorem symmetricPresentationLinearEquiv_mem_iff (e : M ≃ₗ[R] N) (n : ℕ) (x : SymmetricPresentation R M) :
    symmetricPresentationLinearEquiv e x ∈ symmetricPresentationGrading R N n ↔
      x ∈ symmetricPresentationGrading R M n := by
  let E := symmetricPresentationLinearEquiv e
  constructor
  · intro hx
    have hh := symmetricPresentationMap_mem e.symm.toLinearMap n hx
    change E.symm (E x) ∈ symmetricPresentationGrading R M n at hh
    rwa [E.symm_apply_apply] at hh
  · exact symmetricPresentationMap_mem e.toLinearMap n

end WP.AlgebraicGeometry
