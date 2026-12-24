import Papers.WP.Proof.AlgebraicGeometry.GradedPolynomialQuotientTransitions
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! The symmetric algebra of an arbitrary module has its intrinsic homogeneous presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open WP.Geometry

namespace WP.AlgebraicGeometry

variable (R M : Type*) [CommRing R] [AddCommMonoid M] [Module R M]

private def symmetricAddRelation (v : M × M) : MvPolynomial M R :=
  MvPolynomial.X (v.1 + v.2) - (MvPolynomial.X v.1 + MvPolynomial.X v.2)

private def symmetricSMulRelation (v : R × M) : MvPolynomial M R :=
  MvPolynomial.X (v.1 • v.2) - MvPolynomial.C v.1 * MvPolynomial.X v.2

/-- The homogeneous relations expressing that the actual degree-one generators form the given module. -/
def symmetricLinearityIdeal : Ideal (MvPolynomial M R) :=
  Ideal.span (Set.range (symmetricAddRelation R M) ∪ Set.range (symmetricSMulRelation R M))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- All the actual symmetric algebra presentation relations lie in degree one. -/
theorem symmetricLinearityIdeal_isHomogeneous :
    (symmetricLinearityIdeal R M).IsHomogeneous (MvPolynomial.homogeneousSubmodule M R) := by
  apply Ideal.homogeneous_span
  rintro _ (⟨⟨x, y⟩, rfl⟩ | ⟨⟨r, x⟩, rfl⟩)
  · exact ⟨1, (MvPolynomial.isHomogeneous_X R (x + y)).sub
      ((MvPolynomial.isHomogeneous_X R x).add (MvPolynomial.isHomogeneous_X R y))⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X R (r • x)).sub
      ((MvPolynomial.isHomogeneous_C M r).mul (MvPolynomial.isHomogeneous_X R x))⟩

/-- The universal homogeneous polynomial presentation of the symmetric algebra. -/
abbrev SymmetricPresentation := MvPolynomial M R ⧸ symmetricLinearityIdeal R M

/-- The degree-one image of each actual original module section. -/
def symmetricPresentationGenerator : M →ₗ[R] SymmetricPresentation R M where
  toFun x := Ideal.Quotient.mk (symmetricLinearityIdeal R M) (MvPolynomial.X x)
  map_add' x y := by
    have h : Ideal.Quotient.mk (symmetricLinearityIdeal R M) (symmetricAddRelation R M (x, y)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self (x, y))) :
        symmetricAddRelation R M (x, y) ∈ symmetricLinearityIdeal R M)
    simp only [symmetricAddRelation, map_sub, map_add, sub_eq_zero] at h
    exact h
  map_smul' r x := by
    have h : Ideal.Quotient.mk (symmetricLinearityIdeal R M) (symmetricSMulRelation R M (r, x)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_union_right _ (Set.mem_range_self (r, x))) :
        symmetricSMulRelation R M (r, x) ∈ symmetricLinearityIdeal R M)
    simp only [symmetricSMulRelation, map_sub, map_mul, sub_eq_zero] at h
    rw [RingHom.id_apply, h, ← map_mul, ← MvPolynomial.smul_eq_C_mul]
    exact (Ideal.Quotient.mkₐ R (symmetricLinearityIdeal R M)).toLinearMap.map_smul r (MvPolynomial.X x)

private def presentationToSymmetric : SymmetricPresentation R M →ₐ[R] SymmetricAlgebra R M :=
  Ideal.Quotient.liftₐ (symmetricLinearityIdeal R M) (MvPolynomial.aeval (SymmetricAlgebra.ι R M)) (by
    suffices symmetricLinearityIdeal R M ≤
        RingHom.ker (MvPolynomial.aeval (SymmetricAlgebra.ι R M)).toRingHom from fun _ hp => this hp
    apply Ideal.span_le.mpr
    rintro _ (⟨⟨x, y⟩, rfl⟩ | ⟨⟨r, x⟩, rfl⟩)
    · change MvPolynomial.aeval (SymmetricAlgebra.ι R M) (symmetricAddRelation R M (x, y)) = 0
      simp [symmetricAddRelation]
    · change MvPolynomial.aeval (SymmetricAlgebra.ι R M) (symmetricSMulRelation R M (r, x)) = 0
      simp [symmetricSMulRelation, Algebra.smul_def])

private theorem presentationToSymmetric_gen (x : M) :
    presentationToSymmetric R M (symmetricPresentationGenerator R M x) = SymmetricAlgebra.ι R M x :=
  MvPolynomial.aeval_X _ _

/-- The intrinsic polynomial presentation is the actual symmetric algebra, with
the degree-one generators exactly the given module sections. -/
def symmetricPresentationEquiv : SymmetricAlgebra R M ≃ₐ[R] SymmetricPresentation R M := by
  let f := SymmetricAlgebra.lift (symmetricPresentationGenerator R M)
  let g := presentationToSymmetric R M
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro x
    change f (g (symmetricPresentationGenerator R M x)) = symmetricPresentationGenerator R M x
    rw [presentationToSymmetric_gen, SymmetricAlgebra.lift_ι_apply]
  · apply SymmetricAlgebra.algHom_ext
    ext x
    change g (f (SymmetricAlgebra.ι R M x)) = SymmetricAlgebra.ι R M x
    rw [SymmetricAlgebra.lift_ι_apply, presentationToSymmetric_gen]

/-- The comparison sends an actual symmetric-algebra generator to the original variable class. -/
theorem symmetricPresentationEquiv_ι (x : M) :
    symmetricPresentationEquiv R M (SymmetricAlgebra.ι R M x) = symmetricPresentationGenerator R M x :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- The homogeneous components of the intrinsic symmetric algebra presentation. -/
def symmetricPresentationGrading : ℕ → Submodule R (SymmetricPresentation R M) :=
  HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule M R) (symmetricLinearityIdeal R M)

scoped instance symmetricPresentation_gradedAlgebra : GradedAlgebra (symmetricPresentationGrading R M) :=
  HomogeneousQuotient.quotientGradedAlgebra _ _ (symmetricLinearityIdeal_isHomogeneous R M)

/-- The true degree-one homogeneous component is exactly the image of the original module. -/
theorem symmetricPresentation_degreeOne :
    symmetricPresentationGrading R M 1 = LinearMap.range (symmetricPresentationGenerator R M) := by
  rw [symmetricPresentationGrading, polynomialQuotient_component_one]
  change Submodule.span R (Set.range (symmetricPresentationGenerator R M)) = _
  rw [← LinearMap.coe_range, Submodule.span_eq]

end WP.AlgebraicGeometry
