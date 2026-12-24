import Papers.WP.Proof.Geometry.Node.HomogeneousQuotientGrading
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Maps on the degree-one coordinates determine graded transition maps between homogeneous polynomial quotients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry

namespace WP.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R σ τ : Type*} [CommRing R]

/-- All homogeneous components of a multivariate polynomial quotient are generated
multiplicatively by the actual degree-one component. -/
theorem polynomialQuotient_component_pow (I : Ideal (MvPolynomial σ R)) (n : ℕ) :
    HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I n =
      (HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I 1) ^ n := by
  change Submodule.map (Ideal.Quotient.mkₐ R I).toLinearMap (MvPolynomial.homogeneousSubmodule σ R n) =
    (Submodule.map (Ideal.Quotient.mkₐ R I).toLinearMap (MvPolynomial.homogeneousSubmodule σ R 1)) ^ n
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow]

/-- The degree-one component of the quotient is the span of the images of its variables. -/
theorem polynomialQuotient_component_one (I : Ideal (MvPolynomial σ R)) :
    HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I 1 =
      Submodule.span R (Set.range fun i : σ => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  change Submodule.map (Ideal.Quotient.mkₐ R I).toLinearMap (MvPolynomial.homogeneousSubmodule σ R 1) = _
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  rfl

/-- An actual affine change which sends each incidence coordinate into degree one
preserves every homogeneous component. -/
theorem polynomialQuotient_component_map
    (I : Ideal (MvPolynomial σ R)) (J : Ideal (MvPolynomial τ R))
    (f : (MvPolynomial σ R ⧸ I) →ₐ[R] (MvPolynomial τ R ⧸ J))
    (h : ∀ i : σ, f (Ideal.Quotient.mk I (MvPolynomial.X i)) ∈
      HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule τ R) J 1)
    (n : ℕ) (p : MvPolynomial σ R ⧸ I)
    (hp : p ∈ HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I n) :
    f p ∈ HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule τ R) J n := by
  let G := HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I
  let H := HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule τ R) J
  have h₁ : (G 1).map f.toLinearMap ≤ H 1 := by
    change (HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I 1).map f.toLinearMap ≤ _
    rw [polynomialQuotient_component_one, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hn : (G n).map f.toLinearMap ≤ H n := by
    change (HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule σ R) I n).map f.toLinearMap ≤
      HomogeneousQuotient.component (MvPolynomial.homogeneousSubmodule τ R) J n
    rw [polynomialQuotient_component_pow I n, polynomialQuotient_component_pow J n, Submodule.map_pow]
    exact pow_le_pow_left' h₁ n
  exact hn (Submodule.mem_map_of_mem hp)

end WP.AlgebraicGeometry
