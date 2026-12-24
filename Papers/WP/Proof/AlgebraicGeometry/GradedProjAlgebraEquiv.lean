import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! A graded algebra equivalence is an isomorphism of the actual projective schemes
over their common coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {G : ℕ → Submodule R A} {H : ℕ → Submodule R B} [GradedAlgebra G] [GradedAlgebra H]

/-- A grade-preserving algebra equivalence yields the actual Proj isomorphism over the base. -/
theorem gradedProjAlgebraEquiv_over (e : A ≃ₐ[R] B) (he : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    (projectiveIsoOfDegreeAgreement e.toRingEquiv he).hom ≫ gradedProjToCoefficients H =
      gradedProjToCoefficients G := by
  unfold gradedProjToCoefficients
  exact projectiveIsoOfDegreeAgreement_over e.toRingEquiv he
    (algebraMap R (G 0)) (algebraMap R (H 0)) e.commutes

end WP.AlgebraicGeometry
