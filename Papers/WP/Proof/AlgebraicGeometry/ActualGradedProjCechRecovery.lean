import Papers.WP.Proof.AlgebraicGeometry.AffineGradedProjEffectiveDescent
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso

/-! On the actual graded overlap, the original projective comparison
intertwines its given Čech transition with the scalar exchange. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Module.Flat R S]
  (D : Datum (R := R) (S := S) (A := A))
  (P : ℕ → Submodule R (S ⊗[R] (S ⊗[R] D.toDescent.invariant)))
  (Q : ℕ → Submodule R (S ⊗[R] A)) [GradedAlgebra P] [GradedAlgebra Q]

/-- The exact recovery of the normalized graded Čech overlap identifies
the original projective transition with the descended scalar exchange. -/
theorem Datum.graded_proj_extendedRecovery_commutes
    (he : ∀ n x, D.extendedRecovery x ∈ Q n ↔ x ∈ P n)
    (ht : ∀ n x, D.transition x ∈ Q n ↔ x ∈ Q n)
    (hx : ∀ n x, exchangeFirstTwo (R := R) (S := S)
      (A := D.toDescent.invariant) x ∈ P n ↔ x ∈ P n) :
    projectiveIsoOfDegreeAgreement D.extendedRecovery.toRingEquiv he ≪≫
        projectiveIsoOfDegreeAgreement D.transition.toRingEquiv ht =
      projectiveIsoOfDegreeAgreement
        (exchangeFirstTwo (R := R) (S := S) (A := D.toDescent.invariant)).toRingEquiv hx ≪≫
        projectiveIsoOfDegreeAgreement D.extendedRecovery.toRingEquiv he := by
  rw [← projectiveIsoOfDegreeAgreement_trans, ← projectiveIsoOfDegreeAgreement_trans]
  congr 1
  exact RingEquiv.ext (D.extendedRecovery_commutes)

end WP.AlgebraicGeometry.AffineDescent.AffineCech
