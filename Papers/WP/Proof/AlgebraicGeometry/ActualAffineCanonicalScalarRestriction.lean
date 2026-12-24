import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalScalarChangeComposition

/-! Compatibility of the normalized scalar coefficient comparison with
an étale change of its target coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A]
  [CommRing B] [CommRing C] [Algebra R S] [Algebra R A] [Algebra S B]
  [Algebra A B] [Algebra A C] [Algebra B C] [Algebra S C]
  [Algebra R B] [Algebra R C] [IsScalarTower S B C] [IsScalarTower A B C]
  [IsScalarTower R S B] [IsScalarTower R A B] [IsScalarTower R S C]
  [IsScalarTower R A C] [Algebra.IsPushout R S A B] [Algebra.IsPushout R S A C]
  [Algebra.Etale B C]
  {L : ActualRelativeAffineCanonicalLine R A} {M : ActualRelativeAffineCanonicalLine S B}

/-- The normalized comparison remains compatible with the entire
fundamental differential after the actual étale change of its target. -/
theorem restrictScalarChangeCoefficient_preservesFundamental
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] M.coefficientModule)
    (he : PreservesBaseChangedFundamental L M e) :
    PreservesBaseChangedFundamental L (M.affineRestriction (T := C))
      (composeScalarChangeCoefficient e (M.affineRestrictionIso (T := C)).val) := by
  apply preservesBaseChangedFundamental_of_derivatives
  intro a
  have h := DFunLike.congr_fun he ((1 : B) ⊗ₜ[A] D R A a)
  change e ((1 : B) ⊗ₜ[A] L.fundamental (D R A a)) =
    M.fundamental (tensorKaehlerEquiv R S A B ((1 : B) ⊗ₜ[A] D R A a)) at h
  rw [tensorKaehlerEquiv_tmul_D, one_smul] at h
  rw [composeScalarChangeCoefficient_tmul, h, affineRestrictionIso_fundamental_algebraMap,
    ← IsScalarTower.algebraMap_apply A B C]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
