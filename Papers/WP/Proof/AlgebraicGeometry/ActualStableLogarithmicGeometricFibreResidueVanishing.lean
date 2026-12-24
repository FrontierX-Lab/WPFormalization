import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGeometricFibreNativeH1Finite
import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentCechDualLattices

/-! Vanishing of the original logarithmic first cohomology is a statement
about regular Laurent-linear functionals in its actual two-chart model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev H (d : ℕ) := actualNativeAffineModuleCohomology
  (pullback.snd F.prestable.projection y) (actualStableLogarithmicGeometricFibrePower F y d) 1

/-- In the finite Laurent residue presentation of the true native dual,
native H¹ vanishes exactly when the regular Laurent-linear functionals vanish. -/
theorem actualStableLogarithmicGeometricFibrePower_nativeH1_zero_iff_laurentDual_zero (d : ℕ) :
    ∃ (r : ℕ) (G : (Fin r →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin r →₀ LaurentPolynomial K)),
      Nonempty (actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients G)
        ≃ₗ[K] (H F y d →ₗ[K] K)) ∧
      (Subsingleton (H F y d) ↔
        ∀ ℓ, ActualFreeLaurentFunctional_regular G ℓ → ℓ = 0) := by
  obtain ⟨r,G,⟨e⟩⟩ := actualStableLogarithmicGeometricFibrePower_nativeH1ResidueDual F y d
  refine ⟨r, G, ⟨e⟩, ?_⟩
  exact (Module.subsingleton_dual_iff K).symm.trans
    (e.symm.toEquiv.subsingleton_congr.trans
      (actualFreeLaurentResidueAnnihilator_subsingleton_iff G))

end WP.AlgebraicGeometry.MarkedCurves
