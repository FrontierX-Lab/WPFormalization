import Mathlib.RingTheory.Localization.BaseChange

/-! Scalar extension of an original principal chart from its finite-coefficient model. -/

noncomputable section
set_option autoImplicit false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R₀ R A₀ A : Type} [CommRing R₀] [CommRing R] [CommRing A₀] [CommRing A]
  [Algebra R₀ R] [Algebra R₀ A₀] [Algebra R A]
  (e : R ⊗[R₀] A₀ ≃ₐ[R] A) (t : A₀)

/-- The actual principal chart lifts along the same original coefficient
equivalence via its original localization inclusion. -/
def actualFiniteCoefficientPrincipalChartEquiv :
    R ⊗[R₀] Localization.Away t ≃ₐ[R] Localization.Away (e ((1 : R) ⊗ₜ[R₀] t)) :=
  (IsLocalization.Away.tensorProductEquivTMulRight R₀ R t (Localization.Away t)).trans
    (IsLocalization.algEquivOfAlgEquiv (Localization.Away ((1 : R) ⊗ₜ[R₀] t))
      (Localization.Away (e ((1 : R) ⊗ₜ[R₀] t))) e
      (Submonoid.map_powers e ((1 : R) ⊗ₜ[R₀] t)))

/-- The scalar extension of that chart commutes with the original map
from the unrelocalized coefficients. -/
theorem actualFiniteCoefficientPrincipalChartEquiv_tmul (a : R) (b : A₀) :
    actualFiniteCoefficientPrincipalChartEquiv e t
      (a ⊗ₜ[R₀] algebraMap A₀ (Localization.Away t) b) =
        algebraMap A (Localization.Away (e ((1 : R) ⊗ₜ[R₀] t))) (e (a ⊗ₜ[R₀] b)) := by
  unfold actualFiniteCoefficientPrincipalChartEquiv
  rw [AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq]

end WP.AlgebraicGeometry.MarkedCurves
