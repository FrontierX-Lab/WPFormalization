import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic

/-! The genuine target differential on an affine line principal chart
is the original polynomial differential after actual localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra Polynomial KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [CommRing K]

/-- The genuine localized polynomial cotangent is framed by the
original regular coordinate differential. -/
def actualLocalizedPolynomialCotangentEquiv (r : K[X]) :
    Ω[Localization.Away r⁄K] ≃ₗ[Localization.Away r] Localization.Away r := by
  let A := K[X]
  let S := Localization.Away r
  let : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A S).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl _ _) (KaehlerDifferential.polynomialEquiv K) ≪≫ₗ
    AlgebraTensorModule.rid A S S

/-- The frame sends the actual differential of the original coordinate
to the original basis vector. -/
theorem actualLocalizedPolynomialCotangentEquiv_coordinate (r : K[X]) :
    actualLocalizedPolynomialCotangentEquiv r
      (D K (Localization.Away r) (algebraMap K[X] (Localization.Away r) Polynomial.X)) = 1 := by
  let A := K[X]
  let S := Localization.Away r
  let : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  change (AlgebraTensorModule.rid A S S)
    ((AlgebraTensorModule.congr (LinearEquiv.refl _ _) (KaehlerDifferential.polynomialEquiv K))
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A S).symm
        (D K S (algebraMap A S Polynomial.X)))) = 1
  have hD : KaehlerDifferential.polynomialEquiv K (D K A Polynomial.X) = 1 := by
    rw [← (KaehlerDifferential.polynomialEquiv K).apply_symm_apply 1,
      KaehlerDifferential.polynomialEquiv_symm, one_smul]
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, hD,
    AlgebraTensorModule.rid_tmul, one_smul]

end WP.AlgebraicGeometry
