import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicCommonZeroScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineIdealQuotientBaseChange

/-! Pulling the original finite common zero scheme to an arbitrary native
affine probe gives the quotient by the extended original coefficient ideal. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {A : Type} [CommRing A]

/-- Scheme-theoretic pullback of the original common zero scheme on the
original affine chart, including its quotient ring. -/
theorem originalFourMarkedLogarithmicCommonZeroIdeal_comap_probe (i j : Fin 3)
    (θ : nativeRing K j →+* A) :
    (originalFourMarkedLogarithmicCommonZeroIdeal K).comap
      (Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((Ideal.span {
        originalLogCutCoefficient K i j false,
        originalLogCutCoefficient K i j true}).map θ)))).ker := by
  rw [Scheme.IdealSheafData.comap_comp, originalFourMarkedLogarithmicCommonZeroIdeal_eq,
    ← originalFourMarkedLogarithmicLocalZeroIdeal_eq K i j,
    originalFourMarkedLogarithmicLocalZeroIdeal,
    WP.AlgebraicGeometry.actualAffineIdealQuotientBaseChange]

end WP.Geometry.GlobalConormal
