import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits

/-! A single actual fundamental differential with an invertible
coefficient determines the canonical transition on an affine overlap. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A B T : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T] [Algebra A T] [Algebra B T]
  [IsScalarTower R A T] [IsScalarTower R B T] [Algebra.Etale A T] [Algebra.Etale B T]

/-- The actual linear comparison carries every fundamental coefficient
by the same transition unit in the two actual frames. -/
theorem extensionTransition_mul_fundamentalCoefficient
    (L : ActualRelativeAffineCanonicalLine R A) (M : ActualRelativeAffineCanonicalLine R B)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule) (ω : Ω[T⁄R]) :
    (extensionFrame (T := T) f).symm (M.extensionFundamental (T := T) ω) =
      (L.extensionTransition (T := T) M e f).val *
        (extensionFrame (T := T) e).symm (L.extensionFundamental (T := T) ω) := by
  let p := extensionFrame (T := T) e
  let q := extensionFrame (T := T) f
  let E := L.framedExtensionCompare (T := T) M e f
  let c := L.extensionCompare (T := T) M
  let a := p.symm (L.extensionFundamental (T := T) ω)
  have hc : c.val (L.extensionFundamental (T := T) ω) = M.extensionFundamental (T := T) ω :=
    DFunLike.congr_fun c.property ω
  have hEa : E a = q.symm (M.extensionFundamental (T := T) ω) := by
    change q.symm (c.val (p (p.symm (L.extensionFundamental (T := T) ω)))) = _
    rw [LinearEquiv.apply_symm_apply, hc]
  have hSmul : E a = a * E 1 := by
    simpa only [smul_eq_mul, mul_one] using E.map_smul a (1 : T)
  exact hEa.symm.trans (hSmul.trans (mul_comm _ _))

/-- If the two actual frame coefficients of a fundamental differential
differ by the specified unit, that unit is the canonical transition. -/
theorem extensionTransition_eq_of_unitFundamentalCoefficient
    (L : ActualRelativeAffineCanonicalLine R A) (M : ActualRelativeAffineCanonicalLine R B)
    (e : A ≃ₗ[A] L.coefficientModule) (f : B ≃ₗ[B] M.coefficientModule)
    (ω : Ω[T⁄R]) (u : Tˣ)
    (hu : IsUnit ((extensionFrame (T := T) e).symm (L.extensionFundamental (T := T) ω)))
    (h : (extensionFrame (T := T) f).symm (M.extensionFundamental (T := T) ω) =
      u.val * (extensionFrame (T := T) e).symm (L.extensionFundamental (T := T) ω)) :
    L.extensionTransition (T := T) M e f = u := by
  apply Units.ext
  exact hu.mul_right_cancel
    ((extensionTransition_mul_fundamentalCoefficient L M e f ω).symm.trans h)

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
