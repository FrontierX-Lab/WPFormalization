import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeFormalModel

/-! A field isomorphism changes coefficients in the original formal binary node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {K L : Type*} [Field K] [Field L]

private def binaryPowerSeriesChangeCoefficients (e : K ≃+* L) :
    MvPowerSeries (Fin 2) K ≃+* MvPowerSeries (Fin 2) L where
  __ := MvPowerSeries.map e.toRingHom
  invFun := MvPowerSeries.map e.symm.toRingHom
  left_inv p := by ext d; simp
  right_inv p := by ext d; simp

/-- Coefficient change along a field isomorphism respects the actual node equation. -/
def splitNodeFormalRing_coeffEquiv (e : K ≃+* L) : SplitNodeFormalRing K ≃+* SplitNodeFormalRing L := by
  let f := binaryPowerSeriesChangeCoefficients e
  have h : f (MvPowerSeries.X 0 * MvPowerSeries.X 1) = MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    change MvPowerSeries.map e.toRingHom (MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
    simp only [map_mul, MvPowerSeries.map_X]
  exact Ideal.quotientEquiv _ _ f (by rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun p => Ideal.span {p}) h.symm)

/-- Coefficient change sends original constant residue classes to the changed constant classes. -/
theorem splitNodeFormalRing_coeffEquiv_mk_C (e : K ≃+* L) (k : K) :
    splitNodeFormalRing_coeffEquiv e (Ideal.Quotient.mk _ (MvPowerSeries.C k)) =
      Ideal.Quotient.mk _ (MvPowerSeries.C (e k)) := by
  change Ideal.Quotient.mk _ (MvPowerSeries.map e.toRingHom (MvPowerSeries.C k)) = _
  rw [MvPowerSeries.map_C]
  rfl

end WP.AlgebraicGeometry
