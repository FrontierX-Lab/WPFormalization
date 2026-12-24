import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.LabelledDerivatives

/-! Product coefficients with the original labelled subset convolution.
All integer labels are admitted, including repeated labels and negative descendants. -/

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The product rule for actual labelled derivatives at the origin, with the
original subset convolution and no factorial suppression or label restrictions. -/
theorem labelledCoefficient_mul (L : List ℤ) (f g : TimeSeries) :
    labelledCoefficient L (f * g) =
      WP.descendantConvolution (fun I => labelledCoefficient I f)
        (fun I => labelledCoefficient I g) L := by
  induction L generalizing f g with
  | nil =>
    simp only [WP.descendantConvolution_nil, labelledCoefficient, listTimeDerivative_nil,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Rat.cast_mul]
  | cons k L ih =>
    have hD : signedTimeDerivative k (f * g) =
        signedTimeDerivative k f * g + f * signedTimeDerivative k g := by
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    rw [labelledCoefficient_cons_right, hD, labelledCoefficient_add, ih, ih,
      WP.descendantConvolution_cons]
    simp only [labelledCoefficient_cons_right]

end WP.Analysis.DifferentialPolynomials
