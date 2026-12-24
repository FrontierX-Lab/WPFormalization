import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentDensity

/-! The local Chern connection of the actual marked cotangent metric is
the scaled pullback of the original Fubini–Study connection. -/

noncomputable section
set_option autoImplicit false

open WP.Geometry.FubiniStudy
open scoped ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The complex-linear part of the real differential of the logarithm of
a positive squared Hermitian metric in its given holomorphic frame. -/
def logarithmicConnection (h : ℂ → ℝ) (z v : ℂ) : ℂ :=
  ((fderiv ℝ (fun w => Real.log (h w)) z v : ℂ) -
    Complex.I * (fderiv ℝ (fun w => Real.log (h w)) z (Complex.I * v) : ℂ)) / 2

private theorem logarithmicFrameWeightDerivative (z v : ℂ) :
    fderiv ℝ (fun w => Real.log (frameWeight w)) z v =
      (-2 / denominator z) * (conj z * v).re := by
  rw [((frameWeight_hasFDerivAt z).log (frameWeight_pos z).ne').fderiv]
  simp only [smul_apply, smul_eq_mul, frameWeight, inv_inv,
    innerSL_apply_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply', RCLike.re_eq_complex_re]
  field_simp [(denominator_pos z).ne']
  ring

private theorem logarithmicConnection_frameWeight (z v : ℂ) :
    logarithmicConnection frameWeight z v = connectionCoeff z * v := by
  have hRe : (conj z * (Complex.I * v)).re = -(conj z * v).im := by
    rw [← mul_assoc, mul_comm (conj z) Complex.I, mul_assoc]
    simp [Complex.mul_re]
  have hParts : ((conj z * v).re : ℂ) + Complex.I * ((conj z * v).im : ℂ) = conj z * v := by
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  simp only [logarithmicConnection, logarithmicFrameWeightDerivative, hRe,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc
    _ = -(((conj z * v).re : ℂ) + Complex.I * ((conj z * v).im : ℂ)) /
        (denominator z : ℂ) := by ring
    _ = _ := by rw [hParts, connectionCoeff, denominator_complex]; ring

/-- The squared norm in the power pullback of the twelfth-root frame metric. -/
def normalizedCotangentPowerFrameMetric (m : ℕ) (z : ℂ) : ℝ := frameWeight (z ^ m) ^ (1 / 12 : ℝ)

private theorem powerFrameMetric_logDerivative (m : ℕ) (z v : ℂ) :
    fderiv ℝ (fun w => Real.log (normalizedCotangentPowerFrameMetric m w)) z v =
      (1 / 12 : ℝ) *
        fderiv ℝ (fun w => Real.log (frameWeight w)) (z ^ m)
          (fderiv ℝ (fun w : ℂ => w ^ m) z v) := by
  have hl : (fun w => Real.log (normalizedCotangentPowerFrameMetric m w)) =
      (fun w : ℂ => (1 / 12 : ℝ) * Real.log (frameWeight (w ^ m))) :=
    funext fun w => Real.log_rpow (frameWeight_pos _) _
  let p' := (hasDerivAt_pow m z).hasFDerivAt.restrictScalars ℝ
  let l' := (frameWeight_hasFDerivAt (z ^ m)).log (frameWeight_pos (z ^ m)).ne'
  have h : HasFDerivAt (fun w : ℂ => (1 / 12 : ℝ) * Real.log (frameWeight (w ^ m)))
      ((1 / 12 : ℝ) • (fderiv ℝ (fun w => Real.log (frameWeight w)) (z ^ m)).comp
        (fderiv ℝ (fun w : ℂ => w ^ m) z)) z := by
    rw [p'.fderiv, l'.fderiv]
    exact (l'.comp z p').const_mul (1 / 12 : ℝ)
  rw [hl, h.fderiv]
  rfl

private theorem powerDerivative_complexLinear (m : ℕ) (z v : ℂ) :
    fderiv ℝ (fun w : ℂ => w ^ m) z (Complex.I * v) =
      Complex.I * fderiv ℝ (fun w : ℂ => w ^ m) z v := by
  rw [((hasDerivAt_pow m z).hasFDerivAt.restrictScalars ℝ).fderiv]
  change (Complex.I * v) * ((m : ℂ) * z ^ (m - 1)) =
    Complex.I * (v * ((m : ℂ) * z ^ (m - 1)))
  rw [mul_assoc]

/-- The Chern connection form in the normalized cubic chart is built
from the original projective connection and the actual chart power. -/
def cotangentPowerConnection (m : ℕ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  (1 / 12 : ℝ) • (connectionForm (z ^ m)).compContinuousLinearMap
    (fderiv ℝ (fun w : ℂ => w ^ m) z)

theorem cotangentPowerConnection_apply (m : ℕ) (z : ℂ) (v : Fin 1 → ℂ) :
    cotangentPowerConnection m z v =
      logarithmicConnection (normalizedCotangentPowerFrameMetric m) z (v 0) := by
  rw [logarithmicConnection, powerFrameMetric_logDerivative, powerFrameMetric_logDerivative,
    powerDerivative_complexLinear]
  simp only [cotangentPowerConnection, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, connectionForm_apply,
    Function.comp_apply, Complex.real_smul, Complex.ofReal_mul]
  rw [← logarithmicConnection_frameWeight]
  simp only [logarithmicConnection]
  ring

/-- The actual exterior derivative of this Chern connection has the
normalized density integrated on the genuine affine charts. -/
theorem cotangentPowerConnection_curvature (m : ℕ) (z : ℂ) :
    (Complex.I / (2 * Real.pi) * extDeriv (cotangentPowerConnection m) z ![1, Complex.I]).re =
      normalizedCotangentPowerDensity m z := by
  let power (w : ℂ) := w ^ m
  let pulled (w : ℂ) := (connectionForm (power w)).compContinuousLinearMap (fderiv ℝ power w)
  change (Complex.I / (2 * Real.pi) * extDeriv ((1 / 12 : ℝ) • pulled) z ![1, Complex.I]).re = _
  have hForm : DifferentiableAt ℝ connectionForm (power z) :=
    (connectionForm_contDiff.differentiable (by simp)).differentiableAt
  have hPower : ContDiffAt ℝ 2 power z := (contDiff_id.pow m).contDiffAt
  have hPull : extDeriv pulled z =
      (extDeriv connectionForm (power z)).compContinuousLinearMap (fderiv ℝ power z) :=
    extDeriv_pullback hForm hPower (by simp)
  have hEntries : (fderiv ℝ power z) ∘ (![1, Complex.I] : Fin 2 → ℂ) =
      ![fderiv ℝ power z 1, fderiv ℝ power z Complex.I] := by
    funext i
    fin_cases i <;> rfl
  rw [extDeriv_smul, hPull, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hEntries, Complex.real_smul,
    ← mul_assoc, mul_comm (Complex.I / (2 * (Real.pi : ℂ))), mul_assoc, Complex.re_ofReal_mul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
