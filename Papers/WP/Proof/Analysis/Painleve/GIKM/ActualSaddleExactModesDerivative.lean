import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRelativeGaugeDerivatives

/-! The original exact spectral modes separate the diagonal and off-diagonal errors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveInfinityActual PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

/-- The diagonal component of the exact triangular-gauge derivative. -/
def saddleExactModeLogScaleDerivative (k : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  let x := -6 * (a : ℂ) ^ 2
  let d := saddleSpectralModelEigenvalue a
  let e := saddleSpectralDiscriminantError k a
  (z - a)⁻¹ - (z - actualKapaevY k x)⁻¹ -
    e * deriv d z / (d z ^ 3 * (1 + e / d z ^ 2))

/-- The inverse-root normalized off-diagonal part of the triangular-gauge derivative. -/
def saddleExactModeLogShearDerivative (k : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  let x := -6 * (a : ℂ) ^ 2
  deriv (actualKapaevY k) x / (2 * (z - actualKapaevY k x) ^ 2) /
    (saddleExactModeRelativeScale k a z * branchRoot (z + 2 * a))

/-- The exact mode connection has the model inverse-distance term entirely off diagonal. -/
def saddleExactModeLogDerivative (k : ℤ) (a : ℝ) (z : ℂ) : Mat2 :=
  let p := saddleExactModeLogScaleDerivative k a z
  let q := saddleExactModeLogShearDerivative k a z
  !![(p + q) / 2, (p - q) / 2; (p + q) / 2, (p - q) / 2] +
    (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1

/-- The literal normalized original eigenframe has the stated exact derivative. -/
theorem actualSaddleSpectralModeFrame_hasDerivAt (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0)
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) :
    HasDerivAt (actualSaddleSpectralModeFrame k a)
      (actualSaddleSpectralModeFrame k a z * saddleExactModeLogDerivative k a z) z := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  let L := saddleExactModeRelativeGauge k a
  let G := fun w : ℂ => branchGauge (w + 2 * (a : ℂ))
  let p := saddleExactModeRelativeScale k a z
  let s := saddleExactModeRelativeShear k a z
  let p' := saddleExactModeLogScaleDerivative k a z
  let w' := v / (2 * (z - y) ^ 2)
  let u := branchRoot (z + 2 * (a : ℂ))
  let q := branchQuarter (z + 2 * (a : ℂ))
  have hq2 : q ^ 2 = u := branchQuarter_sq _
  have hq : q ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero hz)
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero ha hy) (branchRoot_ne_zero (slitPlane_ne_zero hs))
  have hP := saddleExactModeRelativeScale_hasDerivAt k a hz ha hy hs
  have hS := saddleExactModeRelativeShear_hasDerivAt k a hy
  have hL : HasDerivAt L !![p * p', w'; 0, 0] z := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hP
    · exact hS
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have hShift : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hGD := (branchGauge_hasDerivAt hz).scomp z hShift
  have hG : HasDerivAt G (G z * ((1 / (4 * (z + 2 * (a : ℂ)))) • sigma1)) z := by
    apply hGD.differentiableAt.hasDerivAt.congr_deriv
    rw [← saddleBranchGauge_log_derivative a hz]
    change deriv G z = G z * (branchGaugeInv (z + 2 * (a : ℂ)) * deriv G z)
    rw [← mul_assoc, show G z * branchGaugeInv (z + 2 * (a : ℂ)) = 1 from
      (branchGauge_inverse (slitPlane_ne_zero hz)).2, one_mul]
  have hF : actualSaddleSpectralModeFrame k a =ᶠ[𝓝 z] fun w => L w * G w := by
    filter_upwards [hShift.continuousAt.eventually_ne (slitPlane_ne_zero hz),
      ((hasDerivAt_id z).sub_const y).continuousAt.eventually_ne hy] with w hw hyw
    exact actualSaddleSpectralModeFrame_factor k a hw hyw
  apply ((mat2_hasDerivAt_mul hL hG).congr_of_eventuallyEq hF).congr_deriv
  rw [actualSaddleSpectralModeFrame_factor k a (slitPlane_ne_zero hz) hy]
  let J := fun r : ℂ => !![(p' + r) / 2, (p' - r) / 2; (p' + r) / 2, (p' - r) / 2]
  let D : Mat2 := (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1
  change !![p * p', w'; 0, 0] * G z + L z * (G z * D) =
    (L z * G z) * (J (w' / (p * u)) + D)
  rw [mul_add, ← mul_assoc (L z)]
  have hAlg := saddleExactMode_connection_algebra (s := s) (p' := p * p') (s' := w') hp hq hq2
  rw [mul_div_cancel_left₀ _ hp] at hAlg
  exact congrArg (fun M : Mat2 => M + (L z * G z) * D) hAlg

end WP.Analysis.PainleveKapaevSaddleActual
