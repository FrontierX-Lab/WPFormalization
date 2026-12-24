import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModesDerivative
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeInverse
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerEntireMatrix

/-! The original entire spectral columns satisfy the exact shifted Volterra differential equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveInfinityActual PainleveKapaevActual PainleveSpectralParameter
open PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

/-- The residual in the original first-column equation after extracting its exact shifted phase. -/
def originalSaddleModeResidual (a : ℝ) (z : ℂ) : Mat2 :=
  (actualSaddleSpectralEigenvalue 0 a z - saddleSpectralModelEigenvalue a z) • sigma3 -
    saddleExactModeLogDerivative 0 a z

private lemma differentiableAt_actualModeInverse (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0)
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) : DifferentiableAt ℂ (actualSaddleSpectralModeFrameInv k a) z := by
  let p := saddleExactModeRelativeScale k a
  let q := saddleExactModeRelativeShear k a
  have hp : p z ≠ 0 := mul_ne_zero (div_ne_zero ha hy) (branchRoot_ne_zero (slitPlane_ne_zero hs))
  have hP := (saddleExactModeRelativeScale_hasDerivAt k a hz ha hy hs).differentiableAt.inv hp
  have hQ := (saddleExactModeRelativeShear_hasDerivAt k a hy).differentiableAt
  have hRel : DifferentiableAt ℂ (saddleExactModeRelativeGaugeInv k a) z := by
    apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hP
    · exact hP.neg.mul hQ
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  have hShift : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hQuarter := ((branchQuarter_hasDerivAt hz).scomp z hShift).differentiableAt
  have hQ₀ : branchQuarter (z + 2 * (a : ℂ)) ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero hz)
  have hG : DifferentiableAt ℂ (fun w => branchGaugeInv (w + 2 * (a : ℂ))) z := by
    unfold branchGaugeInv
    have hDiag : DifferentiableAt ℂ (fun w : ℂ =>
        (!![(branchQuarter (w + 2 * (a : ℂ)))⁻¹, 0; 0, branchQuarter (w + 2 * (a : ℂ))] : Mat2)) z := by
      apply differentiableAt_pi.mpr
      intro i
      apply differentiableAt_pi.mpr
      intro j
      fin_cases i <;> fin_cases j
      · exact hQuarter.inv hQ₀
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact hQuarter
    exact (mat2_hasDerivAt_mul (hasDerivAt_const z infinityUnit) hDiag.hasDerivAt).differentiableAt
  exact (mat2_hasDerivAt_mul hG.hasDerivAt hRel.hasDerivAt).differentiableAt

/-- The original Lax matrix in the actual exact spectral eigenbasis. -/
theorem original_saddleExactModeFrame_equation (k : ℤ) (a : ℝ) {z : ℂ} {F : ℂ → Mat2}
    (hz : z + 2 * a ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0)
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) (hF : HasDerivAt F (actualLaxA k z (-6 * (a : ℂ) ^ 2) * F z) z) :
    let M := fun w => actualSaddleSpectralModeFrameInv k a w * F w
    HasDerivAt M ((actualSaddleSpectralEigenvalue k a z • sigma3 -
      saddleExactModeLogDerivative k a z) * M z) z := by
  let T := actualSaddleSpectralModeFrame k a
  let Ti := actualSaddleSpectralModeFrameInv k a
  let M := fun w => Ti w * F w
  let p := saddleExactModeRelativeScale k a
  let B := saddleExactModeLogDerivative k a z
  let J : Mat2 := actualSaddleSpectralEigenvalue k a z • sigma3
  have hp : p z ≠ 0 := mul_ne_zero (div_ne_zero ha hy) (branchRoot_ne_zero (slitPlane_ne_zero hs))
  have hInv := actualSaddleSpectralModeFrame_inverse (k := k) (a := a) (slitPlane_ne_zero hz) hy hp
  have hP := (saddleExactModeRelativeScale_hasDerivAt k a hz ha hy hs).continuousAt
  have hShift : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hY : ContinuousAt (fun w : ℂ => w - actualKapaevY k (-6 * (a : ℂ) ^ 2)) z := by fun_prop
  have hLocal : F =ᶠ[𝓝 z] fun w => T w * M w := by
    filter_upwards [hShift.continuousAt.eventually_ne (slitPlane_ne_zero hz),
      hY.eventually_ne hy, hP.eventually_ne hp] with w hw hwy hwp
    change F w = T w * (Ti w * F w)
    rw [← mul_assoc, (actualSaddleSpectralModeFrame_inverse (k := k) (a := a) hw hwy hwp).2, one_mul]
  have hTZ : T z * M z = F z := hLocal.eq_of_nhds.symm
  have hT := actualSaddleSpectralModeFrame_hasDerivAt k a hz ha hy hs
  have hI := differentiableAt_actualModeInverse k a hz ha hy hs
  have hMO := (mat2_hasDerivAt_mul hI.hasDerivAt hF).differentiableAt.hasDerivAt
  have e := ((mat2_hasDerivAt_mul hT hMO).congr_of_eventuallyEq hLocal).unique hF
  have hA := actualLaxA_mul_saddleSpectralModeFrame k a z
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) (branchRoot_ne_zero (slitPlane_ne_zero hz))) hy
  change T z * B * M z + T z * deriv M z = actualLaxA k z (-6 * (a : ℂ) ^ 2) * F z at e
  rw [← hTZ, ← mul_assoc (actualLaxA _ _ _), hA, mul_assoc, mul_assoc, ← mul_add] at e
  have hInvZ : Ti z * T z = 1 := hInv.1
  have e' : B * M z + deriv M z = J * M z := calc
    _ = Ti z * (T z * (B * M z + deriv M z)) := by rw [← mul_assoc (Ti z) (T z), hInvZ, one_mul]
    _ = Ti z * (T z * (J * M z)) := congrArg (fun P : Mat2 => Ti z * P) e
    _ = _ := by rw [← mul_assoc (Ti z) (T z), hInvZ, one_mul]
  apply hMO.congr_deriv
  rw [sub_mul]
  exact eq_sub_of_add_eq (add_comm (deriv M z) (B * M z) ▸ e')

/-- The first-column phase extraction exposes the exact residual matrix on the original branch. -/
theorem original_saddleExactModeFrame_normalized_equation (k : ℤ) (a : ℝ) {z : ℂ} {F : ℂ → Mat2}
    (hz : z + 2 * a ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0)
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) (hF : HasDerivAt F (actualLaxA k z (-6 * (a : ℂ) ^ 2) * F z) z) :
    let N := fun w => exp (-kapaevG a w) • (actualSaddleSpectralModeFrameInv k a w * F w)
    let D := saddleSpectralModelEigenvalue a z
    let ε := (actualSaddleSpectralEigenvalue k a z - D) • sigma3 - saddleExactModeLogDerivative k a z
    HasDerivAt N ((D • (sigma3 - 1) + ε) * N z) z := by
  let M := fun w => actualSaddleSpectralModeFrameInv k a w * F w
  let D := saddleSpectralModelEigenvalue a z
  let μ := actualSaddleSpectralEigenvalue k a z
  let B := saddleExactModeLogDerivative k a z
  let E := exp (-kapaevG a z)
  have hM := original_saddleExactModeFrame_equation k a hz ha hy hs hF
  have hExp := (Complex.hasDerivAt_exp (-kapaevG a z)).comp z
    (kapaevG_hasDerivAt_saddle a hz).neg
  apply (hExp.smul hM).congr_deriv
  change E • ((μ • sigma3 - B) * M z) + (E * -D) • M z =
    (D • (sigma3 - 1) + ((μ - D) • sigma3 - B)) * (E • M z)
  rw [Matrix.mul_smul, ← smul_smul, ← smul_add]
  congr 1
  simp only [smul_sub, sub_smul, add_mul, sub_mul, Matrix.smul_mul, one_mul, neg_smul]
  abel

end WP.Analysis.PainleveKapaevSaddleActual
