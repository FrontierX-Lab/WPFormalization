import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleLaxGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact original spectral diagonalization away from the double turning point. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual

/-- The exact model eigenvalue is the derivative of the shifted phase on the slit. -/
def saddleSpectralModelEigenvalue (a : ℝ) (z : ℂ) : ℂ :=
  2 * (z - a) * branchRoot (z + 2 * a)

/-- The actual discriminant differs from the shifted model by the Hamiltonian remainder. -/
def saddleSpectralDiscriminantError (k : ℤ) (a : ℝ) : ℂ :=
  2 * (actualKapaevH k (-6 * (a : ℂ) ^ 2) - 4 * (a : ℂ) ^ 3)

/-- The actual eigenvalue on the root that agrees with the model at spectral infinity. -/
def actualSaddleSpectralEigenvalue (k : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  let d := saddleSpectralModelEigenvalue a z
  d * branchRoot (1 + saddleSpectralDiscriminantError k a / d ^ 2)

/-- The literal model square factors through the original simple and double turning points. -/
theorem saddleSpectralModelEigenvalue_sq (a : ℝ) (z : ℂ) :
    saddleSpectralModelEigenvalue a z ^ 2 = 4 * z ^ 3 - 12 * (a : ℂ) ^ 2 * z + 8 * (a : ℂ) ^ 3 := by
  unfold saddleSpectralModelEigenvalue
  rw [mul_pow, branchRoot_sq]
  ring

/-- The chosen exact spectral root squares to the negative original determinant. -/
theorem actualSaddleSpectralEigenvalue_sq (k : ℤ) (a : ℝ) (z : ℂ)
    (hd : saddleSpectralModelEigenvalue a z ≠ 0) :
    actualSaddleSpectralEigenvalue k a z ^ 2 = -(actualLaxA k z (-6 * (a : ℂ) ^ 2)).det := by
  calc
    _ = saddleSpectralModelEigenvalue a z ^ 2 + saddleSpectralDiscriminantError k a := by
      unfold actualSaddleSpectralEigenvalue
      rw [mul_pow, branchRoot_sq, mul_add, mul_one, mul_div_cancel₀]
      exact pow_ne_zero 2 hd
    _ = _ := by
      rw [actualLaxA_det, saddleSpectralModelEigenvalue_sq]
      unfold saddleSpectralDiscriminantError
      ring

private lemma branchRoot_add_one_norm_ge (z : ℂ) : 1 ≤ ‖branchRoot z + 1‖ := by
  have hRe : 0 ≤ (branchRoot z).re := by
    have hCast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [branchRoot, ← hCast, Complex.cpow_ofReal_re]
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ?_)
    exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩
  have h := re_le_norm (branchRoot z + 1)
  rw [add_re, one_re] at h
  linarith

/-- The exact eigenvalue displacement is bounded by the Hamiltonian deviation divided by the gap. -/
theorem norm_actualSaddleSpectralEigenvalue_sub_model_le (k : ℤ) (a : ℝ) (z : ℂ)
    (hd : saddleSpectralModelEigenvalue a z ≠ 0) :
    ‖actualSaddleSpectralEigenvalue k a z - saddleSpectralModelEigenvalue a z‖ ≤
      ‖saddleSpectralDiscriminantError k a‖ / ‖saddleSpectralModelEigenvalue a z‖ := by
  let d := saddleSpectralModelEigenvalue a z
  let e := saddleSpectralDiscriminantError k a
  let s := branchRoot (1 + e / d ^ 2)
  have hFact : (d * s - d) * (s + 1) * d = e := by
    have hSq : s ^ 2 - 1 = e / d ^ 2 := by
      change branchRoot (1 + e / d ^ 2) ^ 2 - 1 = _
      rw [branchRoot_sq, add_sub_cancel_left]
    calc
      _ = d ^ 2 * (s ^ 2 - 1) := by ring
      _ = _ := by rw [hSq, mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
  have hNorm := congrArg norm hFact
  rw [norm_mul, norm_mul] at hNorm
  change ‖d * s - d‖ ≤ ‖e‖ / ‖d‖
  apply (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr
  rw [← hNorm]
  have hOne : 1 ≤ ‖s + 1‖ := branchRoot_add_one_norm_ge _
  gcongr
  exact le_mul_of_one_le_right (norm_nonneg _) hOne

/-- The exact analytic eigenvectors use the same quarter root and column order as the model. -/
def actualSaddleSpectralModeFrame (k : ℤ) (a : ℝ) (z : ℂ) : Mat2 :=
  let x := -6 * (a : ℂ) ^ 2
  let c := 2 * (z - actualKapaevY k x)
  let v := deriv (actualKapaevY k) x
  let m := actualSaddleSpectralEigenvalue k a z
  ((Real.sqrt 2 : ℂ) * branchQuarter (z + 2 * a))⁻¹ •
    !![(m - v) / c, (m + v) / c; 1, -1]

/-- The original Lax coefficient acts diagonally on the two exact shifted modes. -/
theorem actualLaxA_mul_saddleSpectralModeFrame (k : ℤ) (a : ℝ) (z : ℂ)
    (hd : saddleSpectralModelEigenvalue a z ≠ 0)
    (hc : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0) :
    actualLaxA k z (-6 * (a : ℂ) ^ 2) * actualSaddleSpectralModeFrame k a z =
      actualSaddleSpectralModeFrame k a z * (actualSaddleSpectralEigenvalue k a z • sigma3) := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  let m := actualSaddleSpectralEigenvalue k a z
  let c := 2 * (z - y)
  let b := 2 * z ^ 2 + 2 * y * z + x + 2 * y ^ 2
  have hc' : c ≠ 0 := mul_ne_zero (by norm_num) hc
  have hm : m ^ 2 = v ^ 2 + b * c := by
    have h := actualSaddleSpectralEigenvalue_sq k a z hd
    rw [Matrix.det_fin_two] at h
    change m ^ 2 = -((-v) * v - b * c) at h
    linear_combination h
  unfold actualSaddleSpectralModeFrame
  change !![-v, b; c, v] *
      (((Real.sqrt 2 : ℂ) * branchQuarter (z + 2 * a))⁻¹ •
        !![(m - v) / c, (m + v) / c; 1, -1]) =
    (((Real.sqrt 2 : ℂ) * branchQuarter (z + 2 * a))⁻¹ •
      !![(m - v) / c, (m + v) / c; 1, -1]) * (m • sigma3)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma3, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc']
  · linear_combination -hm
  · linear_combination hm
  · ring
  · ring

end WP.Analysis.PainleveKapaevSaddleActual
