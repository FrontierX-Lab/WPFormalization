import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralModeConnection

/-! The exact eigenbasis is a triangular correction of the original shifted gauge. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Filter PainleveInfinityActual PainleveKapaevActual
open scoped Topology

/-- The diagonal entry of the triangular correction, on the exact model branch. -/
def saddleExactModeRelativeScale (k : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  let x := -6 * (a : ℂ) ^ 2
  (z - a) / (z - actualKapaevY k x) *
    branchRoot (1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2)

/-- The off-diagonal entry of the triangular correction. -/
def saddleExactModeRelativeShear (k : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  let x := -6 * (a : ℂ) ^ 2
  (-(deriv (actualKapaevY k) x)) / (2 * (z - actualKapaevY k x))

/-- The original shifted gauge and the exact eigenframe differ by this literal upper triangle. -/
def saddleExactModeRelativeGauge (k : ℤ) (a : ℝ) (z : ℂ) : Mat2 :=
  !![saddleExactModeRelativeScale k a z, saddleExactModeRelativeShear k a z; 0, 1]

/-- The actual eigenframe factors by the shifted model gauge, with the original column signs. -/
theorem actualSaddleSpectralModeFrame_factor (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ≠ 0) (hc : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0) :
    actualSaddleSpectralModeFrame k a z = saddleExactModeRelativeGauge k a z *
      branchGauge (z + 2 * (a : ℂ)) := by
  let q := branchQuarter (z + 2 * (a : ℂ))
  let u := branchRoot (z + 2 * (a : ℂ))
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  let s := branchRoot (1 + saddleSpectralDiscriminantError k a /
    (saddleSpectralModelEigenvalue a z) ^ 2)
  have hq : q ≠ 0 := branchQuarter_ne_zero hz
  have hq2 : q ^ 2 = u := branchQuarter_sq _
  have hBare : branchGauge (z + 2 * (a : ℂ)) = ((Real.sqrt 2 : ℂ) * q)⁻¹ •
      (!![u, u; 1, -1] : Mat2) := by
    unfold branchGauge infinityUnit
    change (!![q, 0; 0, q⁻¹] : Mat2) * ((Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; 1, -1]) = _
    rw [← hq2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
      field_simp [hq, sqrtTwo_ne_zero]
  rw [hBare, Matrix.mul_smul]
  unfold actualSaddleSpectralModeFrame saddleExactModeRelativeGauge saddleExactModeRelativeScale
    saddleExactModeRelativeShear
  change ((Real.sqrt 2 : ℂ) * q)⁻¹ •
      (!![(actualSaddleSpectralEigenvalue k a z - v) / (2 * (z - y)),
        (actualSaddleSpectralEigenvalue k a z + v) / (2 * (z - y)); 1, -1] : Mat2) =
    ((Real.sqrt 2 : ℂ) * q)⁻¹ • (!![(z - a) / (z - y) * s, -v / (2 * (z - y)); 0, 1] *
      !![u, u; 1, -1])
  congr 1
  have hM : actualSaddleSpectralEigenvalue k a z = 2 * (z - a) * u * s := rfl
  rw [hM]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [show z - y ≠ 0 from hc] <;> ring

/-- The genuine spectral gap separates the two eigenvectors away from the turning points. -/
theorem saddleExactModeRelativeGauge_det (k : ℤ) (a : ℝ) (z : ℂ) :
    (saddleExactModeRelativeGauge k a z).det = saddleExactModeRelativeScale k a z := by
  simp [saddleExactModeRelativeGauge, Matrix.det_fin_two]

end WP.Analysis.PainleveKapaevSaddleActual
