import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeRelativeGauge

/-! The exact original mode gauge derivative and its diagonal cancellation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual

/-- The quotient of exact and model spectral modes uses an explicit logarithmic derivative. -/
theorem saddleExactModeRelativeScale_hasDerivAt (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0)
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) :
    let x := -6 * (a : ℂ) ^ 2
    let d := saddleSpectralModelEigenvalue a
    let e := saddleSpectralDiscriminantError k a
    let s := 1 + e / d z ^ 2
    HasDerivAt (saddleExactModeRelativeScale k a)
      (saddleExactModeRelativeScale k a z *
        ((z - a)⁻¹ - (z - actualKapaevY k x)⁻¹ - e * deriv d z / (d z ^ 3 * s))) z := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let d := saddleSpectralModelEigenvalue a
  let e := saddleSpectralDiscriminantError k a
  let S := fun w => 1 + e / d w ^ 2
  let s := branchRoot (S z)
  have hU : branchRoot (z + 2 * a) ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero hz)
  have hd : d z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hU
  have hs₀ : S z ≠ 0 := slitPlane_ne_zero hs
  have hRoot : s ≠ 0 := branchRoot_ne_zero hs₀
  have hSquare : s ^ 2 = S z := branchRoot_sq _
  have hA : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const _
  have hY : HasDerivAt (fun w : ℂ => w - y) 1 z := (hasDerivAt_id z).sub_const _
  have hD := (saddleSpectralModelEigenvalue_hasDerivAt a hz).differentiableAt.hasDerivAt
  have hS := ((hasDerivAt_const z e).div (hD.pow 2) (pow_ne_zero 2 hd)).const_add 1
  have hR := (branchRoot_hasDerivAt hs).comp z hS
  unfold saddleExactModeRelativeScale
  apply ((hA.div hY hy).mul hR).congr_deriv
  change (1 * (z - y) - (z - a) * 1) / (z - y) ^ 2 * s +
      (z - a) / (z - y) * ((1 / (2 * s)) *
        ((0 * d z ^ 2 - e * (2 * d z ^ 1 * deriv d z)) / (d z ^ 2) ^ 2)) =
    (z - a) / (z - y) * s * ((z - a)⁻¹ - (z - y)⁻¹ - e * deriv d z / (d z ^ 3 * S z))
  rw [← hSquare]
  have hy' : z - y ≠ 0 := hy
  field_simp [ha, hy', hd, hRoot]
  ring

/-- The original shear has the exact inverse-square spectral derivative. -/
theorem saddleExactModeRelativeShear_hasDerivAt (k : ℤ) (a : ℝ) {z : ℂ}
    (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0) :
    let x := -6 * (a : ℂ) ^ 2
    HasDerivAt (saddleExactModeRelativeShear k a)
      (deriv (actualKapaevY k) x / (2 * (z - actualKapaevY k x) ^ 2)) z := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  have hY : HasDerivAt (fun w : ℂ => w - y) 1 z := (hasDerivAt_id z).sub_const _
  have hC := hY.const_mul (2 : ℂ)
  have hC₀ : 2 * (z - y) ≠ 0 := mul_ne_zero (by norm_num) hy
  unfold saddleExactModeRelativeShear
  apply ((hasDerivAt_const z (-v)).div hC hC₀).congr_deriv
  change (0 * (2 * (z - y)) - (-v) * (2 * 1)) / (2 * (z - y)) ^ 2 = v / (2 * (z - y) ^ 2)
  field_simp [hy]
  ring

/-- After the exact eigenframe change, the leading gauge derivative is purely off diagonal. -/
theorem saddleExactMode_connection_algebra {p s p' s' u q : ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : q ^ 2 = u) :
    let L : Mat2 := !![p, s; 0, 1]
    let G : Mat2 := !![q, 0; 0, q⁻¹] * infinityUnit
    let A := (p' / p + s' / (p * u)) / 2
    let B := (p' / p - s' / (p * u)) / 2
    (!![p', s'; 0, 0] : Mat2) * G = (L * G) * !![A, B; A, B] := by
  dsimp only
  rw [← hu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [infinityUnit, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hp, hq, sqrtTwo_ne_zero] <;> ring

end WP.Analysis.PainleveKapaevSaddleActual
