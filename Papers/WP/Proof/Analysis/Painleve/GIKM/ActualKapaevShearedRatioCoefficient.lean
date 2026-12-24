import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPrintedMatrixPrecision
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDegenerateStokesProduct

/-! The Hamiltonian shear and the diagonal coefficient of the original frame ratio. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix PainleveInfinityActual PainleveVerticalActual

/-- The two original coefficients in powers of the inverse spectral square root. -/
def kapaevPrintedJet (H y z : ℂ) : Mat2 :=
  !![1 - H * z + H ^ 2 / 2 * z ^ 2, y / 2 * z ^ 2;
    y / 2 * z ^ 2, 1 + H * z + H ^ 2 / 2 * z ^ 2]

theorem kapaevPrintedJet_eq_original (k : ℤ) (x lam : ℂ) :
    kapaevPrintedJet (actualKapaevH k x) (actualKapaevY k x) (branchRoot lam)⁻¹ =
      printedSecondPolynomial k x lam := by
  have hZ : ((branchRoot lam)⁻¹) ^ 2 = lam⁻¹ := by rw [inv_pow, branchRoot_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kapaevPrintedJet, printedSecondPolynomial, hZ, sigma3, sigma1]
  all_goals ring

/-- The quartic coefficient contributed by the two printed spectral jets. -/
def kapaevPrintedRatioFourth (H J y v : ℂ) : ℂ :=
  (H ^ 2 * J ^ 2 - y * v + y * J ^ 2 - v * H ^ 2) / 4 +
    (H - J) * (H ^ 2 * J - H * J ^ 2 + v * H - y * J) / 2

/-- The diagonal of the normalized ratio after the original Hamiltonian shear. -/
def kapaevShearedRatioDiagonal (H J : ℂ) (z : ℂ) (P Q : Mat2) : ℂ :=
  let R := infinityUnit * (P * Q.adjugate) * infinityUnit
  R 0 0 + (H - J) * z * R 1 0

/-- For the original printed jets the shear subtracts half the squared Hamiltonian difference. -/
theorem kapaevShearedRatioDiagonal_printed (H J y v z : ℂ) :
    kapaevShearedRatioDiagonal H J z (kapaevPrintedJet H y z) (kapaevPrintedJet J v z) =
      1 + ((y - v) - (H - J) ^ 2) / 2 * z ^ 2 + kapaevPrintedRatioFourth H J y v * z ^ 4 := by
  let P := kapaevPrintedJet H y z * (kapaevPrintedJet J v z).adjugate
  have hR : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, sqrtTwo_sq]
  have h₀ : (infinityUnit * P * infinityUnit) 0 0 =
      (P 0 0 + P 0 1 + P 1 0 + P 1 1) / 2 := calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (P 0 0 + P 0 1 + P 1 0 + P 1 1) := by
      simp only [infinityUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    _ = _ := by rw [hR]; ring
  have h₁ : (infinityUnit * P * infinityUnit) 1 0 =
      (P 0 0 + P 0 1 - P 1 0 - P 1 1) / 2 := calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (P 0 0 + P 0 1 - P 1 0 - P 1 1) := by
      simp only [infinityUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    _ = _ := by rw [hR]; ring
  change (infinityUnit * P * infinityUnit) 0 0 +
    (H - J) * z * (infinityUnit * P * infinityUnit) 1 0 = _
  rw [h₀, h₁]
  simp only [P, kapaevPrintedJet, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  unfold kapaevPrintedRatioFourth
  ring

/-- The original gauge and inverse gauge give the same sheared ratio entry. -/
theorem kapaevShearedRatioDiagonal_eq_gauged {lam : ℂ} (hlam : lam ≠ 0)
    (H J : ℂ) (P Q : Mat2) :
    (upperStokes (H - J) * (branchGauge lam * (P * Q.adjugate) * branchGaugeInv lam)) 0 0 =
      kapaevShearedRatioDiagonal H J (branchRoot lam)⁻¹ P Q := by
  let U := infinityUnit * (P * Q.adjugate) * infinityUnit
  let q := branchQuarter lam
  have hq : q ≠ 0 := branchQuarter_ne_zero hlam
  have hq₂ : q ^ 2 = branchRoot lam := branchQuarter_sq lam
  have hMat : branchGauge lam * (P * Q.adjugate) * branchGaugeInv lam =
      !![q, 0; 0, q⁻¹] * U * !![q⁻¹, 0; 0, q] := by
    simp only [branchGauge, branchGaugeInv, q, U, mul_assoc]
  rw [hMat, ← hq₂]
  change (upperStokes (H - J) * (!![q, 0; 0, q⁻¹] * U * !![q⁻¹, 0; 0, q])) 0 0 =
    U 0 0 + (H - J) * (q ^ 2)⁻¹ * U 1 0
  simp only [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one]
  field_simp [hq] <;> ring

end WP.Analysis.PainleveKapaevActual
