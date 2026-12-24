import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSpectralQuotient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentParametrix

/-! Read the original two-frame coefficient from its two physical corrections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private theorem upperStokes_mul_exact (b c : ℂ) :
    upperStokes b * upperStokes c = upperStokes (b + c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upperStokes_zero_exact : upperStokes 0 = (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

private theorem upperStokes_neg_mul_exact (b : ℂ) : upperStokes (-b) * upperStokes b = 1 := by
  rw [upperStokes_mul_exact, neg_add_cancel, upperStokes_zero_exact]

private theorem actualKapaevShearedEntireRatio_eq_divided {a : ℝ} {k j : ℤ} {x z : ℂ}
    {P Q : Mat2} (hQdet : Q.det = 1)
    (hP : P * kapaevFiveComponentBareFrame a z =
      upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix k x z)
    (hQ : Q * kapaevFiveComponentBareFrame a z =
      upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix j x z) :
    let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
    actualKapaevShearedEntireRatio k j x z = upperStokes c * (P * Q.adjugate) * upperStokes (-c) := by
  let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
  let S := kapaevFiveComponentBareFrame a z * actualEntireMatrixInverse j x z * upperStokes c
  have hc : actualKapaevH j x - 4 * (a : ℂ) ^ 3 = -c := by dsimp [c]; ring
  have hSQ : Q * S = 1 := calc
    _ = ((Q * kapaevFiveComponentBareFrame a z) * actualEntireMatrixInverse j x z) *
        upperStokes c := by simp only [S, mul_assoc]
    _ = (upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) *
        (actualEntireMatrix j x z * actualEntireMatrixInverse j x z)) * upperStokes c := by
      rw [hQ, mul_assoc (upperStokes _)]
    _ = 1 := by rw [(actualEntireMatrix_inverse j x z).2, mul_one, hc, upperStokes_neg_mul_exact]
  have hS : Q.adjugate = S := by
    calc
      _ = Q.adjugate * (Q * S) := by rw [hSQ, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, hQdet, one_smul, one_mul]
  dsimp only
  change actualKapaevShearedEntireRatio k j x z = upperStokes c * (P * Q.adjugate) * upperStokes (-c)
  rw [hS, actualKapaevShearedEntireRatio]
  have hC : upperStokes c * upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) =
      upperStokes (actualKapaevH k x - actualKapaevH j x) := by
    rw [upperStokes_mul_exact]
    congr 1
    unfold c
    ring
  calc
    _ = (upperStokes c * (P * kapaevFiveComponentBareFrame a z)) * actualEntireMatrixInverse j x z := by
      rw [hP, ← mul_assoc (upperStokes c), hC, mul_assoc]
    _ = _ := by
      unfold S
      simp only [mul_assoc, upperStokes_mul_exact, add_neg_cancel, upperStokes_zero_exact, mul_one]

/-- The exact scalar ratio coefficient from two normalized outer matrices and their difference. -/
theorem actualKapaevShearedEntireRatio_coefficient_of_matrix_limits {a : ℝ} {k j : ℤ} {x : ℂ}
    (hk : x ∈ actualKapaevRegularSet k) (hj : x ∈ actualKapaevRegularSet j)
    (P Q : ℝ → Mat2) (D : Mat2)
    (hD : Tendsto (fun r => spectralConeRay r (Real.pi / 5) • (P r - Q r)) atTop (𝓝 D))
    (hQ : Tendsto Q atTop (𝓝 1))
    (hK : ∀ᶠ r : ℝ in atTop,
      let z := spectralConeRay r (Real.pi / 5)
      P r * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix k x z)
    (hJ : ∀ᶠ r : ℝ in atTop,
      let z := spectralConeRay r (Real.pi / 5)
      Q r * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix j x z ∧
        (Q r).det = 1) :
    let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
    ((actualKapaevY k x - actualKapaevY j x) - (actualKapaevH k x - actualKapaevH j x) ^ 2) / 2 =
      D 0 0 + c * D 1 0 := by
  let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
  have hδ : 0 < Real.pi / 10 := by positivity [Real.pi_pos]
  have hδπ : Real.pi / 10 < Real.pi / 5 := by linarith only [Real.pi_pos]
  have hφ : Real.pi / 5 ∈ Icc (Real.pi / 10) (2 * Real.pi / 5 - Real.pi / 10) :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hR := tendsto_actualKapaevShearedEntireRatio_diagonal k j hk hj hδ hδπ hφ
  have hQuot := tendsto_kapaevSpectralQuotient_diagonal
    (fun r => spectralConeRay r (Real.pi / 5)) P Q D c hD hQ (hJ.mono fun _ hr => hr.2)
  apply tendsto_nhds_unique hR
  apply hQuot.congr'
  filter_upwards [hK, hJ] with r hrK hrJ
  let z := spectralConeRay r (Real.pi / 5)
  have hMat := actualKapaevShearedEntireRatio_eq_divided hrJ.2 hrK hrJ.1
  exact congrArg (fun M : Mat2 => z * (M 0 0 - 1)) hMat.symm

/-- The diagonal scalar coefficient is the difference of the actual reconstructed coefficients,
including the exact finite Hamiltonian shear. -/
theorem actualKapaevShearedEntireRatio_coefficient_of_two_reconstructions {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f g : KapaevFiveComponentMatrixDensity ρ) {k j : ℤ} {x : ℂ}
    (hk : x ∈ actualKapaevRegularSet k) (hj : x ∈ actualKapaevRegularSet j)
    (hK : ∀ᶠ r : ℝ in atTop,
      let z := spectralConeRay r (Real.pi / 5)
      kapaevFiveComponentCorrectionMatrix a ρ f z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix k x z)
    (hJ : ∀ᶠ r : ℝ in atTop,
      let z := spectralConeRay r (Real.pi / 5)
      kapaevFiveComponentCorrectionMatrix a ρ g z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix j x z ∧
        (kapaevFiveComponentCorrectionMatrix a ρ g z).det = 1) :
    let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
    let D := kapaevFiveComponentCorrectionCoefficient a ρ f -
      kapaevFiveComponentCorrectionCoefficient a ρ g
    ((actualKapaevY k x - actualKapaevY j x) - (actualKapaevH k x - actualKapaevH j x) ^ 2) / 2 =
      D 0 0 + c * D 1 0 := by
  let c := 4 * (a : ℂ) ^ 3 - actualKapaevH j x
  have hδ : 0 < Real.pi / 10 := by positivity [Real.pi_pos]
  have hδπ : Real.pi / 10 < Real.pi / 5 := by linarith only [Real.pi_pos]
  have hφ : Real.pi / 5 ∈ Icc (Real.pi / 10) (2 * Real.pi / 5 - Real.pi / 10) :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hR := tendsto_actualKapaevShearedEntireRatio_diagonal k j hk hj hδ hδπ hφ
  have hQ := tendsto_kapaevFiveComponentSpectralQuotient_diagonal h f g c (hJ.mono fun _ hr => hr.2)
  apply tendsto_nhds_unique hR
  apply hQ.congr'
  filter_upwards [hK, hJ] with r hrK hrJ
  let z := spectralConeRay r (Real.pi / 5)
  have hMat := actualKapaevShearedEntireRatio_eq_divided hrJ.2 hrK hrJ.1
  exact congrArg (fun M : Mat2 => z * (M 0 0 - 1)) hMat.symm

end WP.Analysis.PainleveKapaevSaddleActual
