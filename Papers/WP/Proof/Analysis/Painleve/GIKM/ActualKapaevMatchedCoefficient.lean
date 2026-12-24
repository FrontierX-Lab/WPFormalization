import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentParametrix
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSpectralQuotient

/-! Exact algebra of the original spectral frames matched to the same bare exterior frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise Topology

private lemma upperStokes_product (u v : ℂ) : upperStokes u * upperStokes v = upperStokes (u + v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma upperStokes_identity : upperStokes 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

private lemma upperStokes_determinant (u : ℂ) : (upperStokes u).det = 1 := by
  simp [upperStokes, Matrix.det_fin_two]

private lemma det_correction_of_matching {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0)
    (k : ℤ) (x : ℂ) (P : Mat2)
    (hP : P * kapaevFiveComponentBareFrame a z = upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) *
      actualEntireMatrix k x z) : P.det = 1 := by
  have hD := congrArg Matrix.det hP
  rw [Matrix.det_mul, Matrix.det_mul, kapaevFiveComponentBareFrame_det hz, upperStokes_determinant,
    actualEntireMatrix_det, one_mul] at hD
  linear_combination -hD

/-- The exact original Hamiltonian-normalized quotient in the common shifted frame. -/
theorem actualKapaevShearedEntireRatio_eq_matchedQuotient {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0)
    (k j : ℤ) (x : ℂ) (P Q : Mat2)
    (hP : P * kapaevFiveComponentBareFrame a z = upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) *
      actualEntireMatrix k x z)
    (hQ : Q * kapaevFiveComponentBareFrame a z = upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) *
      actualEntireMatrix j x z) :
    actualKapaevShearedEntireRatio k j x z =
      upperStokes (4 * (a : ℂ) ^ 3 - actualKapaevH j x) * (P * Q.adjugate) *
        upperStokes (-(4 * (a : ℂ) ^ 3 - actualKapaevH j x)) := by
  let B := kapaevFiveComponentBareFrame a z
  let A := 4 * (a : ℂ) ^ 3
  let H := actualKapaevH k x
  let J := actualKapaevH j x
  let Φ := actualEntireMatrix k x z
  let Ψ := actualEntireMatrix j x z
  let Ψi := actualEntireMatrixInverse j x z
  have hd : Q.det = 1 := det_correction_of_matching hz j x Q hQ
  have hi : Q.adjugate * Q = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have hΨ : Ψ * Ψi = 1 := (actualEntireMatrix_inverse j x z).2
  have hB : B * Ψi = Q.adjugate * upperStokes (J - A) := calc
    _ = Q.adjugate * ((Q * B) * Ψi) := by
      simp only [← mul_assoc, hi, one_mul]
    _ = _ := by rw [hQ, mul_assoc, hΨ, mul_one]
  have hΦ : Φ = upperStokes (A - H) * (P * B) := by
    rw [hP, ← mul_assoc, upperStokes_product, show A - H + (H - A) = 0 by ring,
      upperStokes_identity, one_mul]
  change upperStokes (H - J) * (Φ * Ψi) =
    upperStokes (A - J) * (P * Q.adjugate) * upperStokes (-(A - J))
  calc
    _ = ((upperStokes (H - J) * upperStokes (A - H)) * P) * (B * Ψi) := by
      rw [hΦ]
      simp only [mul_assoc]
    _ = _ := by
      rw [upperStokes_product, show H - J + (A - H) = A - J by ring, hB,
        show -(A - J) = J - A by ring]
      simp only [mul_assoc]

/-- At the original reference ray, matching to both Lax frames gives the literal diagonal coefficient. -/
theorem actualKapaevShearedEntireRatio_coefficient_of_common_parametrix {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f g : KapaevFiveComponentMatrixDensity ρ) (k j : ℤ)
    {x : ℂ} (hk : x ∈ actualKapaevRegularSet k) (hj : x ∈ actualKapaevRegularSet j)
    (hMatch : ∀ᶠ r : ℝ in atTop, let z := spectralConeRay r (Real.pi / 5)
      kapaevFiveComponentCorrectionMatrix a ρ f z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH k x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix k x z ∧
      kapaevFiveComponentCorrectionMatrix a ρ g z * kapaevFiveComponentBareFrame a z =
        upperStokes (actualKapaevH j x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix j x z) :
    ((actualKapaevY k x - actualKapaevY j x) - (actualKapaevH k x - actualKapaevH j x) ^ 2) / 2 =
      (kapaevFiveComponentCorrectionCoefficient a ρ f - kapaevFiveComponentCorrectionCoefficient a ρ g) 0 0 +
        (4 * (a : ℂ) ^ 3 - actualKapaevH j x) *
          (kapaevFiveComponentCorrectionCoefficient a ρ f - kapaevFiveComponentCorrectionCoefficient a ρ g) 1 0 := by
  let z (r : ℝ) := spectralConeRay r (Real.pi / 5)
  have hNZ : ∀ᶠ r : ℝ in atTop, z r + 2 * (a : ℂ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (2 * ‖(a : ℂ)‖)] with r hr
    have hr' : 0 ≤ r := (by positivity : 0 ≤ 2 * ‖(a : ℂ)‖).trans hr.le
    intro he
    have hContra : z r = -(2 * (a : ℂ)) := eq_neg_of_add_eq_zero_left he
    have hNorm := congrArg norm hContra
    rw [spectralConeRay_norm hr', norm_neg, norm_mul, Complex.norm_two] at hNorm
    exact hr.ne hNorm.symm
  have hD : ∀ᶠ r : ℝ in atTop, (kapaevFiveComponentCorrectionMatrix a ρ g (z r)).det = 1 := by
    filter_upwards [hNZ, hMatch] with r hr hm
    exact det_correction_of_matching hr j x _ hm.2
  have hQ := tendsto_kapaevFiveComponentSpectralQuotient_diagonal h f g
    (4 * (a : ℂ) ^ 3 - actualKapaevH j x) hD
  have hδ : 0 < Real.pi / 10 := by positivity
  have hδ' : Real.pi / 10 < Real.pi / 5 := by linarith [Real.pi_pos]
  have hφ : Real.pi / 5 ∈ Icc (Real.pi / 10) (2 * Real.pi / 5 - Real.pi / 10) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  apply tendsto_nhds_unique (tendsto_actualKapaevShearedEntireRatio_diagonal k j hk hj hδ hδ' hφ)
  apply hQ.congr'
  filter_upwards [hNZ, hMatch] with r hr hm
  rw [actualKapaevShearedEntireRatio_eq_matchedQuotient hr k j x _ _ hm.1 hm.2]

end WP.Analysis.PainleveKapaevSaddleActual
