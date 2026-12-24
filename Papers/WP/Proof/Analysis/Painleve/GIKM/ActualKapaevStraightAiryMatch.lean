import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightAiryComparison
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevInverseCircleJumpDensity

/-! The physical matching matrix for the straight-sector Airy frame. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix ActualAiry PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual

/-- The residual from moving a curved Airy jump to its straight physical ray. -/
def kapaevAiryAlignmentResidual (a : ℝ) (u s : ℂ) : Mat2 :=
  exp (-2 * kapaevG a (u - 2 * (a : ℂ))) •
    (branchGauge u * kapaevExteriorStokesResidual s * branchGaugeInv u)

/-- The straight inner frame times the inverse exterior frame. -/
def kapaevStraightAiryMatch (a : ℝ) (u : ℂ) : Mat2 :=
  let G := kapaevG a (u - 2 * (a : ℂ))
  kapaevStraightAiryLocalR a u * (phaseDiagonal (-G) * branchGaugeInv u)

private lemma shiftedGaugeInv_mul {u : ℂ} (hu : u ∈ slitPlane) (G : ℂ) :
    (phaseDiagonal (-G) * branchGaugeInv u) * (branchGauge u * phaseDiagonal G) = 1 := by
  calc
    _ = phaseDiagonal (-G) * (branchGaugeInv u * branchGauge u) * phaseDiagonal G := by
      simp only [mul_assoc]
    _ = 1 := by
      rw [(branchGauge_inverse (slitPlane_ne_zero hu)).1, mul_one, (phaseDiagonal_inverse G).2]

private lemma kapaevAirySaddlePhysicalMatch_zero (a : ℝ) (u : ℂ) :
    let G := kapaevG a (u - 2 * (a : ℂ))
    kapaevAirySaddlePhysicalMatch a 0 u =
      kapaevAiryLocalR a u * (phaseDiagonal (-G) * branchGaugeInv u) := by
  intro G
  have hD : Matrix.diagonal ![exp (-G), exp G] = phaseDiagonal (-G) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal]
  unfold kapaevAirySaddlePhysicalMatch
  change kapaevAirySaddleLocalModel a 0 u * Matrix.diagonal ![exp (-G), exp G] *
      kapaevSaddleOuterGaugeInv a 0 u = _
  rw [hD]
  simp [kapaevAirySaddleLocalModel, kapaevSaddleOuterGaugeInv, actualSaddleModel, mul_assoc]

/-- The straight matching matrix differs from the curved one by a conjugated lower factor. -/
theorem kapaevStraightAiryMatch_eq_adjusted {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a)
    (hU : u ∈ normalizedAiryDomain) (hZ : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    ∃ s : ℂ, (s = 0 ∨ s = I ∨ s = -I) ∧
      kapaevStraightAiryMatch a u = kapaevAirySaddlePhysicalMatch a 0 u *
        (1 + kapaevAiryAlignmentResidual a u s) ∧
      (s ≠ 0 → 2 * Real.pi / 3 ≤ |arg u| ∧
        |arg (kapaevAiryCoordinate a u)| ≤ 2 * Real.pi / 3) := by
  obtain ⟨s, hs, hLocal, hAngles⟩ := kapaevStraightAiryLocalR_eq_adjusted ha hu hNorm hU hZ
  let G := kapaevG a (u - 2 * (a : ℂ))
  let P := branchGauge u * phaseDiagonal G
  let Q := phaseDiagonal (-G) * branchGaugeInv u
  have hQ : Q * P = 1 := shiftedGaugeInv_mul hu G
  have hJ : P * lowerStokes s * Q = 1 + kapaevAiryAlignmentResidual a u s :=
    kapaevShiftedLowerStokes_conjugation hu G s
  refine ⟨s, hs, ?_, hAngles⟩
  rw [← hJ, kapaevAirySaddlePhysicalMatch_zero, kapaevStraightAiryMatch, hLocal]
  change (kapaevAiryLocalR a u * lowerStokes s) * Q =
    (kapaevAiryLocalR a u * Q) * (P * lowerStokes s * Q)
  calc
    _ = kapaevAiryLocalR a u * (Q * P) * lowerStokes s * Q := by rw [hQ, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem det_one_add_kapaevAiryAlignmentResidual {a : ℝ} {u : ℂ} (hu : u ∈ slitPlane)
    (s : ℂ) : (1 + kapaevAiryAlignmentResidual a u s).det = 1 := by
  let G := kapaevG a (u - 2 * (a : ℂ))
  let P := branchGauge u * phaseDiagonal G
  let Q := phaseDiagonal (-G) * branchGaugeInv u
  have hQ : Q * P = 1 := shiftedGaugeInv_mul hu G
  have hJ : P * lowerStokes s * Q = 1 + kapaevAiryAlignmentResidual a u s :=
    kapaevShiftedLowerStokes_conjugation hu G s
  have hd : (lowerStokes s).det = 1 := by simp [lowerStokes, Matrix.det_fin_two]
  have hp := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hp
  rw [← hJ, Matrix.det_mul, Matrix.det_mul, hd, mul_one, hp]

/-- The exact straight matching matrix has determinant one at all ordinary matching points. -/
theorem det_kapaevStraightAiryMatch {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ∈ slitPlane)
    (hNorm : ‖u‖ ≤ a) (hU : u ∈ normalizedAiryDomain)
    (hZ : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) : (kapaevStraightAiryMatch a u).det = 1 := by
  obtain ⟨s, _, hM, _⟩ := kapaevStraightAiryMatch_eq_adjusted ha hu hNorm hU hZ
  rw [hM, Matrix.det_mul, det_kapaevAirySaddlePhysicalMatch ha 0 hu (by linarith only [ha, hNorm])
    hZ, det_one_add_kapaevAiryAlignmentResidual hu, mul_one]

end WP.Analysis.PainleveKapaevSaddleActual
