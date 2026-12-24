import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevUniformAiryMatching

/-! The actual matching-circle correction in the physical matrix gauge. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual ActualAiry
open scoped Matrix.Norms.Elementwise

/-- Original exterior gauge including the separated saddle factor. -/
def kapaevSaddleOuterGauge (a : ℝ) (σ u : ℂ) : Mat2 :=
  actualSaddleModel a σ (u - 2 * (a : ℂ)) * branchGauge u

/-- Inverse original exterior gauge including the exact nilpotent inverse. -/
def kapaevSaddleOuterGaugeInv (a : ℝ) (σ u : ℂ) : Mat2 :=
  let z := u - 2 * (a : ℂ)
  branchGaugeInv u * ((1 : Mat2) -
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a)

/-- The literal comparison of the interior model with the exterior inverse. -/
def kapaevAirySaddlePhysicalMatch (a : ℝ) (σ u : ℂ) : Mat2 :=
  let z := u - 2 * (a : ℂ)
  kapaevAirySaddleLocalModel a σ u *
    Matrix.diagonal ![exp (-kapaevG a z), exp (kapaevG a z)] * kapaevSaddleOuterGaugeInv a σ u

/-- The exponentials cancel before estimating the physical matching-circle correction. -/
theorem kapaevAirySaddlePhysicalMatch_eq {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) :
    kapaevAirySaddlePhysicalMatch a σ u = kapaevSaddleOuterGauge a σ u *
        kapaevAirySaddleNormalizedLocalModel a σ u * kapaevSaddleOuterGaugeInv a σ u := by
  let z := u - 2 * (a : ℂ)
  let P := actualSaddleModel a σ z
  let Q := (1 : Mat2) -
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
  let G := branchGauge u
  let Gi := branchGaugeInv u
  let L := kapaevAirySaddleLocalModel a σ u
  let D := Matrix.diagonal ![exp (-kapaevG a z), exp (kapaevG a z)]
  have hQ : P * Q = 1 := (actualSaddleModel_inverse ha σ z).1
  have hG : G * Gi = 1 := (branchGauge_inverse (slitPlane_ne_zero hu)).2
  change L * D * (Gi * Q) = (P * G) * ((Gi * Q) * L * D) * (Gi * Q)
  calc
    _ = ((P * Q) * L * D) * (Gi * Q) := by rw [hQ, one_mul]
    _ = ((P * (G * Gi) * Q) * L * D) * (Gi * Q) := by rw [hG, mul_one]
    _ = _ := by simp only [mul_assoc]

lemma mat2_norm_mul_le (A B : Mat2) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have hPos : 0 ≤ 2 * ‖A‖ * ‖B‖ := by positivity
  apply (Matrix.norm_le_iff hPos).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm B)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- The actual physical match keeps the conjugated Airy coefficient and has
an error controlled by the same exact exterior gauge on the original disk. -/
theorem kapaevAirySaddlePhysicalMatch_error {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) (hDisk : ‖u‖ ≤ a) (hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3)
    (hOffRay : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    let H := kapaevSaddleOuterGauge a σ u
    let K := kapaevSaddleOuterGaugeInv a σ u
    let T := (1 : Mat2) - kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient
    ‖kapaevAirySaddlePhysicalMatch a σ u - H * T * K‖ ≤ 4 * ‖H‖ * ‖K‖ *
      (airySectorErrorConstant (Real.pi / 3) / (9 * a ^ 2 * ‖u‖ ^ 3)) := by
  dsimp only
  rw [kapaevAirySaddlePhysicalMatch_eq ha σ hu, ← sub_mul, ← mul_sub]
  let H := kapaevSaddleOuterGauge a σ u
  let K := kapaevSaddleOuterGaugeInv a σ u
  let D := kapaevAirySaddleNormalizedLocalModel a σ u -
    (1 - kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)
  let E := airySectorErrorConstant (Real.pi / 3) / (9 * a ^ 2 * ‖u‖ ^ 3)
  have hE : ‖D‖ ≤ E := kapaevAirySaddleLocalModel_matching ha σ hu hDisk hLarge hOffRay
  change ‖H * D * K‖ ≤ 4 * ‖H‖ * ‖K‖ * E
  calc
    _ ≤ 2 * ‖H * D‖ * ‖K‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖H‖ * ‖D‖) * ‖K‖ := by gcongr; exact mat2_norm_mul_le H D
    _ ≤ 2 * (2 * ‖H‖ * E) * ‖K‖ := by gcongr
    _ = _ := by ring

end WP.Analysis.PainleveKapaevSaddleActual
