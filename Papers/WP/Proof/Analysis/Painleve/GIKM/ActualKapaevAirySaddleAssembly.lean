import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryLocalR
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleTurningDiskSeparation

/-! The original Airy piece with the separated original saddle factor. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set
open PainleveInfinityActual PainleveKapaevActual ActualAiry
open scoped Topology Matrix.Norms.Elementwise

/-- The original saddle factor has determinant one at every spectral input. -/
theorem actualSaddleModel_det {a : ℝ} (ha : 0 < a) (σ z : ℂ) :
    (actualSaddleModel a σ z).det = 1 := by
  let r : ℂ := Real.sqrt (3 * a)
  let k : ℂ := σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 3 * a)).ne'
  change Matrix.det (1 + k • (!![1, -r; r⁻¹, -1] : Mat2)) = 1
  simp [Matrix.det_fin_two, smul_eq_mul]
  field_simp [hr]
  ring

/-- The common analytic saddle factor multiplies the original local Airy piece on the left. -/
def kapaevAirySaddleLocalModel (a : ℝ) (σ u : ℂ) : Mat2 :=
  actualSaddleModel a σ (u - 2 * (a : ℂ)) * kapaevAiryLocalR a u

private lemma turningDisk_shift_norm {a : ℝ} {u : ℂ} (hu : ‖u‖ ≤ a) :
    ‖(u - 2 * (a : ℂ)) + (2 * a : ℝ)‖ ≤ a := by
  simpa only [ofReal_mul, ofReal_ofNat, sub_add_cancel] using hu

/-- The combined piece is holomorphic at nearby off-ray points and has the original determinant. -/
theorem kapaevAirySaddleLocalModel_eventually_analytic {a : ℝ} (ha : 0 < a) (σ : ℂ) :
    ∀ᶠ u : ℂ in 𝓝 0, kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      AnalyticAt ℂ (kapaevAirySaddleLocalModel a σ) u ∧
        (kapaevAirySaddleLocalModel a σ u).det = -1 := by
  have hBall : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ ≤ a := by
    have h := continuous_norm.continuousAt (x := (0 : ℂ))
    exact h.eventually_le_const (by simpa using ha)
  filter_upwards [hBall, kapaevAiryLocalR_eventually_analyticAt ha] with u hu hA hRay
  obtain ⟨hA, hDet⟩ := hA hRay
  have hS := actualSaddleModel_analyticAt_turningDisk ha σ (turningDisk_shift_norm hu)
  have hShift : AnalyticAt ℂ (fun z : ℂ => z - 2 * (a : ℂ)) u := analyticAt_id.sub analyticAt_const
  have hS' : AnalyticAt ℂ (fun v : ℂ => actualSaddleModel a σ (v - 2 * (a : ℂ))) u :=
    hS.comp (f := fun v : ℂ => v - 2 * (a : ℂ)) (x := u) hShift
  refine ⟨PainleveVerticalActual.analyticAt_mat2_mul hS' hA, ?_⟩
  rw [kapaevAirySaddleLocalModel, Matrix.det_mul, actualSaddleModel_det ha, hDet, one_mul]

private lemma tendsto_mat2_mul {X : Type*} {l : Filter X} {F G : X → Mat2} {A B : Mat2}
    (hF : Tendsto F l (𝓝 A)) (hG : Tendsto G l (𝓝 B)) :
    Tendsto (fun x => F x * G x) l (𝓝 (A * B)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF i) k).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG k) j)

/-- Multiplying by the separated saddle factor preserves the exact actual Airy jumps. -/
theorem kapaevAirySaddleLocalModel_ray_traces {a : ℝ} (ha : 0 < a) (σ : ℂ)
    {e : OpenPartialHomeomorph ℂ ℂ} (he : (e : ℂ → ℂ) = kapaevAiryCoordinate a)
    {u : ℂ} (hu : u ∈ e.source) (hDisk : ‖u‖ ≤ a) (hD : ContinuousAt (kapaevAiryLocalPrefactor a) u)
    (j : Fin 4) {r : ℝ} (hr : 0 < r) (hRay : kapaevAiryCoordinate a u = airyRayPoint j r) :
    let side := fun k => (kapaevAiryCoordinate a) ⁻¹' airyCone k
    let value := fun k => actualSaddleModel a σ (u - 2 * (a : ℂ)) *
      (kapaevAiryLocalPrefactor a u * normalizedAiryRExtension k (airyRayPoint j r))
    NeBot (𝓝[side (airyRayMinusCone j)] u) ∧
    NeBot (𝓝[side (airyRayPlusCone j)] u) ∧
    Tendsto (kapaevAirySaddleLocalModel a σ) (𝓝[side (airyRayMinusCone j)] u)
      (𝓝 (value (airyRayMinusCone j))) ∧
    Tendsto (kapaevAirySaddleLocalModel a σ) (𝓝[side (airyRayPlusCone j)] u)
      (𝓝 (value (airyRayPlusCone j))) ∧
    value (airyRayPlusCone j) = value (airyRayMinusCone j) * normalizedAiryRJump j := by
  obtain ⟨hNeMinus, hNePlus, hTMinus, hTPlus, hJump⟩ :=
    kapaevAiryLocalR_ray_traces he hu hD j hr hRay
  have hS := actualSaddleModel_analyticAt_turningDisk ha σ (turningDisk_shift_norm hDisk)
  have hShift : AnalyticAt ℂ (fun z : ℂ => z - 2 * (a : ℂ)) u := analyticAt_id.sub analyticAt_const
  have hS' : AnalyticAt ℂ (fun v : ℂ => actualSaddleModel a σ (v - 2 * (a : ℂ))) u :=
    hS.comp (f := fun v : ℂ => v - 2 * (a : ℂ)) (x := u) hShift
  have hCont := hS'.continuousAt
  refine ⟨hNeMinus, hNePlus, ?_, ?_, ?_⟩
  · dsimp only [kapaevAirySaddleLocalModel]
    exact tendsto_mat2_mul (hCont.tendsto.mono_left nhdsWithin_le_nhds) hTMinus
  · dsimp only [kapaevAirySaddleLocalModel]
    exact tendsto_mat2_mul (hCont.tendsto.mono_left nhdsWithin_le_nhds) hTPlus
  · dsimp only at hJump ⊢
    simp only [hJump, mul_assoc]

/-- The analytic saddle factor is removed with its original nilpotent inverse
when the combined local piece is compared in the shifted outer normalization. -/
def kapaevAirySaddleNormalizedLocalModel (a : ℝ) (σ u : ℂ) : Mat2 :=
  let z := u - 2 * (a : ℂ)
  let Pinv := (1 : Mat2) -
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
  (branchGaugeInv u * Pinv) * kapaevAirySaddleLocalModel a σ u *
    Matrix.diagonal ![exp (-kapaevG a z), exp (kapaevG a z)]

/-- This is the same exact comparison matrix as the original Airy matching. -/
theorem kapaevAirySaddleNormalizedLocalModel_eq {a : ℝ} (ha : 0 < a) (σ u : ℂ) :
    kapaevAirySaddleNormalizedLocalModel a σ u = kapaevAiryNormalizedLocalR a u := by
  let z := u - 2 * (a : ℂ)
  let P := actualSaddleModel a σ z
  let Q := (1 : Mat2) -
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
  let R := kapaevAiryLocalR a u
  let D := Matrix.diagonal ![exp (-kapaevG a z), exp (kapaevG a z)]
  have hInv : Q * P = 1 := (actualSaddleModel_inverse ha σ z).2
  change (branchGaugeInv u * Q) * (P * R) * D = branchGaugeInv u * R * D
  calc
    _ = branchGaugeInv u * ((Q * P) * R) * D := by simp only [mul_assoc]
    _ = _ := by rw [hInv, one_mul]

/-- On the original slit disk the combined comparison has the exact Airy
first coefficient and the same uniform matching error. -/
theorem kapaevAirySaddleLocalModel_matching {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) (hDisk : ‖u‖ ≤ a) (hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3)
    (hOffRay : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    ‖kapaevAirySaddleNormalizedLocalModel a σ u -
        (1 - kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant (Real.pi / 3) / (9 * a ^ 2 * ‖u‖ ^ 3) := by
  rw [kapaevAirySaddleNormalizedLocalModel_eq ha]
  exact kapaevAiryLocalR_error ha hu (by linarith) hLarge hOffRay

end WP.Analysis.PainleveKapaevSaddleActual
