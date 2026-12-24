import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryCoordinate
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNormalizedAiryInfinity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualParameterCommonTail

/-! The Airy frame with the same phase ordering as the shifted outer model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix
open PainleveInfinityActual PainleveKapaevActual PainleveSpectralActual ActualAiry
open scoped Topology Matrix.Norms.Elementwise

/-- The holomorphic left prefactor in the turning-point coordinate. -/
def kapaevAiryLocalPrefactor (a : ℝ) (u : ℂ) : Mat2 :=
  let b := kapaevAiryPrefactorRoot a u
  !![b⁻¹, 0; 0, b]

/-- The four-cone Airy frame in the original simple turning-point coordinate. -/
def kapaevAiryLocalR (a : ℝ) (u : ℂ) : Mat2 :=
  kapaevAiryLocalPrefactor a u * normalizedAiryR (kapaevAiryCoordinate a u)

/-- Match with the same phase order as the original shifted model. -/
def kapaevAiryNormalizedLocalR (a : ℝ) (u : ℂ) : Mat2 :=
  branchGaugeInv u * kapaevAiryLocalR a u *
    Matrix.diagonal ![exp (-kapaevG a (u - 2 * (a : ℂ))),
      exp (kapaevG a (u - 2 * (a : ℂ)))]

/-- In the Airy ordering appropriate to the shifted model, the full
normalized local frame is exactly the original normalized Airy R. -/
theorem kapaevAiryNormalizedLocalR_eq {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ < 5 * a)
    (hz : kapaevAiryCoordinate a u ≠ 0) :
    kapaevAiryNormalizedLocalR a u = normalizedAiryRNorm (kapaevAiryCoordinate a u) := by
  let z := kapaevAiryCoordinate a u
  let D := kapaevAiryLocalPrefactor a u
  obtain ⟨hGauge, hPhase⟩ := kapaevAiryGaugeAndPhase_of_slit ha hu hNorm
  change D * branchGauge z = branchGauge u at hGauge
  have hInverse : branchGaugeInv u * D = branchGaugeInv z := calc
    _ = branchGaugeInv u * (D * (branchGauge z * branchGaugeInv z)) := by
      rw [(branchGauge_inverse hz).2, mul_one]
    _ = branchGaugeInv u * (D * branchGauge z) * branchGaugeInv z := by
      simp only [mul_assoc]
    _ = _ := by rw [hGauge, (branchGauge_inverse (slitPlane_ne_zero hu)).1, one_mul]
  change branchGaugeInv u * (D * normalizedAiryR z) *
    Matrix.diagonal ![exp (-kapaevG a (u - 2 * (a : ℂ))), exp (kapaevG a (u - 2 * (a : ℂ)))] = _
  rw [← mul_assoc (branchGaugeInv u), hInverse, hPhase, neg_neg,
    branchGaugeInv_eq_airy_leading_inverse]
  rfl

/-- Uniform matching on every off-ray preimage in the original slit
turning neighborhood. The leading coefficient uses the exact Airy coordinate. -/
theorem kapaevAiryLocalR_error {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ∈ slitPlane)
    (hNorm : ‖u‖ ≤ 5 * a / 2)
    (hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3)
    (hOffRay : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    ‖kapaevAiryNormalizedLocalR a u -
        (1 - kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant (Real.pi / 3) / (9 * a ^ 2 * ‖u‖ ^ 3) := by
  let z := kapaevAiryCoordinate a u
  have hLower : 9 * a ^ 2 * ‖u‖ ^ 3 ≤ ‖z‖ ^ 3 :=
    norm_kapaevAiryCoordinate_cubed_lower ha hNorm
  have hz : 1 ≤ ‖z‖ := by
    by_contra! h
    have hp : ‖z‖ ^ 3 < 1 ^ 3 :=
      pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at hp
    exact hp.not_ge (hLarge.trans hLower)
  have hz₀ : z ≠ 0 := by
    intro hz₀
    rw [hz₀, norm_zero] at hz
    norm_num at hz
  have hFirst :
      ‖normalizedAiryRNorm z - (1 - z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
        airySectorErrorConstant (Real.pi / 3) * ‖z‖ ^ (-3 : ℝ) :=
    normalizedAiryR_uniform_first_correction hOffRay hz
  have hComparison :
      airySectorErrorConstant (Real.pi / 3) * ‖z‖ ^ (-3 : ℝ) ≤
        airySectorErrorConstant (Real.pi / 3) / (9 * a ^ 2 * ‖u‖ ^ 3) := by
    have hzPow : ‖z‖ ^ (3 : ℝ) = ‖z‖ ^ (3 : ℕ) := Real.rpow_natCast _ 3
    rw [Real.rpow_neg (norm_nonneg z), hzPow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by linarith : 0 < 9 * a ^ 2 * ‖u‖ ^ 3) hLower)
      (airySectorErrorConstant_pos (Real.pi / 3)).le
  have hRad : ‖u‖ < 5 * a := by linarith
  have hMatch : kapaevAiryNormalizedLocalR a u = normalizedAiryRNorm z :=
    kapaevAiryNormalizedLocalR_eq (a := a) (u := u) ha hu hRad hz₀
  change ‖kapaevAiryNormalizedLocalR a u -
      (1 - z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤ _
  calc
    _ = ‖normalizedAiryRNorm z -
        (1 - z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ :=
      congrArg (fun M : Mat2 => ‖M - (1 - z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖) hMatch
    _ ≤ _ := hFirst.trans hComparison

/-- The analytic prefactor is invertible with determinant one near the turning point. -/
theorem kapaevAiryLocalPrefactor_eventually_analyticAt_det {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u in 𝓝 0, AnalyticAt ℂ (kapaevAiryLocalPrefactor a) u ∧
      Matrix.det (kapaevAiryLocalPrefactor a u) = 1 := by
  have hA := analyticAt_kapaevAiryPrefactorRoot_zero ha
  have hB := hA.continuousAt
  have hn : ∀ᶠ u in 𝓝 0, kapaevAiryPrefactorRoot a u ≠ 0 :=
    hB.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (kapaevAiryPrefactorRoot_zero_ne_zero ha))
  filter_upwards [hA.eventually_analyticAt, hn] with u hu hn
  refine ⟨?_, ?_⟩
  · apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    fin_cases i <;> fin_cases j
    · exact hu.inv hn
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hu
  · simp [kapaevAiryLocalPrefactor, Matrix.det_fin_two, hn]

/-- The original local frame is analytic off its pulled-back rays. -/
theorem kapaevAiryLocalR_eventually_analyticAt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u in 𝓝 0, kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      AnalyticAt ℂ (kapaevAiryLocalR a) u ∧ Matrix.det (kapaevAiryLocalR a u) = -1 := by
  filter_upwards [(analyticAt_kapaevAiryCoordinate_zero a).eventually_analyticAt,
    kapaevAiryLocalPrefactor_eventually_analyticAt_det ha] with u hC hD hu
  refine ⟨?_, ?_⟩
  · exact PainleveVerticalActual.analyticAt_mat2_mul hD.1
      ((normalizedAiryR_analytic _ hu).comp hC)
  · rw [kapaevAiryLocalR, Matrix.det_mul, hD.2, normalizedAiryR_det, one_mul]

/-- The full left and right traces on an original pulled-back Airy ray
are both nontrivial, with the exact constant jump of the local frame. -/
theorem kapaevAiryLocalR_ray_traces {a : ℝ} {e : OpenPartialHomeomorph ℂ ℂ}
    (he : (e : ℂ → ℂ) = kapaevAiryCoordinate a) {u : ℂ} (hu : u ∈ e.source)
    (hD : ContinuousAt (kapaevAiryLocalPrefactor a) u)
    (j : Fin 4) {r : ℝ} (hr : 0 < r) (hRay : kapaevAiryCoordinate a u = airyRayPoint j r) :
    let side := fun k => (kapaevAiryCoordinate a) ⁻¹' airyCone k
    let value := fun k => kapaevAiryLocalPrefactor a u *
      normalizedAiryRExtension k (airyRayPoint j r)
    NeBot (𝓝[side (airyRayMinusCone j)] u) ∧
    NeBot (𝓝[side (airyRayPlusCone j)] u) ∧
    Tendsto (kapaevAiryLocalR a) (𝓝[side (airyRayMinusCone j)] u)
      (𝓝 (value (airyRayMinusCone j))) ∧
    Tendsto (kapaevAiryLocalR a) (𝓝[side (airyRayPlusCone j)] u)
      (𝓝 (value (airyRayPlusCone j))) ∧
    value (airyRayPlusCone j) = value (airyRayMinusCone j) * normalizedAiryRJump j := by
  dsimp only
  have hmap (k : Fin 4) :
      map (kapaevAiryCoordinate a) (𝓝[(kapaevAiryCoordinate a) ⁻¹' airyCone k] u) =
        𝓝[airyCone k] airyRayPoint j r := by
    simpa only [he, hRay] using e.map_nhdsWithin_preimage_eq hu (airyCone k)
  obtain ⟨hLeft, hRight, htLeft, htRight, hJump⟩ := normalizedAiryR_ray_traces j hr
  have hTrace (k : Fin 4)
      (hk : Tendsto normalizedAiryR (𝓝[airyCone k] airyRayPoint j r)
        (𝓝 (normalizedAiryRExtension k (airyRayPoint j r)))) :
      Tendsto (kapaevAiryLocalR a) (𝓝[(kapaevAiryCoordinate a) ⁻¹' airyCone k] u)
        (𝓝 (kapaevAiryLocalPrefactor a u * normalizedAiryRExtension k (airyRayPoint j r))) :=
    (hD.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hk.comp (show Tendsto (kapaevAiryCoordinate a) _ _ from (hmap k).le))
  refine ⟨?_, ?_, hTrace _ htLeft, hTrace _ htRight, ?_⟩
  · rw [← hmap] at hLeft
    exact (Filter.map_neBot_iff _).mp hLeft
  · rw [← hmap] at hRight
    exact (Filter.map_neBot_iff _).mp hRight
  · rw [hJump, mul_assoc]

end WP.Analysis.PainleveKapaevSaddleActual
