import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryLocalR

/-! The same Airy extensions selected by the straight physical sectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set ActualAiry PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private def straightAirySector (u : ℂ) : Fin 4 :=
  if u.im < 0 then
    if Real.sqrt 3 * u.re - u.im < 0 then 0 else 1
  else
    if 0 < Real.sqrt 3 * u.re + u.im then 2 else 3

/-- The entire Airy branch for the specified straight physical sector. -/
def kapaevStraightAiryExtension (a : ℝ) (j : Fin 4) (u : ℂ) : Mat2 :=
  kapaevAiryLocalPrefactor a u * normalizedAiryRExtension j (kapaevAiryCoordinate a u)

/-- The local turning model with its sector changes on straight physical rays. -/
def kapaevStraightAiryLocalR (a : ℝ) (u : ℂ) : Mat2 :=
  kapaevStraightAiryExtension a (straightAirySector u) u

theorem kapaevStraightAiryLocalR_on_cone (a : ℝ) (j : Fin 4) {u : ℂ} (hu : u ∈ airyCone j) :
    kapaevStraightAiryLocalR a u = kapaevStraightAiryExtension a j u := by
  have hSector : straightAirySector u = j := by
    fin_cases j
    · change u.im < 0 ∧ Real.sqrt 3 * u.re - u.im < 0 at hu
      simp [straightAirySector, hu.1, hu.2]
    · change u.im < 0 ∧ 0 < Real.sqrt 3 * u.re - u.im at hu
      simp [straightAirySector, hu.1, hu.2.not_gt]
    · change 0 < u.im ∧ 0 < Real.sqrt 3 * u.re + u.im at hu
      simp [straightAirySector, hu.1.not_gt, hu.2]
    · change 0 < u.im ∧ Real.sqrt 3 * u.re + u.im < 0 at hu
      simp [straightAirySector, hu.1.not_gt, hu.2.not_gt]
  rw [kapaevStraightAiryLocalR, hSector]

theorem measurable_kapaevStraightAiryLocalR_entry (a : ℝ) (i j : Fin 2) :
    Measurable (fun u => kapaevStraightAiryLocalR a u i j) := by
  have hP (i j : Fin 2) : Measurable (fun u => kapaevAiryLocalPrefactor a u i j) := by
    have h := measurable_kapaevAiryPrefactorRoot a
    fin_cases i <;> fin_cases j
    · exact h.inv
    · exact measurable_const
    · exact measurable_const
    · exact h
  have hExt (k : Fin 4) : Measurable (fun u => kapaevStraightAiryExtension a k u i j) := by
    have hA : Continuous (normalizedAiryRExtension k) :=
      continuous_iff_continuousAt.mpr fun z =>
        (normalizedAiryRExtension_entire k z (mem_univ z)).continuousAt
    have hR (i j : Fin 2) := ((continuous_apply j).comp ((continuous_apply i).comp hA)).measurable
      |>.comp (measurable_kapaevAiryCoordinate a)
    unfold kapaevStraightAiryExtension
    simp only [Matrix.mul_apply]
    fun_prop
  have hNeg : MeasurableSet {u : ℂ | u.im < 0} := isOpen_lt continuous_im continuous_const |>.measurableSet
  have hLeft : MeasurableSet {u : ℂ | Real.sqrt 3 * u.re - u.im < 0} :=
    isOpen_lt ((continuous_const.mul continuous_re).sub continuous_im) continuous_const |>.measurableSet
  have hRight : MeasurableSet {u : ℂ | 0 < Real.sqrt 3 * u.re + u.im} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_re).add continuous_im) |>.measurableSet
  have hPieces : Measurable (fun u : ℂ =>
      if u.im < 0 then
        if Real.sqrt 3 * u.re - u.im < 0 then
          kapaevStraightAiryExtension a 0 u i j else kapaevStraightAiryExtension a 1 u i j
      else
        if 0 < Real.sqrt 3 * u.re + u.im then
          kapaevStraightAiryExtension a 2 u i j else kapaevStraightAiryExtension a 3 u i j) :=
    Measurable.ite hNeg (Measurable.ite hLeft (hExt 0) (hExt 1))
      (Measurable.ite hRight (hExt 2) (hExt 3))
  convert hPieces using 1
  ext u
  simp only [kapaevStraightAiryLocalR, straightAirySector]
  split_ifs <;> rfl

/-- Each straight-sector extension is analytic on the physical disk. -/
theorem kapaevStraightAiryExtension_analyticAt {a : ℝ} (ha : 0 < a) (j : Fin 4)
    {u : ℂ} (hNorm : ‖u‖ < 5 * a) :
    AnalyticAt ℂ (kapaevStraightAiryExtension a j) u := by
  obtain ⟨hC, hR, hR₀⟩ := kapaevAiryCoordinate_analyticAt_disk ha hNorm
  have hP : AnalyticAt ℂ (kapaevAiryLocalPrefactor a) u := by
    refine AnalyticAt.pi fun i => AnalyticAt.pi fun k => ?_
    fin_cases i <;> fin_cases k
    · exact hR.inv hR₀
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hR
  exact PainleveVerticalActual.analyticAt_mat2_mul hP
    ((normalizedAiryRExtension_entire j _ (mem_univ _)).comp hC)

/-- The straight-sector extensions retain the exact Airy transition in the physical variable. -/
theorem kapaevStraightAiryExtension_jump (a : ℝ) (j : Fin 4) (u : ℂ) :
    kapaevStraightAiryExtension a (airyRayPlusCone j) u =
      kapaevStraightAiryExtension a (airyRayMinusCone j) u * normalizedAiryRJump j := by
  let z := kapaevAiryCoordinate a u
  obtain ⟨h₀, h₁, h₂, h₃⟩ := normalizedAiryR_jump_values z
  have hJump : normalizedAiryRExtension (airyRayPlusCone j) z =
      normalizedAiryRExtension (airyRayMinusCone j) z * normalizedAiryRJump j := by
    fin_cases j
    · simpa [airyRayPlusCone, airyRayMinusCone, normalizedAiryRJump] using h₀
    · simpa [airyRayPlusCone, airyRayMinusCone, normalizedAiryRJump] using h₁
    · simpa [airyRayPlusCone, airyRayMinusCone, normalizedAiryRJump] using h₂
    · simpa [airyRayPlusCone, airyRayMinusCone, normalizedAiryRJump] using h₃
  change kapaevAiryLocalPrefactor a u * normalizedAiryRExtension (airyRayPlusCone j) z = _
  rw [hJump]
  simp only [kapaevStraightAiryExtension, mul_assoc, z]

/-- The straight local model has actual two-sided limits on each physical ray. -/
theorem kapaevStraightAiryLocalR_ray_traces {a : ℝ} (ha : 0 < a)
    (j : Fin 4) {r : ℝ} (hr : 0 < r) (hNorm : ‖airyRayPoint j r‖ < 5 * a) :
    let u := airyRayPoint j r
    let jm := airyRayMinusCone j
    let jp := airyRayPlusCone j
    NeBot (𝓝[airyCone jm] u) ∧ NeBot (𝓝[airyCone jp] u) ∧
      Tendsto (kapaevStraightAiryLocalR a) (𝓝[airyCone jm] u)
        (𝓝 (kapaevStraightAiryExtension a jm u)) ∧
      Tendsto (kapaevStraightAiryLocalR a) (𝓝[airyCone jp] u)
        (𝓝 (kapaevStraightAiryExtension a jm u * normalizedAiryRJump j)) := by
  intro u jm jp
  obtain ⟨hM, hP⟩ := airyRay_full_sides_neBot j hr
  have hTrace (k : Fin 4) :
      Tendsto (kapaevStraightAiryLocalR a) (𝓝[airyCone k] u)
        (𝓝 (kapaevStraightAiryExtension a k u)) := by
    refine ((kapaevStraightAiryExtension_analyticAt ha k hNorm).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (kapaevStraightAiryLocalR_on_cone a k hv).symm
  refine ⟨hM, hP, hTrace jm, ?_⟩
  exact (kapaevStraightAiryExtension_jump a j u) ▸ hTrace jp

end WP.Analysis.PainleveKapaevSaddleActual
