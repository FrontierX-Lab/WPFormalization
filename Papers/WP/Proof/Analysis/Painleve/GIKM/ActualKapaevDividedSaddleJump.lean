import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleBranches
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleNormalSide

/-! The literal saddle residual for the divided original Lax frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix AddCircle MeasureTheory ActualAiry PainleveKapaevActual
open PainleveVerticalActual PainleveInfinityActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

private lemma correction_transport {F₁ F₂ P₁ P₂ U J R : Mat2}
    (h₁ : P₁.det = -1) (h₂ : P₂.det = -1) (hF : F₂ = F₁ * J) (hP : R * P₂ = P₁ * J) :
    U * F₂ * (-P₂.adjugate) = U * F₁ * (-P₁.adjugate) * R := by
  have hI₁ : (-P₁.adjugate) * P₁ = 1 := by
    rw [neg_mul, adjugate_mul, h₁, neg_one_smul, neg_neg]
  have hI₂ : P₂ * (-P₂.adjugate) = 1 := by
    rw [mul_neg, mul_adjugate, h₂, neg_one_smul, neg_neg]
  calc
    _ = U * (F₁ * J) * (-P₂.adjugate) := by rw [hF]
    _ = U * F₁ * ((-P₁.adjugate) * (P₁ * J)) * (-P₂.adjugate) := by
      rw [← mul_assoc (-P₁.adjugate), hI₁, one_mul]
      simp only [mul_assoc]
    _ = _ := by rw [← hP]; simp only [mul_assoc, hI₂, mul_one]

private lemma continuousAt_actualParametrix_of_outside {a ρ : ℝ} {z : ℂ}
    (hRad : a * ρ < ‖z + 2 * (a : ℂ)‖) (hShift : z + 2 * (a : ℂ) ∈ slitPlane) :
    ContinuousAt (kapaevFiveComponentParametrix a ρ) z := by
  have h := (kapaevFiveComponentBareFrame_analyticAt (a := a) hShift).continuousAt
  have hU : Continuous (fun w : ℂ => w + 2 * (a : ℂ)) := continuous_id.add continuous_const
  refine h.congr ?_
  filter_upwards [hU.norm.continuousAt.eventually_const_lt hRad] with w hw
  exact (kapaevFiveComponentParametrix_eq_bare hw.le).symm

/-- The actual quotient of the original Lax frame has the exact nonlinear saddle residual. -/
theorem actualKapaevDeformedCorrection_saddle_jump {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ q : ℝ ∂volume,
      let z := saddleContour a q
      let W := Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)).1.2 q))
      ∃ rightFrame leftFrame : Mat2,
        Tendsto (actualKapaevDeformedCorrection a ρ x) (𝓝[saddlePlusSide a] z) (𝓝 rightFrame) ∧
        Tendsto (actualKapaevDeformedCorrection a ρ x) (𝓝[saddleMinusSide a] z) (𝓝 leftFrame) ∧
        rightFrame = leftFrame * (1 + W) := by
  filter_upwards [volume.ae_ne (0 : ℝ),
    kapaevFiveComponentResidual_saddle_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with q hq hRes
  let z := saddleContour a q
  let B := kapaevFiveComponentBareFrame a z
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  have hS := saddleContour_shift_slit h.positiveScale q
  obtain ⟨hFR, hFL⟩ := actualDividedSaddleBranch_tendsto_sides h hx hq
  let F := actualCyclicUpperFrame 0 x z
  let G := actualCyclicUpperFrame (if q < 0 then -1 else 2) x z
  have hFG : F = G * upperStokes (if q < 0 then actualPhysicalSaddleMultiplier x - I
      else actualPhysicalSaddleMultiplier x) := by
    have hJ := actualCyclicPhysicalFrameJumps hx hZero z
    by_cases hq' : q < 0
    · simpa only [F, G, ite_eq_left hq'] using hJ.1
    · simpa only [F, G, ite_eq_right hq'] using hJ.2.1
  have hD := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hS)
  exact ⟨U * F * (-B.adjugate), U * G * (-B.adjugate),
    hFR, hFL, correction_transport hD hD hFG hRes⟩

/-- The divided original frame has the actual nonlinear jump on the physical positive segment. -/
theorem actualKapaevDeformedCorrection_positiveSegment_jump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      let z := kapaevPositiveAiryTailPoint a ρ s
      let W := Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)).2 s))
      ∃ upperFrame lowerFrame : Mat2,
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (z + (e : ℂ) * I))
          (𝓝[>] 0) (𝓝 upperFrame) ∧
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (z + (e : ℂ) * (-I)))
          (𝓝[>] 0) (𝓝 lowerFrame) ∧ upperFrame = lowerFrame * (1 + W) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
    kapaevFiveComponentResidual_positive_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with s hm hRes
  let t := a * (ρ + s) - 2 * a
  let z := kapaevPositiveAiryTailPoint a ρ s
  let B := kapaevFiveComponentBareFrame a z
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  have hT : z = (t : ℂ) := rfl
  have hPos : 0 < a * (ρ + s) := mul_pos h.positiveScale (add_pos h.positiveRadius hm.1)
  have hRe : z + 2 * (a : ℂ) = ((a * (ρ + s) : ℝ) : ℂ) := by
    change kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ) = _
    rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel]
  have hL : -2 * a < t := by dsimp only [t]; linarith only [hPos]
  have hR : t < a := by
    have hb : ρ + s < 3 := by linarith only [hm.2]
    have hA := mul_lt_mul_of_pos_left hb h.positiveScale
    dsimp only [t]
    linarith only [hA]
  have hS : z + 2 * (a : ℂ) ∈ slitPlane := by
    rw [hRe]
    exact Or.inl (by simpa only [ofReal_re] using hPos)
  have hOutside : a * ρ < ‖z + 2 * (a : ℂ)‖ := by
    rw [hRe, norm_real, Real.norm_eq_abs, abs_of_pos hPos]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right ρ hm.1) h.positiveScale
  have hC := (continuousAt_actualParametrix_of_outside hOutside hS).tendsto
  rw [kapaevFiveComponentParametrix_eq_bare hOutside.le] at hC
  have hI : Continuous (fun M : Mat2 => -M.adjugate) := continuous_id.matrix_adjugate.neg
  have hC' := hI.continuousAt.tendsto.comp hC
  obtain ⟨hFU, hFL⟩ := actualDeformedSpectralFrame_realSegment_traces h.positiveScale hx hL hR
  rw [← hT] at hFU hFL
  have hOffset (d : ℂ) : Tendsto (fun e : ℝ => z + (e : ℂ) * d) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hc : ContinuousAt (fun e : ℝ => z + (e : ℂ) * d) 0 := by fun_prop
    simpa only [ofReal_zero, zero_mul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hD := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hS)
  exact ⟨_, _, (hFU.const_mul U).mul (hC'.comp (hOffset I)),
    (hFL.const_mul U).mul (hC'.comp (hOffset (-I))),
    correction_transport hD hD (actualCyclicPhysicalFrameJumps hx hZero z).2.2.1 hRes⟩

private def localAiryFrameIndex : Fin 4 → ℤ := ![3, 2, -1, -2]

/-- A divided extension of one original Airy branch across its physical boundaries. -/
def actualDividedAiryBranch (a : ℝ) (x : ℂ) (j : Fin 4) (z : ℂ) : Mat2 :=
  upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) *
    actualCyclicUpperFrame (localAiryFrameIndex j) x z *
    (-Matrix.adjugate (kapaevStraightAiryExtension a j (z + 2 * (a : ℂ))))

/-- Each divided Airy branch is analytic throughout the disk of the original Airy chart. -/
theorem actualDividedAiryBranch_analyticAt {a : ℝ} (ha : 0 < a) {x z : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (j : Fin 4)
    (hz : ‖z + 2 * (a : ℂ)‖ < 5 * a) :
    AnalyticAt ℂ (actualDividedAiryBranch a x j) z := by
  have hEntire : Differentiable ℂ (actualCyclicUpperFrame (localAiryFrameIndex j) x) :=
    fun w => (actualCyclicUpperFrame_hasDerivAt _ hx w).differentiableAt
  have hA := hEntire.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hB : AnalyticAt ℂ (fun w : ℂ => kapaevStraightAiryExtension a j (w + 2 * (a : ℂ))) z :=
    (kapaevStraightAiryExtension_analyticAt ha j hz).comp
      (f := fun w : ℂ => w + 2 * (a : ℂ)) (analyticAt_id.add analyticAt_const)
  exact analyticAt_mat2_mul (analyticAt_mat2_mul analyticAt_const hA)
    (analyticAt_mat2_adjugate hB).neg

theorem actualDividedAiryBranch_eq_zero {a : ℝ} (ha : 0 < a) {x z : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (hz : ‖z + 2 * (a : ℂ)‖ < 5 * a) (j : Fin 4) :
    actualDividedAiryBranch a x j z = actualDividedAiryBranch a x 0 z := by
  let u := z + 2 * (a : ℂ)
  let P (i : Fin 4) := kapaevStraightAiryExtension a i u
  let F (i : Fin 4) := actualCyclicUpperFrame (localAiryFrameIndex i) x z
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  have hD (i : Fin 4) : (P i).det = -1 := kapaevStraightAiryExtension_det ha i hz
  have hJF := actualCyclicPhysicalFrameJumps hx hZero z
  have hF01 : F 1 = F 0 * lowerStokes I := hJF.2.2.2.2.1
  have hF12 : F 2 = F 1 * upperStokes I := hJF.2.2.1
  have hF23 : F 3 = F 2 * lowerStokes I := hJF.2.2.2.1
  have hP01 : P 1 = P 0 * lowerStokes I := by
    exact kapaevStraightAiryExtension_jump a 0 u
  have hP12 : P 2 = P 1 * upperStokes I := by
    exact kapaevStraightAiryExtension_jump a 1 u
  have hP23 : P 3 = P 2 * lowerStokes I := by
    exact kapaevStraightAiryExtension_jump a 2 u
  have step {i k : Fin 4} {J : Mat2} (hF : F k = F i * J) (hP : P k = P i * J) :
      actualDividedAiryBranch a x k z = actualDividedAiryBranch a x i z := by
    have hG := correction_transport (U := U) (R := 1) (hD i) (hD k) hF
      (show 1 * P k = P i * J by rwa [one_mul])
    simpa only [actualDividedAiryBranch, U, F, P, u, mul_one] using hG
  fin_cases j
  · rfl
  · exact step hF01 hP01
  · exact (step hF12 hP12).trans (step hF01 hP01)
  · exact (step hF23 hP23).trans ((step hF12 hP12).trans (step hF01 hP01))

/-- The divided original frame extends holomorphically through every interior ray and the turning center. -/
theorem actualKapaevDeformedCorrection_extends_inside_circle {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∃ F : ℂ → Mat2, AnalyticOnNhd ℂ F {z | ‖z + 2 * (a : ℂ)‖ < a * ρ} ∧
      ∀ z, ‖z + 2 * (a : ℂ)‖ < a * ρ → z ∉ kapaevDeformedSpectralContour a →
        actualKapaevDeformedCorrection a ρ x z = F z := by
  have hr : a * ρ ≤ 5 * a :=
    (mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le).trans (by linarith [h.positiveScale])
  refine ⟨actualDividedAiryBranch a x 0, ?_, ?_⟩
  · intro z hz
    have h5 : ‖z + 2 * (a : ℂ)‖ < 5 * a := (show ‖z + 2 * (a : ℂ)‖ < a * ρ from hz).trans_le hr
    exact actualDividedAiryBranch_analyticAt h.positiveScale hx 0 h5
  · intro z hz hOff
    obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour h.positiveScale hOff
    have h5 := hz.trans_le hr
    have eq_on_sector (i : Fin 4) (hCone : z + 2 * (a : ℂ) ∈ airyCone i)
        (hIndex : kapaevDeformedFrameIndex j = localAiryFrameIndex i) :
        actualKapaevDeformedCorrection a ρ x z = actualDividedAiryBranch a x 0 z := by
      rw [actualKapaevDeformedCorrection, actualDeformedSpectralFrame_eq h.positiveScale x hj,
        kapaevFiveComponentParametrix_eq_straightAiry hz, kapaevStraightAiryLocalR_on_cone a i hCone,
        hIndex]
      exact actualDividedAiryBranch_eq_zero h.positiveScale hx hZero h5 i
    fin_cases j
    · have hPos : z ∈ saddlePlusSide a := hj
      obtain ⟨q, hq⟩ := saddleContour_height_surjective h.positiveScale z.im
      have hLt := (saddleContour_re_lower h.positiveScale q).trans_lt (hPos q hq)
      have hRe : z.re + 2 * a ≤ ‖z + 2 * (a : ℂ)‖ := by
        simpa [Complex.add_re, Complex.mul_re] using re_le_norm (z + 2 * (a : ℂ))
      have hA := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
      rw [mul_one] at hA
      linarith only [hLt, hRe, hz, hA, h.positiveScale]
    · apply eq_on_sector 2 _ rfl
      change 0 < (z + 2 * (a : ℂ)).im ∧
        0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im
      have hCone := hj.2
      change 0 < z.im ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) + z.im at hCone
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hCone
    · apply eq_on_sector 3 _ rfl
      change 0 < (z + 2 * (a : ℂ)).im ∧
        Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im < 0
      have hCone := hj.2
      change 0 < z.im ∧ Real.sqrt 3 * (z.re + 2 * a) + z.im < 0 at hCone
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hCone
    · apply eq_on_sector 0 _ rfl
      change (z + 2 * (a : ℂ)).im < 0 ∧
        Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im < 0
      have hCone := hj.2
      change z.im < 0 ∧ Real.sqrt 3 * (z.re + 2 * a) - z.im < 0 at hCone
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hCone
    · apply eq_on_sector 1 _ rfl
      change (z + 2 * (a : ℂ)).im < 0 ∧
        0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im
      have hCone := hj.2
      change z.im < 0 ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) - z.im at hCone
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hCone

theorem kapaev_upperPhysicalRay_eq_scaled (a r : ℝ) :
    kapaevPhysicalUpperRay a (a * r / 2) = kapaevAiryScaledLeftRay a 1 r := by
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext
  · simp [kapaevPhysicalUpperRay, kapaevAiryScaledLeftRay, kapaevAiryLeftHalfDirection,
      pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    nlinarith only [congrArg (fun u : ℝ => a * r * u) hS]
  · simp [kapaevPhysicalUpperRay, kapaevAiryScaledLeftRay, kapaevAiryLeftHalfDirection,
      pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring

theorem kapaev_lowerPhysicalRay_eq_scaled (a r : ℝ) :
    kapaevPhysicalLowerRay a (a * r / 2) = kapaevAiryScaledLeftRay a (-1) r := by
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext
  · simp [kapaevPhysicalLowerRay, kapaevAiryScaledLeftRay, kapaevAiryLeftHalfDirection,
      pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    nlinarith only [congrArg (fun u : ℝ => a * r * u) hS]
  · simp [kapaevPhysicalLowerRay, kapaevAiryScaledLeftRay, kapaevAiryLeftHalfDirection,
      pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring

private lemma spectralCorrection_trace_horizontal {a ρ : ℝ} {x z : ℂ} {F : Mat2}
    (hOut : a * ρ < ‖z + 2 * (a : ℂ)‖) (hS : z + 2 * (a : ℂ) ∈ slitPlane) (d : ℂ)
    (hF : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ) * d))
      (𝓝[>] 0) (𝓝 F)) :
    Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (z + (e : ℂ) * d))
      (𝓝[>] 0) (𝓝 (upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * F *
        (-Matrix.adjugate (kapaevFiveComponentBareFrame a z)))) := by
  have hC := (continuousAt_actualParametrix_of_outside hOut hS).tendsto
  rw [kapaevFiveComponentParametrix_eq_bare hOut.le] at hC
  have hI : Continuous (fun M : Mat2 => -M.adjugate) := continuous_id.matrix_adjugate.neg
  have hO : Tendsto (fun e : ℝ => z + (e : ℂ) * d) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hc : ContinuousAt (fun e : ℝ => z + (e : ℂ) * d) 0 := by fun_prop
    simpa only [ofReal_zero, zero_mul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (hF.const_mul _).mul (hI.continuousAt.tendsto.comp (hC.comp hO))

private lemma spectralCorrection_horizontal_jump {a ρ : ℝ} {x z : ℂ} {Fminus Fplus W J : Mat2}
    (hOut : a * ρ < ‖z + 2 * (a : ℂ)‖) (hS : z + 2 * (a : ℂ) ∈ slitPlane)
    (dminus dplus : ℂ)
    (hFm : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ) * dminus))
      (𝓝[>] 0) (𝓝 Fminus))
    (hFp : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (z + (e : ℂ) * dplus))
      (𝓝[>] 0) (𝓝 Fplus))
    (hF : Fplus = Fminus * J)
    (hP : (1 + W) * kapaevFiveComponentBareFrame a z = kapaevFiveComponentBareFrame a z * J) :
    ∃ Rminus Rplus : Mat2,
      Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (z + (e : ℂ) * dminus))
        (𝓝[>] 0) (𝓝 Rminus) ∧
      Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (z + (e : ℂ) * dplus))
        (𝓝[>] 0) (𝓝 Rplus) ∧ Rplus = Rminus * (1 + W) := by
  have hD := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hS)
  exact ⟨_, _, spectralCorrection_trace_horizontal hOut hS dminus hFm,
    spectralCorrection_trace_horizontal hOut hS dplus hFp, correction_transport hD hD hF hP⟩

-- The two actual physical density components retain their typed L² coercions.
set_option maxHeartbeats 500000 in
/-- The outgoing exterior arms have the exact original nonlinear lower jump factors. -/
theorem actualKapaevDeformedCorrection_exterior_jumps {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      let zP := kapaevAiryScaledLeftRay a 1 (ρ + s)
      let zN := kapaevAiryScaledLeftRay a (-1) (ρ + s)
      let f i j := kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)
      let WP := Matrix.of (fun i j => ((f i j).1.1.2.1 s))
      let WN := Matrix.of (fun i j => ((f i j).1.1.2.2 s))
      (∃ rightFrame leftFrame : Mat2,
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (zP + (e : ℂ)))
          (𝓝[>] 0) (𝓝 rightFrame) ∧
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (zP + (e : ℂ) * (-1)))
          (𝓝[>] 0) (𝓝 leftFrame) ∧ leftFrame = rightFrame * (1 + WP)) ∧
      (∃ rightFrame leftFrame : Mat2,
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (zN + (e : ℂ)))
          (𝓝[>] 0) (𝓝 rightFrame) ∧
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x (zN + (e : ℂ) * (-1)))
          (𝓝[>] 0) (𝓝 leftFrame) ∧ rightFrame = leftFrame * (1 + WN)) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    kapaevFiveComponentResidual_left_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with s hs hRes
  let r := ρ + s
  let t := a * r / 2
  let zP := kapaevAiryScaledLeftRay a 1 r
  let zN := kapaevAiryScaledLeftRay a (-1) r
  have hs' : 0 < s := hs
  have hr : 0 < r := add_pos h.positiveRadius hs'
  have ht : 0 < t := div_pos (mul_pos h.positiveScale hr) (by norm_num)
  have hP := kapaev_upperPhysicalRay_eq_scaled a r
  have hN := kapaev_lowerPhysicalRay_eq_scaled a r
  have hOutside (ε : ℝ) (he : ε ^ 2 = 1) :
      a * ρ < ‖kapaevAiryScaledLeftRay a ε r + 2 * (a : ℂ)‖ :=
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right ρ hs') h.positiveScale).trans_eq
      (norm_kapaevExteriorDisplacement h.positiveScale he hr.le).symm
  have hShiftP : zP + 2 * (a : ℂ) ∈ slitPlane := by
    right
    change (kapaevAiryScaledLeftRay a 1 r + 2 * (a : ℂ)).im ≠ 0
    rw [← hP]
    simpa [kapaevPhysicalUpperRay, Complex.add_im, Complex.mul_im] using
      (show a ≠ 0 ∧ r ≠ 0 from ⟨h.positiveScale.ne', hr.ne'⟩)
  have hShiftN : zN + 2 * (a : ℂ) ∈ slitPlane := by
    right
    change (kapaevAiryScaledLeftRay a (-1) r + 2 * (a : ℂ)).im ≠ 0
    rw [← hN]
    simpa [kapaevPhysicalLowerRay, Complex.add_im, Complex.mul_im] using
      (show a ≠ 0 ∧ r ≠ 0 from ⟨h.positiveScale.ne', hr.ne'⟩)
  obtain ⟨hPR, hPL⟩ := actualDeformedSpectralFrame_upperRay_traces h.positiveScale hx ht
  obtain ⟨hNR, hNL⟩ := actualDeformedSpectralFrame_lowerRay_traces h.positiveScale hx ht
  rw [hP] at hPR hPL
  rw [hN] at hNR hNL
  constructor
  · have hRight : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (zP + (e : ℂ) * 1))
        (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame (-1) x zP)) := by simpa only [mul_one] using hPR
    have hF : actualCyclicUpperFrame (-2) x zP = actualCyclicUpperFrame (-1) x zP * lowerStokes I :=
      (actualCyclicPhysicalFrameJumps hx hZero zP).2.2.2.1
    have hJump := spectralCorrection_horizontal_jump (hOutside 1 (by norm_num)) hShiftP 1 (-1)
      hRight hPL hF hRes.1
    simpa only [mul_one] using hJump
  · have hRight : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x (zN + (e : ℂ) * 1))
        (𝓝[>] 0) (𝓝 (actualCyclicUpperFrame 2 x zN)) := by simpa only [mul_one] using hNR
    have hF : actualCyclicUpperFrame 2 x zN = actualCyclicUpperFrame 3 x zN * lowerStokes I :=
      (actualCyclicPhysicalFrameJumps hx hZero zN).2.2.2.2.1
    obtain ⟨leftFrame, rightFrame, hL, hR, hJump⟩ :=
      spectralCorrection_horizontal_jump (hOutside (-1) (by norm_num)) hShiftN (-1) 1
        hNL hRight hF hRes.2
    exact ⟨rightFrame, leftFrame, by simpa only [mul_one] using hR, hL, hJump⟩

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev dividedAngularMeasure : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle

def spectralSector_of_airyCone : Fin 4 → Fin 5 := ![3, 4, 1, 2]

theorem mem_spectralSector_of_airyCone {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < a)
    (j : Fin 4) (hj : z + 2 * (a : ℂ) ∈ airyCone j) :
    z ∈ kapaevDeformedSpectralSector a (spectralSector_of_airyCone j) := by
  have hM : z ∈ saddleMinusSide a := fun q _ => hz.trans_le (saddleContour_re_lower ha q)
  have hRe : (z + 2 * (a : ℂ)).re = z.re + 2 * a := by simp [Complex.add_re, Complex.mul_re]
  have hIm : (z + 2 * (a : ℂ)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
  fin_cases j
  · change _ ∈ saddleMinusSide a ∧ z.im < 0 ∧ Real.sqrt 3 * (z.re + 2 * a) - z.im < 0
    change (z + 2 * (a : ℂ)).im < 0 ∧
      Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im < 0 at hj
    rw [hRe, hIm] at hj
    exact ⟨hM, hj⟩
  · change _ ∈ saddleMinusSide a ∧ z.im < 0 ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) - z.im
    change (z + 2 * (a : ℂ)).im < 0 ∧
      0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re - (z + 2 * (a : ℂ)).im at hj
    rw [hRe, hIm] at hj
    exact ⟨hM, hj⟩
  · change _ ∈ saddleMinusSide a ∧ 0 < z.im ∧ 0 < Real.sqrt 3 * (z.re + 2 * a) + z.im
    change 0 < (z + 2 * (a : ℂ)).im ∧
      0 < Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im at hj
    rw [hRe, hIm] at hj
    exact ⟨hM, hj⟩
  · change _ ∈ saddleMinusSide a ∧ 0 < z.im ∧ Real.sqrt 3 * (z.re + 2 * a) + z.im < 0
    change 0 < (z + 2 * (a : ℂ)).im ∧
      Real.sqrt 3 * (z + 2 * (a : ℂ)).re + (z + 2 * (a : ℂ)).im < 0 at hj
    rw [hRe, hIm] at hj
    exact ⟨hM, hj⟩

/-- On an original Airy sector the inner analytic branch is the actual interior correction. -/
theorem actualDividedCircle_eq_inner_on_cone {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x z : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (hz : z.re < a) (hN : ‖z + 2 * (a : ℂ)‖ < a * ρ)
    (j : Fin 4) (hj : z + 2 * (a : ℂ) ∈ airyCone j) :
    actualKapaevDeformedCorrection a ρ x z = actualDividedAiryBranch a x 0 z := by
  have h5 : ‖z + 2 * (a : ℂ)‖ < 5 * a :=
    hN.trans_le ((mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le).trans
      (by linarith [h.positiveScale]))
  have hIndex : kapaevDeformedFrameIndex (spectralSector_of_airyCone j) =
      localAiryFrameIndex j := by fin_cases j <;> rfl
  rw [actualKapaevDeformedCorrection,
    actualDeformedSpectralFrame_eq h.positiveScale x
      (mem_spectralSector_of_airyCone h.positiveScale hz j hj),
    kapaevFiveComponentParametrix_eq_straightAiry hN, kapaevStraightAiryLocalR_on_cone a j hj,
    hIndex]
  exact actualDividedAiryBranch_eq_zero h.positiveScale hx hZero h5 j

/-- The two analytic branches have the original straight matching matrix as their transition. -/
theorem actualDividedCircle_outer_eq_inner_mul {a : ℝ} (ha : 0 < a)
    {x z : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (hz : z + 2 * (a : ℂ) ∈ slitPlane) (hN : ‖z + 2 * (a : ℂ)‖ < 5 * a)
    (j : Fin 4) (hj : z + 2 * (a : ℂ) ∈ airyCone j) :
    actualDividedSaddleBranch a x (kapaevDeformedFrameIndex (spectralSector_of_airyCone j)) z =
      actualDividedAiryBranch a x 0 z * kapaevStraightAiryMatch a (z + 2 * (a : ℂ)) := by
  let u := z + 2 * (a : ℂ)
  let P := kapaevFiveComponentBareFrame a z
  let L := kapaevStraightAiryExtension a j u
  have hIndex : kapaevDeformedFrameIndex (spectralSector_of_airyCone j) =
      localAiryFrameIndex j := by fin_cases j <;> rfl
  rw [← actualDividedAiryBranch_eq_zero ha hx hZero hN j, hIndex]
  have hQ := (branchGauge_inverse (slitPlane_ne_zero hz)).1
  have hBare := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hz)
  have hL := kapaevStraightAiryExtension_det ha j hN
  unfold actualDividedSaddleBranch actualDividedAiryBranch
  apply correction_transport (J := 1) hL hBare (by rw [mul_one])
  rw [mul_one]
  change kapaevStraightAiryMatch a u * P = L
  have hBack : u - 2 * (a : ℂ) = z := add_sub_cancel_right _ _
  change (kapaevStraightAiryLocalR a u * (phaseDiagonal (-kapaevG a (u - 2 * (a : ℂ))) *
      branchGaugeInv u)) * (branchGauge u * phaseDiagonal (kapaevG a z)) = L
  rw [hBack, kapaevStraightAiryLocalR_on_cone a j hj, mul_assoc]
  change L * ((phaseDiagonal (-(kapaevG a z)) * branchGaugeInv u) *
    (branchGauge u * phaseDiagonal (kapaevG a z))) = L
  rw [mul_assoc (phaseDiagonal _), ← mul_assoc (branchGaugeInv u), hQ, one_mul,
    (phaseDiagonal_inverse (kapaevG a z)).2, mul_one]

private def matchingCircleRadialOffset (a : ℝ) (u : ℂ) (δ e : ℝ) : ℂ :=
  ((1 + δ * e : ℝ) : ℂ) * u - 2 * (a : ℂ)

private lemma matchingCircleRadialOffset_tendsto (a : ℝ) (u : ℂ) (δ : ℝ) :
    Tendsto (matchingCircleRadialOffset a u δ) (𝓝[>] (0 : ℝ)) (𝓝 (u - 2 * (a : ℂ))) := by
  have hc : ContinuousAt (matchingCircleRadialOffset a u δ) 0 := by
    unfold matchingCircleRadialOffset
    fun_prop
  simpa [matchingCircleRadialOffset] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Radial limits of the divided original frame have the literal matching-circle residual. -/
theorem actualKapaevDeformedCorrection_matchingCircle_jump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    ∀ᵐ θ ∂dividedAngularMeasure,
      let u := kapaevMatchingCircleDisplacement (a * ρ) θ
      let W := Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)).1.1.1 θ))
      ∃ interiorFrame exteriorFrame : Mat2,
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x
          (matchingCircleRadialOffset a u (-1) e)) (𝓝[>] 0) (𝓝 interiorFrame) ∧
        Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x
          (matchingCircleRadialOffset a u 1 e)) (𝓝[>] 0) (𝓝 exteriorFrame) ∧
        interiorFrame = exteriorFrame * (1 + W) := by
  have hR : 0 < a * ρ := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
    ae_kapaevMatchingCircleDisplacement_straight_sector hR,
    kapaevFiveComponentResidual_circle_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with θ hSlit hRay hResidual
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  let z := u - 2 * (a : ℂ)
  have hZu : z + 2 * (a : ℂ) = u := sub_add_cancel u _
  have hNorm : ‖u‖ = a * ρ := norm_kapaevMatchingCircleDisplacement hR.le θ
  have hScale : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  have hRe : z.re < a := by
    have hU := re_le_norm u
    rw [hNorm] at hU
    dsimp only [z]
    rw [Complex.sub_re]
    norm_num [Complex.mul_re]
    linarith only [hU, hScale, h.positiveScale]
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff u).mp hRay
  have hZ : z ∈ kapaevDeformedSpectralSector a (spectralSector_of_airyCone j) :=
    mem_spectralSector_of_airyCone h.positiveScale hRe j (by rw [hZu]; exact hj)
  let F := actualCyclicUpperFrame (kapaevDeformedFrameIndex (spectralSector_of_airyCone j)) x
  let B := kapaevFiveComponentBareFrame a z
  let L := kapaevStraightAiryExtension a j u
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  have hL := kapaevStraightAiryLocalR_on_cone a j hj
  have hDB : B.det = -1 := kapaevFiveComponentBareFrame_det (by rw [hZu]; exact slitPlane_ne_zero hSlit.1)
  have hNorm5 : ‖u‖ < 5 * a := hNorm.trans_lt (hScale.trans_lt (by linarith [h.positiveScale]))
  have hDL : L.det = -1 := kapaevStraightAiryExtension_det h.positiveScale j hNorm5
  have hA (δ : ℝ) : Tendsto (fun e : ℝ => actualDeformedSpectralFrame a x
      (matchingCircleRadialOffset a u δ e)) (𝓝[>] 0) (𝓝 (F z)) := by
    have hN := matchingCircleRadialOffset_tendsto a u δ
    have hF : Tendsto (fun e => F (matchingCircleRadialOffset a u δ e)) (𝓝[>] 0) (𝓝 (F z)) :=
      (actualCyclicUpperFrame_hasDerivAt (kapaevDeformedFrameIndex (spectralSector_of_airyCone j))
        hx z).continuousAt.tendsto.comp hN
    apply hF.congr'
    filter_upwards [hN.eventually ((isOpen_kapaevDeformedSpectralSector h.positiveScale
      (spectralSector_of_airyCone j)).mem_nhds hZ)] with e he
    exact (actualDeformedSpectralFrame_eq h.positiveScale x he).symm
  have hDist (δ e : ℝ) : matchingCircleRadialOffset a u δ e + 2 * (a : ℂ) =
      ((1 + δ * e : ℝ) : ℂ) * u := sub_add_cancel _ _
  have hPB : Tendsto (fun e : ℝ => kapaevFiveComponentParametrix a ρ
      (matchingCircleRadialOffset a u 1 e)) (𝓝[>] 0) (𝓝 B) := by
    have hb := (kapaevFiveComponentBareFrame_analyticAt (by rw [hZu]; exact hSlit.1)).continuousAt.tendsto.comp
      (matchingCircleRadialOffset_tendsto a u 1)
    apply hb.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have he' : 0 < e := he
    have hE : 1 < 1 + 1 * e := by linarith
    have hp : a * ρ ≤ ‖matchingCircleRadialOffset a u 1 e + 2 * (a : ℂ)‖ := by
      rw [hDist, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hE), hNorm]
      exact le_mul_of_one_le_left hR.le hE.le
    exact (kapaevFiveComponentParametrix_eq_bare hp).symm
  have hPL : Tendsto (fun e : ℝ => kapaevFiveComponentParametrix a ρ
      (matchingCircleRadialOffset a u (-1) e)) (𝓝[>] 0) (𝓝 L) := by
    have hO := matchingCircleRadialOffset_tendsto a u (-1)
    have hU : Tendsto (fun e : ℝ => matchingCircleRadialOffset a u (-1) e + 2 * (a : ℂ))
        (𝓝[>] 0) (𝓝 u) := by simpa only [sub_add_cancel] using hO.add_const (2 * (a : ℂ))
    have hA' := (kapaevStraightAiryExtension_analyticAt h.positiveScale j hNorm5).continuousAt.tendsto.comp hU
    apply hA'.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      hU.eventually ((airyCone_isOpen j).mem_nhds hj)] with e he hE
    have hE₁ : 0 < 1 + (-1 : ℝ) * e := by linarith only [he.2]
    have hE₂ : 1 + (-1 : ℝ) * e < 1 := by linarith only [he.1]
    have hp : ‖matchingCircleRadialOffset a u (-1) e + 2 * (a : ℂ)‖ < a * ρ := by
      rw [hDist, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hE₁, hNorm]
      exact mul_lt_of_lt_one_left hR hE₂
    exact ((kapaevFiveComponentParametrix_eq_straightAiry hp).trans
      (kapaevStraightAiryLocalR_on_cone a j hE)).symm
  have hInv : Continuous (fun M : Mat2 => -M.adjugate) := continuous_id.matrix_adjugate.neg
  refine ⟨U * F z * (-L.adjugate), U * F z * (-B.adjugate),
    ((hA (-1)).const_mul U).mul (hInv.continuousAt.tendsto.comp hPL),
    ((hA 1).const_mul U).mul (hInv.continuousAt.tendsto.comp hPB), ?_⟩
  apply correction_transport (J := 1) hDB hDL (by rw [mul_one])
  rw [mul_one]
  simpa only [← hL, L, B, z, u] using hResidual

private lemma liftedSaddleFrame_continuousAt (a : ℝ) {r θ : ℝ} (hr : 0 < r) :
    ContinuousAt (fun p : ℝ × ℝ => liftedKapaevSaddleFrame a p.1 p.2) (r, θ) := by
  have hSlit : (r : ℂ) ∈ slitPlane := Or.inl (by simpa only [ofReal_re] using hr)
  have hR : ContinuousAt (fun p : ℝ × ℝ => branchQuarter (p.1 : ℂ)) (r, θ) := by
    have hCast : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)) (r, θ) := by fun_prop
    have hQuarter : ContinuousAt branchQuarter ((fun p : ℝ × ℝ => (p.1 : ℂ)) (r, θ)) :=
      (branchQuarter_hasDerivAt hSlit).continuousAt
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ)) (x := (r, θ)) hQuarter hCast
  have hE : ContinuousAt (fun p : ℝ × ℝ => exp ((p.2 : ℂ) * I / 4)) (r, θ) := by fun_prop
  have hQ : ContinuousAt (fun p : ℝ × ℝ => liftedSpectralQuarter p.1 p.2) (r, θ) := hE.mul hR
  have hNZ : liftedSpectralQuarter r θ ≠ 0 := mul_ne_zero (exp_ne_zero _)
    (branchQuarter_ne_zero (slitPlane_ne_zero hSlit))
  have hD : ContinuousAt (fun p : ℝ × ℝ =>
      (!![liftedSpectralQuarter p.1 p.2, 0; 0, (liftedSpectralQuarter p.1 p.2)⁻¹] : Mat2)) (r, θ) := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hQ
    · exact continuousAt_const
    · exact continuousAt_const
    · exact hQ.inv₀ hNZ
  have hG : ContinuousAt (fun p : ℝ × ℝ => liftedKapaevSaddlePhase a p.1 p.2) (r, θ) :=
    ((hQ.pow 2 |>.pow 5).const_mul _).sub ((hQ.pow 2 |>.pow 3).const_mul _)
  exact (hD.mul_const infinityUnit).mul ((phaseDiagonal_hasDerivAt _).continuousAt.comp hG)

private lemma bareFrame_eq_liftedPolar (a : ℝ) {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0) :
    let u := z + 2 * (a : ℂ)
    kapaevFiveComponentBareFrame a z = liftedKapaevSaddleFrame a ‖u‖ (arg u) := by
  let u := z + 2 * (a : ℂ)
  have he : spectralConeRay ‖u‖ (arg u) = u := by
    rw [spectralConeRay, mul_comm I, norm_mul_exp_arg_mul_I]
  have h := liftedKapaevSaddleFrame_eq a (norm_pos_iff.mpr hz) (arg_mem_Ioc u)
  rw [he, show u - 2 * (a : ℂ) = z by dsimp [u]; ring] at h
  exact h.symm

private lemma realVerticalOffset_tendsto (t : ℝ) (d : ℂ) :
    Tendsto (fun e : ℝ => (t : ℂ) + (e : ℂ) * d) (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
  have h : ContinuousAt (fun e : ℝ => (t : ℂ) + (e : ℂ) * d) 0 := by fun_prop
  simpa only [ofReal_zero, zero_mul, add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma bareFrame_negativeLine_trace {a t : ℝ} (ht : t < -2 * a) (above : Bool) :
    let u := (t : ℂ) + 2 * (a : ℂ)
    let d := if above then I else -I
    Tendsto (fun e : ℝ => kapaevFiveComponentBareFrame a ((t : ℂ) + (e : ℂ) * d))
      (𝓝[>] 0) (𝓝 (liftedKapaevSaddleFrame a ‖u‖ (if above then Real.pi else -Real.pi))) := by
  let u := (t : ℂ) + 2 * (a : ℂ)
  let d := if above then I else -I
  let p (e : ℝ) := (t : ℂ) + (e : ℂ) * d + 2 * (a : ℂ)
  have hU : u.re < 0 := by
    dsimp only [u]
    simp [Complex.add_re, Complex.mul_re]
    linarith
  have hZ : u.im = 0 := by simp [u, Complex.add_im, Complex.mul_im]
  have hU₀ : u ≠ 0 := by intro he; rw [he, zero_re] at hU; exact (lt_irrefl _ hU)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 u) := (realVerticalOffset_tendsto t d).add_const _
  have hArg : Tendsto (fun e => arg (p e)) (𝓝[>] 0) (𝓝 (if above then Real.pi else -Real.pi)) := by
    cases above
    · change Tendsto (arg ∘ p) (𝓝[>] 0) (𝓝 (-Real.pi))
      apply (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hU hZ).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hp, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with e he
      have he' : 0 < e := he
      simpa [p, d, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im] using neg_neg_of_pos he'
    · change Tendsto (arg ∘ p) (𝓝[>] 0) (𝓝 Real.pi)
      apply (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hU hZ).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hp, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with e he
      have he' : 0 ≤ e := le_of_lt (show 0 < e from he)
      simpa [p, d, Complex.add_im, Complex.mul_im] using he'
  have h := (liftedSaddleFrame_continuousAt a (norm_pos_iff.mpr hU₀)).tendsto.comp
    (hp.norm.prodMk_nhds hArg)
  apply h.congr'
  filter_upwards [hp.eventually (isOpen_compl_singleton.mem_nhds hU₀)] with e he
  exact (bareFrame_eq_liftedPolar a he).symm

private lemma liftedSaddleFrame_det {a r θ : ℝ} (hr : 0 < r) :
    (liftedKapaevSaddleFrame a r θ).det = -1 := by
  have hSlit : (r : ℂ) ∈ slitPlane := Or.inl (by simpa only [ofReal_re] using hr)
  have hNZ : liftedSpectralQuarter r θ ≠ 0 := mul_ne_zero (exp_ne_zero _)
    (branchQuarter_ne_zero (slitPlane_ne_zero hSlit))
  rw [liftedKapaevSaddleFrame, Matrix.det_mul, phaseDiagonal_det, mul_one,
    liftedSpectralGauge, Matrix.det_mul, infinityUnit_det]
  simp [Matrix.det_fin_two, hNZ]

/-- The two exact negative-cut traces of the actual divided frame coincide. -/
theorem actualKapaevDeformedCorrection_negativeCut_traces_eq {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    {t : ℝ} (ht : t < -2 * a - a * ρ) :
    ∃ M : Mat2,
      Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x ((t : ℂ) + (e : ℂ) * I))
        (𝓝[>] 0) (𝓝 M) ∧
      Tendsto (fun e : ℝ => actualKapaevDeformedCorrection a ρ x ((t : ℂ) + (e : ℂ) * (-I)))
        (𝓝[>] 0) (𝓝 M) := by
  let u := (t : ℂ) + 2 * (a : ℂ)
  let Bupper := liftedKapaevSaddleFrame a ‖u‖ Real.pi
  let Blower := liftedKapaevSaddleFrame a ‖u‖ (-Real.pi)
  let Fupper := actualCyclicUpperFrame (-2) x (t : ℂ)
  let Flower := actualCyclicUpperFrame 3 x (t : ℂ)
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  have hs : 0 < a * ρ := mul_pos h.positiveScale h.positiveRadius
  have ht' : t < -2 * a := by linarith only [ht, hs]
  have hu : ‖u‖ = -(t + 2 * a) := by
    have hn : t + 2 * a < 0 := by linarith only [ht']
    rw [show u = ((t + 2 * a : ℝ) : ℂ) by dsimp only [u]; push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_of_neg hn]
  have hOut : a * ρ < ‖u‖ := by rw [hu]; linarith only [ht]
  have hPB (above : Bool) :
      let d := if above then I else -I
      Tendsto (fun e : ℝ => kapaevFiveComponentParametrix a ρ ((t : ℂ) + (e : ℂ) * d))
        (𝓝[>] 0) (𝓝 (liftedKapaevSaddleFrame a ‖u‖ (if above then Real.pi else -Real.pi))) := by
    let d := if above then I else -I
    have hN := ((realVerticalOffset_tendsto t d).add_const (2 * (a : ℂ))).norm.eventually
      (Ioi_mem_nhds hOut)
    apply (bareFrame_negativeLine_trace ht' above).congr'
    filter_upwards [hN] with e he
    exact (kapaevFiveComponentParametrix_eq_bare (le_of_lt he)).symm
  have hAdj : Continuous (fun M : Mat2 => -M.adjugate) := continuous_id.matrix_adjugate.neg
  obtain ⟨hfU, hfL⟩ := actualDeformedSpectralFrame_realCut_traces h.positiveScale hx ht'
  have hU := (hfU.const_mul U).mul (hAdj.continuousAt.tendsto.comp (hPB true))
  have hL := (hfL.const_mul U).mul (hAdj.continuousAt.tendsto.comp (hPB false))
  let J := (-I) • sigma1
  have hJ : (I • sigma1) * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, sigma1, I_mul_I]
  have hBF : Bupper = Blower * (I • sigma1) := liftedKapaevSaddleFrame_cut_jump a ‖u‖
  have hB : Blower = Bupper * J := by rw [hBF, mul_assoc, hJ, mul_one]
  have hF : Flower = Fupper * J := (actualCyclicPhysicalFrameJumps hx hZero (t : ℂ)).2.2.2.2.2
  have hDP : Bupper.det = -1 := liftedSaddleFrame_det (hs.trans hOut)
  have hDN : Blower.det = -1 := liftedSaddleFrame_det (hs.trans hOut)
  have hEq := correction_transport (U := U) (R := 1) hDP hDN hF
    (show 1 * Blower = Bupper * J by rwa [one_mul])
  rw [mul_one] at hEq
  exact ⟨_, hU, hEq ▸ hL⟩

private theorem additiveOfRightJump {A B W : Mat2} (h : A = B * (1 + W)) : A - B = B * W := by
  rw [h, mul_add, mul_one, add_sub_cancel_left]

/-- The two original traces on the positive segment give exactly the physical residual. -/
theorem actualDividedPositiveAdditive_eq_mul_residual {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      let z := kapaevPositiveAiryTailPoint a ρ s
      let W := Matrix.of (fun i j => (kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)).2 s)
      actualDividedSaddleBranch a x (-1) z - actualDividedSaddleBranch a x 2 z =
        actualDividedSaddleBranch a x 2 z * W := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
    kapaevFiveComponentResidual_positive_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with s hs hW
  let z := kapaevPositiveAiryTailPoint a ρ s
  have hS : z + 2 * (a : ℂ) ∈ slitPlane := by
    change kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ) ∈ slitPlane
    rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel]
    have hPos : 0 < a * (ρ + s) := mul_pos h.positiveScale (add_pos h.positiveRadius hs.1)
    exact Or.inl (by simpa only [ofReal_re] using hPos)
  have hD := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hS)
  exact additiveOfRightJump (correction_transport hD hD
    (actualCyclicPhysicalFrameJumps hx hZero z).2.2.1 hW)

/-- The actual trace differences on both exterior arms use the original physical residuals. -/
theorem actualDividedExteriorAdditive_eq_mul_residual {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      let zP := kapaevAiryScaledLeftRay a 1 (ρ + s)
      let zN := kapaevAiryScaledLeftRay a (-1) (ρ + s)
      let f i j := kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i j)
      let WP := Matrix.of (fun i j => ((f i j).1.1.2.1 s))
      let WN := Matrix.of (fun i j => ((f i j).1.1.2.2 s))
      actualDividedSaddleBranch a x (-2) zP - actualDividedSaddleBranch a x (-1) zP =
        actualDividedSaddleBranch a x (-1) zP * WP ∧
      actualDividedSaddleBranch a x 2 zN - actualDividedSaddleBranch a x 3 zN =
        actualDividedSaddleBranch a x 3 zN * WN := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    kapaevFiveComponentResidual_left_transports_parametrix h (actualPhysicalSaddleMultiplier x)]
    with s hs hW
  let r := ρ + s
  let zP := kapaevAiryScaledLeftRay a 1 r
  let zN := kapaevAiryScaledLeftRay a (-1) r
  have hr : 0 < r := add_pos h.positiveRadius hs
  have hSP : zP + 2 * (a : ℂ) ∈ slitPlane := by
    right
    change (kapaevAiryScaledLeftRay a 1 r + 2 * (a : ℂ)).im ≠ 0
    rw [← kapaev_upperPhysicalRay_eq_scaled]
    simpa [kapaevPhysicalUpperRay, add_im, mul_im] using
      (show a ≠ 0 ∧ r ≠ 0 from ⟨h.positiveScale.ne', hr.ne'⟩)
  have hSN : zN + 2 * (a : ℂ) ∈ slitPlane := by
    right
    change (kapaevAiryScaledLeftRay a (-1) r + 2 * (a : ℂ)).im ≠ 0
    rw [← kapaev_lowerPhysicalRay_eq_scaled]
    simpa [kapaevPhysicalLowerRay, add_im, mul_im] using
      (show a ≠ 0 ∧ r ≠ 0 from ⟨h.positiveScale.ne', hr.ne'⟩)
  have hDP := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hSP)
  have hDN := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hSN)
  exact ⟨additiveOfRightJump (correction_transport hDP hDP
    (actualCyclicPhysicalFrameJumps hx hZero zP).2.2.2.1 hW.1),
    additiveOfRightJump (correction_transport hDN hDN
      (actualCyclicPhysicalFrameJumps hx hZero zN).2.2.2.2.1 hW.2)⟩

/-- The actual matching-circle difference is the actual outer trace times the same residual. -/
theorem actualDividedCircleAdditive_eq_mul_residual {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    ∀ᵐ θ ∂dividedAngularMeasure, ∀ j : Fin 4,
      let u := kapaevMatchingCircleDisplacement (a * ρ) θ
      let z := kapaevMatchingCircle a (a * ρ) θ
      let B := actualDividedSaddleBranch a x
        (kapaevDeformedFrameIndex (spectralSector_of_airyCone j)) z
      let W := Matrix.of (fun i k => (kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x) i k)).1.1.1 θ)
      u ∈ airyCone j → u ∈ slitPlane → actualDividedAiryBranch a x 0 z - B = B * W := by
  filter_upwards [kapaevFiveComponentResidual_circle_transports_parametrix h
    (actualPhysicalSaddleMultiplier x)] with θ hW
  intro j
  dsimp only
  intro hCone hSlit
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  let z := kapaevMatchingCircle a (a * ρ) θ
  have hZ : z + 2 * (a : ℂ) = u := by
    unfold z kapaevMatchingCircle PainleveCauchyActual.circleCauchyPoint u kapaevMatchingCircleDisplacement
    ring
  have hZ' : u - 2 * (a : ℂ) = z := by rw [← hZ, add_sub_cancel_right]
  have hS : z + 2 * (a : ℂ) ∈ slitPlane := by rw [hZ]; exact hSlit
  have hD := kapaevFiveComponentBareFrame_det (slitPlane_ne_zero hS)
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hR₅ : ‖u‖ < 5 * a := by
    rw [norm_kapaevMatchingCircleDisplacement hR.le]
    have hA := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    linarith only [hA, h.positiveScale]
  have hD' := kapaevStraightAiryExtension_det h.positiveScale j hR₅
  have hIndex : kapaevDeformedFrameIndex (spectralSector_of_airyCone j) = localAiryFrameIndex j := by
    fin_cases j <;> rfl
  have hW' := hW
  dsimp only at hW'
  change (1 + _) * kapaevStraightAiryLocalR a u = kapaevFiveComponentBareFrame a (u - 2 * (a : ℂ)) at hW'
  rw [kapaevStraightAiryLocalR_on_cone a j hCone, hZ'] at hW'
  rw [← actualDividedAiryBranch_eq_zero h.positiveScale hx hZero (by rw [hZ]; exact hR₅) j]
  apply additiveOfRightJump
  unfold actualDividedAiryBranch actualDividedSaddleBranch
  rw [hZ, hIndex]
  exact correction_transport hD hD' (by rw [mul_one]) (hW'.trans (mul_one _).symm)

end WP.Analysis.PainleveKapaevSaddleActual
