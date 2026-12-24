import Math.Analysis.CompactParameterIntegral
import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.HyperbolicPhaseDerivative
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCoreIntegration

noncomputable section

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal NNReal Topology

namespace WP.Geometry.HyperbolicModel.CutoffSmoothing

/-- Original hyperbolic averaging with the normalized compact radial kernel. -/
def average (q : ℍ → ℝ) (z : ℍ) : ℝ := ∫ w : ℍ, kernel z w * q w

/-- The Euclidean extension is used only on the actual upper half-plane. -/
def complexAverage (q : ℍ → ℝ) (z : ℂ) : ℝ :=
  if hz : 0 < z.im then average q ⟨z, hz⟩ else 0

theorem complexAverage_coe (q : ℍ → ℝ) (z : ℍ) :
    complexAverage q (z : ℂ) = average q z := by
  have hz : 0 < (z : ℂ).im := z.im_pos
  rw [complexAverage, dite_eq_left hz]

private theorem integral_upper_y_sq_cancel_real (F : ℂ → ℝ) (hF : Measurable F)
    (hZero : ∀ z : ℂ, z.im ≤ 0 → F z = 0) :
    (∫ z : ℍ, z.im ^ 2 * F (z : ℂ)) = ∫ z : ℂ, F z := by
  have h := WP.V5.Task2.CriticalMoving.ActualOperator.integral_upper_y_sq_cancel
    (fun z => (F z : ℂ)) (Complex.continuous_ofReal.measurable.comp hF)
    (fun z hz => by simp only [hZero z hz, Complex.ofReal_zero])
  have hc := congrArg Complex.re h
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] using hc

private def compactWindow (z : ℍ) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' closedBall z 4

private def parameterWindow (z : ℍ) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' ball z 1

private def densityWeight (q : ℍ → ℝ) (w : ℂ) : ℝ := q (UpperHalfPlane.ofComplex w) / w.im ^ 2

private theorem compactWindow_compact (z : ℍ) : IsCompact (compactWindow z) :=
  (isCompact_closedBall z 4).image UpperHalfPlane.continuous_coe

private theorem compactWindow_upper (z : ℍ) : compactWindow z ⊆ upper :=
  fun _ ⟨w, _, hw⟩ => hw ▸ w.im_pos

private theorem parameterWindow_open (z : ℍ) : IsOpen (parameterWindow z) :=
  UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

private theorem parameterWindow_upper (z : ℍ) : parameterWindow z ⊆ upper :=
  fun _ ⟨w, _, hw⟩ => hw ▸ w.im_pos

private theorem densityWeight_continuous_on {K : Set ℂ} (hK : K ⊆ upper)
    {q : ℍ → ℝ} (hq : Continuous q) : ContinuousOn (densityWeight q) K := by
  have hC : ContinuousOn UpperHalfPlane.ofComplex K := by
    intro w hw
    have he := (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω)) (hK hw)).continuousAt
    exact he.continuousWithinAt
  exact (hq.comp_continuousOn hC).div (Complex.continuous_im.pow 2).continuousOn
    (fun w hw => pow_ne_zero _ (ne_of_gt (hK hw)))

private theorem coe_mem_compactWindow_iff (z w : ℍ) :
    (w : ℂ) ∈ compactWindow z ↔ w ∈ closedBall z 4 := by
  constructor
  · rintro ⟨v, hv, hvw⟩
    exact (UpperHalfPlane.coe_injective hvw) ▸ hv
  · exact fun hw => ⟨w, hw, rfl⟩

private def localizedIntegrand (q : ℍ → ℝ) (z a : ℍ) : ℂ → ℝ :=
  (compactWindow z).indicator (fun w => densityWeight q w * complexKernel (a : ℂ) w)

private theorem measurable_upper_ofComplex : Measurable (UpperHalfPlane.ofComplex : ℂ → ℍ) := by
  classical
  let fallback : ℍ := UpperHalfPlane.ofComplex (0 : ℂ)
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  have hEq : UpperHalfPlane.coe ∘ UpperHalfPlane.ofComplex =
      upper.piecewise id (fun _ => (fallback : ℂ)) := by
    funext w
    by_cases hw : w ∈ upper
    · rw [Set.piecewise_eq_of_mem _ _ _ hw]
      exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hw)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hw]
      exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos
        (le_of_not_gt hw) (by simp))
  rw [hEq]
  exact measurable_id.piecewise UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet measurable_const

private theorem localizedIntegrand_measurable {q : ℍ → ℝ} (hq : Continuous q) (z a : ℍ) :
    Measurable (localizedIntegrand q z a) := by
  have hR : Measurable (fun w : ℂ => (a : ℂ).re - w.re) :=
    measurable_const.sub Complex.continuous_re.measurable
  have hI : Measurable (fun w : ℂ => (a : ℂ).im - w.im) :=
    measurable_const.sub Complex.continuous_im.measurable
  have hD : Measurable (fun w : ℂ => 2 * (a : ℂ).im * w.im) :=
    measurable_const.mul Complex.continuous_im.measurable
  have hP : Measurable (fun w : ℂ => radialPhase (a : ℂ) w) :=
    measurable_const.add (((hR.pow_const 2).add (hI.pow_const 2)).div hD)
  have hK : Measurable (fun w : ℂ => complexKernel (a : ℂ) w) :=
    normalizedProfile_smooth.continuous.measurable.comp hP
  have hW : Measurable (densityWeight q) := (hq.measurable.comp measurable_upper_ofComplex).div
    (Complex.continuous_im.measurable.pow_const 2)
  exact (hW.mul hK).indicator (compactWindow_compact z).measurableSet

private theorem localizedIntegrand_evaluation (q : ℍ → ℝ) {z a : ℍ} (ha : a ∈ ball z 1) (w : ℍ) :
    kernel a w * q w = w.im ^ 2 * localizedIntegrand q z a (w : ℂ) := by
  classical
  by_cases hw : (w : ℂ) ∈ compactWindow z
  · unfold localizedIntegrand
    rw [indicator_of_mem hw, kernel_eq_complexKernel]
    simp only [densityWeight, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.coe_im]
    field_simp [w.im_ne_zero] <;> ring
  · have hfar : 3 < dist a w := by
      have hA : dist z a < 1 := by simpa only [mem_ball, dist_comm] using ha
      have hW : 4 < dist z w := by
        simpa only [coe_mem_compactWindow_iff, mem_closedBall, dist_comm, not_le] using hw
      linarith [dist_triangle z a w]
    have hWout : w ∉ tsupport (kernel a) :=
      fun hp => (not_le_of_gt hfar) (by simpa only [mem_closedBall, dist_comm] using kernel_support a hp)
    unfold localizedIntegrand
    rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport hWout, zero_mul, mul_zero]

private theorem integral_chart_localized {q : ℍ → ℝ} (hq : Continuous q) (z : ℍ) :
    EqOn (complexAverage q)
      (fun x => ∫ w in compactWindow z, densityWeight q w • complexKernel x w) (parameterWindow z) := by
  rintro x ⟨a, ha, rfl⟩
  change complexAverage q (a : ℂ) =
    ∫ w in compactWindow z, densityWeight q w * complexKernel (a : ℂ) w
  rw [complexAverage_coe]
  have hZero (w : ℂ) (hw : w.im ≤ 0) : localizedIntegrand q z a w = 0 :=
    indicator_of_notMem (fun h => (not_lt_of_ge hw) (compactWindow_upper z h)) _
  calc
    average q a = ∫ w : ℍ, w.im ^ 2 * localizedIntegrand q z a (w : ℂ) :=
      integral_congr_ae (ae_of_all _ (localizedIntegrand_evaluation q ha))
    _ = ∫ w : ℂ, localizedIntegrand q z a w :=
      integral_upper_y_sq_cancel_real _ (localizedIntegrand_measurable hq z a) hZero
    _ = _ := integral_indicator (compactWindow_compact z).measurableSet

/-- The Euclidean lift of the radial average is genuinely smooth in the
interior even when the original function was only continuous. -/
theorem complexAverage_smooth {q : ℍ → ℝ} (hq : Continuous q) :
    ContDiffOn ℝ ∞ (complexAverage q) upper := by
  intro x hx
  let z : ℍ := ⟨x, hx⟩
  have hz : x ∈ parameterWindow z := ⟨z, mem_ball_self (by norm_num), rfl⟩
  have h := WP.Analysis.contDiffOn_weighted_compact_parameter_integral
    (parameterWindow_open z) UpperHalfPlane.isOpen_upperHalfPlaneSet
    (compactWindow_compact z) (compactWindow_upper z) (densityWeight q)
    (densityWeight_continuous_on (compactWindow_upper z) hq)
    (fun p => complexKernel p.1 p.2)
    (complexKernel_smooth.mono (fun p hp => ⟨parameterWindow_upper z hp.1, hp.2⟩))
  have he := (integral_chart_localized hq z).eventuallyEq_of_mem ((parameterWindow_open z).mem_nhds hz)
  have hs := ((h x hz).contDiffAt ((parameterWindow_open z).mem_nhds hz)).congr_of_eventuallyEq he
  exact hs.contDiffWithinAt

private theorem derivative_chart_localized {q : ℍ → ℝ} (hq : Continuous q) (z : ℍ) :
    fderiv ℝ (complexAverage q) (z : ℂ) =
      ∫ w in compactWindow z, densityWeight q w •
        (fderiv ℝ (fun p : ℂ × ℂ => complexKernel p.1 p.2) ((z : ℂ), w)).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ) := by
  have hx : (z : ℂ) ∈ parameterWindow z := ⟨z, mem_ball_self (by norm_num), rfl⟩
  have h := WP.Analysis.hasFDerivAt_weighted_compact_parameter_integral
    (parameterWindow_open z) UpperHalfPlane.isOpen_upperHalfPlaneSet
    (compactWindow_compact z) (compactWindow_upper z) (densityWeight q)
    (densityWeight_continuous_on (compactWindow_upper z) hq)
    (fun p => complexKernel p.1 p.2)
    (complexKernel_smooth.mono (fun p hp => ⟨parameterWindow_upper z hp.1, hp.2⟩))
    (z : ℂ) hx
  exact ((integral_chart_localized hq z).eventuallyEq_of_mem
    ((parameterWindow_open z).mem_nhds hx)).fderiv_eq.trans h.fderiv

theorem average_integrand_integrable {q : ℍ → ℝ} (hq : Continuous q) (z : ℍ) :
    Integrable (fun w => kernel z w * q w) := by
  have hK : HasCompactSupport (kernel z) :=
    (isCompact_closedBall z 3).of_isClosed_subset (isClosed_tsupport _) (kernel_support z)
  have hC : Continuous (kernel z) := by
    change Continuous (fun w => normalizedProfile (Real.cosh (dist z w)))
    exact normalizedProfile_smooth.continuous.comp
      (Real.continuous_cosh.comp (continuous_const.dist continuous_id))
  exact (hC.mul hq).integrable_of_hasCompactSupport hK.mul_right

private theorem average_sub_const {q : ℍ → ℝ} (hq : Continuous q) (c : ℝ) (z : ℍ) :
    average (fun w => q w - c) z = average q z - c := by
  simp only [average, mul_sub]
  rw [integral_sub (average_integrand_integrable hq z) ((kernel_integrable z).mul_const c),
    integral_mul_const, kernel_integral_eq_one, one_mul]

private theorem compactWindow_inverse_density_integrable (z : ℍ) :
    IntegrableOn (fun w : ℂ => 1 / w.im ^ 2) (compactWindow z) :=
  (densityWeight_continuous_on (compactWindow_upper z) (q := fun _ => 1)
    continuous_const).integrableOn_compact (compactWindow_compact z)

private theorem compactWindow_inverse_density_integral (z : ℍ) :
    (∫ w in compactWindow z, 1 / w.im ^ 2) =
      (volume : Measure ℍ).real (closedBall UpperHalfPlane.I 4) := by
  let K := compactWindow z
  let G := K.indicator (fun w : ℂ => 1 / w.im ^ 2)
  have hK := (compactWindow_compact z).isClosed.measurableSet
  have hG : Measurable G :=
    (measurable_const.div (Complex.continuous_im.measurable.pow_const 2)).indicator hK
  have hZero (w : ℂ) (hw : w.im ≤ 0) : G w = 0 :=
    indicator_of_notMem (fun hh => (not_lt_of_ge hw) (compactWindow_upper z hh)) _
  have hMass :
      (∫ w in compactWindow z, 1 / w.im ^ 2) =
        (volume : Measure ℍ).real (closedBall z 4) := by
    have hMeasure : (∫ w : ℍ, (closedBall z 4).indicator (fun _ => (1 : ℝ)) w) =
        (volume : Measure ℍ).real (closedBall z 4) := by
      rw [integral_indicator isClosed_closedBall.measurableSet, integral_const]
      simp [measureReal_def, Measure.restrict_apply]
    rw [← integral_indicator hK, ← integral_upper_y_sq_cancel_real G hG hZero, ← hMeasure]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    change w.im ^ 2 * G (w : ℂ) = (closedBall z 4).indicator (fun _ => (1 : ℝ)) w
    have he : ((w : ℂ) ∈ K) ↔ w ∈ closedBall z 4 := by
      constructor
      · rintro ⟨v, hv, hvw⟩
        exact (UpperHalfPlane.coe_injective hvw) ▸ hv
      · exact fun hw => ⟨w, hw, rfl⟩
    by_cases hw : w ∈ closedBall z 4
    · rw [show G (w : ℂ) = 1 / w.im ^ 2 from indicator_of_mem (he.2 hw) _,
        indicator_of_mem hw]
      field_simp [w.im_ne_zero]
    · simp only [show G (w : ℂ) = 0 from indicator_of_notMem (mt he.1 hw) _,
        mul_zero, indicator_of_notMem hw]
  rw [hMass]
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  have hpre : (fun w : ℍ => a • w) ⁻¹' closedBall z 4 = closedBall UpperHalfPlane.I 4 := by
    ext w
    simp only [mem_preimage, mem_closedBall, ← ha, (isometry_smul ℍ a).dist_eq]
  unfold Measure.real
  let aa : (⊤ : Subgroup SL(2, ℝ)) := ⟨a, trivial⟩
  have hPres : MeasurePreserving (fun w : ℍ => a • w) volume volume :=
    OrbitSurface.measurePreserving_action (⊤ : Subgroup SL(2, ℝ)) aa
  rw [← hPres.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet, hpre]

private theorem first_differential_complexKernel (z w : ℍ) :
    (fderiv ℝ (fun p : ℂ × ℂ => complexKernel p.1 p.2) ((z : ℂ), (w : ℂ))).comp
        (ContinuousLinearMap.inl ℝ ℂ ℂ) =
      fderiv ℝ (fun p => complexKernel p (w : ℂ)) (z : ℂ) := by
  have hp : ((z : ℂ), (w : ℂ)) ∈ upper ×ˢ upper := ⟨z.im_pos, w.im_pos⟩
  have ho : IsOpen (upper ×ˢ upper) :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hD := ((complexKernel_smooth _ hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hLin : HasFDerivAt (fun x : ℂ => (x, (w : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) (z : ℂ) := by
    simpa only [id_eq, ContinuousLinearMap.inl] using
      (hasFDerivAt_id (z : ℂ)).prodMk (hasFDerivAt_const (w : ℂ) (z : ℂ))
  exact (hD.hasFDerivAt.comp (z : ℂ) hLin).fderiv.symm

/-- A normalized compact radial average has uniformly bounded physical
gradient in terms of the original Lipschitz constant alone. -/
theorem exists_average_physical_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ≥0) (q : ℍ → ℝ), LipschitzWith L q →
      ∀ z : ℍ, z.im * ‖fderiv ℝ (complexAverage q) (z : ℂ)‖ ≤ C * (L : ℝ) := by
  obtain ⟨B, hB, hKDeriv⟩ := exists_kernel_physical_derivative_bound
  let M := (volume : Measure ℍ).real (closedBall UpperHalfPlane.I 4)
  let C := 1 + 3 * B * M
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun L q hq z => ?_⟩
  let q₀ (w : ℍ) := q w - q z
  have hq₀ : Continuous q₀ := hq.continuous.sub continuous_const
  have he : (fun x => complexAverage q₀ x) =ᶠ[𝓝 (z : ℂ)]
      (fun x => complexAverage q x - q z) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with x hx
    simpa only [complexAverage, dite_eq_left hx, q₀] using
      average_sub_const hq.continuous (q z) (⟨x, hx⟩ : ℍ)
  have hSame : fderiv ℝ (complexAverage q₀) (z : ℂ) = fderiv ℝ (complexAverage q) (z : ℂ) := by
    rw [he.fderiv_eq, fderiv_fun_sub]
    · simp
    · have hd := (complexAverage_smooth hq.continuous _ z.im_pos).differentiableWithinAt
        (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0)
      exact hd.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    · exact differentiableAt_const _
  rw [← hSame, derivative_chart_localized hq₀ z]
  let K := compactWindow z
  let D (w : ℂ) := (fderiv ℝ (fun p : ℂ × ℂ => complexKernel p.1 p.2) ((z : ℂ), w)).comp
    (ContinuousLinearMap.inl ℝ ℂ ℂ)
  let F (w : ℂ) := densityWeight q₀ w • D w
  have hD : ContinuousOn D K := by
    have hOpen : IsOpen (upper ×ˢ upper) :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hFDer := complexKernel_smooth.continuousOn_fderiv_of_isOpen hOpen
      (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
    have hComp : ContinuousOn (fun p : ℂ × ℂ =>
        (fderiv ℝ (fun p : ℂ × ℂ => complexKernel p.1 p.2) p).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ)) (upper ×ˢ upper) :=
      hFDer.clm_comp continuousOn_const
    exact hComp.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨z.im_pos, compactWindow_upper z hw⟩)
  have hF : IntegrableOn F K :=
    ((densityWeight_continuous_on (compactWindow_upper z) hq₀).smul hD).integrableOn_compact
      (compactWindow_compact z)
  have hPoint : ∀ w ∈ K, ‖F w‖ ≤ (3 * B * (L : ℝ) / z.im) * (1 / w.im ^ 2) := by
    rintro _ ⟨w, hw, rfl⟩
    have hDReplace := first_differential_complexKernel z w
    by_cases hClose : dist z w ≤ 3
    · have hqBound : |q₀ w| ≤ 3 * (L : ℝ) := by
        have hb := hq.dist_le_mul w z
        rw [Real.dist_eq, dist_comm w z] at hb
        exact hb.trans (by nlinarith [NNReal.coe_nonneg L, hClose])
      have hKBound : ‖D w‖ ≤ B / z.im := by
        apply (le_div_iff₀ z.im_pos).2
        simpa only [D, hDReplace, mul_comm] using hKDeriv z w
      have hWeight : ‖densityWeight q₀ (w : ℂ)‖ ≤ (3 * (L : ℝ)) / w.im ^ 2 := by
        simp only [densityWeight, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.coe_im,
          Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg w.im)]
        exact div_le_div_of_nonneg_right hqBound (sq_nonneg _)
      simp only [F, norm_smul]
      exact (mul_le_mul hWeight hKBound (norm_nonneg _) (by positivity)).trans_eq (by
        simp only [UpperHalfPlane.coe_im]
        ring)
    · simp only [F, D, hDReplace, kernel_differential_zero_of_far z w (lt_of_not_ge hClose),
        smul_zero, norm_zero]
      positivity
  change z.im * ‖∫ w in K, F w‖ ≤ C * (L : ℝ)
  calc
    _ ≤ z.im * ∫ w in K, ‖F w‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) z.im_pos.le
    _ ≤ z.im * ∫ w in K, (3 * B * (L : ℝ) / z.im) * (1 / w.im ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ z.im_pos.le
      apply integral_mono_ae hF.norm ((compactWindow_inverse_density_integrable z).const_mul _)
      filter_upwards [ae_restrict_mem (compactWindow_compact z).isClosed.measurableSet] with w hw
      exact hPoint w hw
    _ = 3 * B * M * (L : ℝ) := by
      rw [integral_const_mul, compactWindow_inverse_density_integral]
      dsimp only [M]
      field_simp [z.im_ne_zero]
      <;> ring
    _ ≤ C * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (NNReal.coe_nonneg L)

end WP.Geometry.HyperbolicModel.CutoffSmoothing
