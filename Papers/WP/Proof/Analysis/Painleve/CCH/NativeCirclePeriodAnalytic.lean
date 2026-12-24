import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleParameterJets
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic

/-! Differentiation of the actual circle integrals. The existing compact
parameter-integral theorem derives its own local dominating constant from
joint continuity on a closed parameter disk times [0,1]. No integral
interchange, analyticity, or Picard--Fuchs property is added as an input. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveBorel
open scoped Topology

/-- Actual cubic reciprocal moment on the very same lift. -/
def nativeCircleCubicReciprocalPeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, circleVelocity (t : ℂ) / circleLiftRoot s (t : ℂ) ^ 3

lemma circleVelocity_joint_continuous :
    Continuous (fun p : ℂ × ℝ => circleVelocity (p.2 : ℂ)) :=
  circleVelocity_real_continuous.comp continuous_snd

lemma nativeCircleCubicReciprocalPeriod_integrable {s : ℂ} (hs : s ∈ circleParameterDomain) :
    IntervalIntegrable (fun t : ℝ => circleVelocity (t : ℂ) / circleLiftRoot s (t : ℂ) ^ 3)
      volume 0 1 :=
  (circleVelocity_real_continuous.div ((circleLiftRoot_real_continuous hs).pow 3)
    (fun t => pow_ne_zero 3 (circleLiftRoot_real_ne_zero hs t))).intervalIntegrable 0 1

theorem nativeCirclePeriod_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) :
    HasDerivAt nativeCirclePeriod (nativeCircleReciprocalPeriod s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => circleLiftRoot q (t : ℂ) * circleVelocity (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (1 / 2 : ℂ) *
    (circleVelocity (t : ℂ) / circleLiftRoot q (t : ℂ))
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    circleLiftRoot_joint_continuous.mul circleVelocity_joint_continuous.continuousOn
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (circleVelocity_joint_continuous.continuousOn.div
      circleLiftRoot_joint_continuous (fun p hp => circleLiftRoot_real_ne_zero hp.1 p.2))
  have hd (q : ℂ) (hq : q ∈ circleParameterDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (circleLiftRoot_parameter_hasDerivAt hq t).mul_const (circleVelocity (t : ℂ))
    convert hh using 1
    dsimp only [F']
    field_simp [circleLiftRoot_real_ne_zero hq t]
  have hi : HasDerivAt nativeCirclePeriod
      ((1 / 2 : ℂ) * nativeCircleReciprocalPeriod s) s := by
    unfold nativeCirclePeriod nativeCircleReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn circleParameterDomain_open hF hF' hd hs
  convert hi using 1
  ring

theorem nativeCircleReciprocalPeriod_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) :
    HasDerivAt nativeCircleReciprocalPeriod (-nativeCircleCubicReciprocalPeriod s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => circleVelocity (t : ℂ) / circleLiftRoot q (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (-1 / 2 : ℂ) *
    (circleVelocity (t : ℂ) / circleLiftRoot q (t : ℂ) ^ 3)
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    circleVelocity_joint_continuous.continuousOn.div circleLiftRoot_joint_continuous
      (fun p hp => circleLiftRoot_real_ne_zero hp.1 p.2)
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (circleParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (circleVelocity_joint_continuous.continuousOn.div
      (circleLiftRoot_joint_continuous.pow 3)
        (fun p hp => pow_ne_zero 3 (circleLiftRoot_real_ne_zero hp.1 p.2)))
  have hd (q : ℂ) (hq : q ∈ circleParameterDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (circleLiftRoot_parameter_inverse_hasDerivAt hq t).const_mul
      (circleVelocity (t : ℂ))
    convert hh using 1
    · funext w
      dsimp only [F]
      ring
    · dsimp only [F']
      field_simp [circleLiftRoot_real_ne_zero hq t]
  have hi : HasDerivAt nativeCircleReciprocalPeriod
      ((-1 / 2 : ℂ) * nativeCircleCubicReciprocalPeriod s) s := by
    unfold nativeCircleReciprocalPeriod nativeCircleCubicReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn circleParameterDomain_open hF hF' hd hs
  convert hi using 1
  ring

/-- Actual circle periods are analytic on the actual domain. -/
theorem nativeCirclePeriod_analytic : AnalyticOnNhd ℂ nativeCirclePeriod circleParameterDomain := by
  apply DifferentiableOn.analyticOnNhd _ circleParameterDomain_open
  intro s hs
  exact (nativeCirclePeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt

theorem nativeCircleReciprocalPeriod_analytic :
    AnalyticOnNhd ℂ nativeCircleReciprocalPeriod circleParameterDomain := by
  apply DifferentiableOn.analyticOnNhd _ circleParameterDomain_open
  intro s hs
  exact (nativeCircleReciprocalPeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt

end WP.Analysis.PainleveNativeCircle
