import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallCircleLift
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic

/-! Actual closed regular-locus path and actual periods on an energy disk
including zero. Parameter integration is justified by compact local bounds. -/
noncomputable section
namespace WP.Analysis.PainleveNativeSmallCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeCircle PainleveBorel
open scoped Topology

def smallCircleFiber (s : ℂ) :=
  {p : ℂ × ℂ | (nativeWeierstrass s).toAffine.Nonsingular p.1 p.2}

def smallCirclePoint (s : ℂ) (hs : s ∈ smallCircleDomain) (t : ℝ) : smallCircleFiber s :=
  ⟨(circlePhase (t : ℂ), ((Real.sqrt 3 : ℝ) : ℂ) * smallCircleRoot s (t : ℂ)),
    smallCircleRoot_nonsingular hs t⟩

lemma smallCirclePhase_real_continuous : Continuous (fun t : ℝ => circlePhase (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (circlePhase_hasDerivAt (t : ℂ)).comp_ofReal.continuousAt

lemma smallCircleVelocity_real_continuous :
    Continuous (fun t : ℝ => smallCircleVelocity (t : ℂ)) :=
  continuous_const.mul smallCirclePhase_real_continuous

lemma smallCirclePoint_continuous (s : ℂ) (hs : s ∈ smallCircleDomain) :
    Continuous (smallCirclePoint s hs) :=
  (smallCirclePhase_real_continuous.prodMk
    (continuous_const.mul (smallCircleRoot_real_continuous hs))).subtype_mk _

lemma smallCirclePoint_closed (s : ℂ) (hs : s ∈ smallCircleDomain) :
    smallCirclePoint s hs 1 = smallCirclePoint s hs 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change circlePhase (1 : ℂ) = circlePhase 0
    simpa only [zero_add] using circlePhase_periodic 0
  · change ((Real.sqrt 3 : ℝ) : ℂ) * smallCircleRoot s (1 : ℂ) =
      ((Real.sqrt 3 : ℝ) : ℂ) * smallCircleRoot s 0
    rw [show smallCircleRoot s (1 : ℂ) = smallCircleRoot s 0 by
      simpa only [zero_add] using smallCircleRoot_periodic s 0]

def nativeSmallCircleCycle (s : ℂ) (hs : s ∈ smallCircleDomain) :
    Path (smallCirclePoint s hs 0) (smallCirclePoint s hs 0) :=
  Path.ofLine (smallCirclePoint_continuous s hs).continuousOn rfl (smallCirclePoint_closed s hs)

def nativeSmallCirclePeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, smallCircleRoot s (t : ℂ) * smallCircleVelocity (t : ℂ)

def nativeSmallCircleReciprocalPeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, smallCircleVelocity (t : ℂ) / smallCircleRoot s (t : ℂ)

def nativeSmallCircleCubicReciprocalPeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, smallCircleVelocity (t : ℂ) / smallCircleRoot s (t : ℂ) ^ 3

lemma nativeSmallCirclePeriod_integrable {s : ℂ} (hs : s ∈ smallCircleDomain) :
    IntervalIntegrable (fun t : ℝ => smallCircleRoot s (t : ℂ) *
      smallCircleVelocity (t : ℂ)) volume 0 1 :=
  ((smallCircleRoot_real_continuous hs).mul
    smallCircleVelocity_real_continuous).intervalIntegrable 0 1

lemma nativeSmallCircleReciprocalPeriod_integrable {s : ℂ} (hs : s ∈ smallCircleDomain) :
    IntervalIntegrable (fun t : ℝ => smallCircleVelocity (t : ℂ) /
      smallCircleRoot s (t : ℂ)) volume 0 1 :=
  (smallCircleVelocity_real_continuous.div (smallCircleRoot_real_continuous hs)
    (smallCircleRoot_real_ne_zero hs)).intervalIntegrable 0 1

lemma nativeSmallCircleCubicReciprocalPeriod_integrable {s : ℂ} (hs : s ∈ smallCircleDomain) :
    IntervalIntegrable (fun t : ℝ => smallCircleVelocity (t : ℂ) /
      smallCircleRoot s (t : ℂ) ^ 3) volume 0 1 :=
  (smallCircleVelocity_real_continuous.div ((smallCircleRoot_real_continuous hs).pow 3)
    (fun t => pow_ne_zero 3 (smallCircleRoot_real_ne_zero hs t))).intervalIntegrable 0 1

lemma smallCircleVelocity_joint_continuous :
    Continuous (fun p : ℂ × ℝ => smallCircleVelocity (p.2 : ℂ)) :=
  smallCircleVelocity_real_continuous.comp continuous_snd

lemma smallCircleRoot_inverse_parameter_hasDerivAt {s : ℂ}
    (hs : s ∈ smallCircleDomain) (t : ℝ) :
    HasDerivAt (fun q => 1 / smallCircleRoot q (t : ℂ))
      (-1 / (2 * smallCircleRoot s (t : ℂ) ^ 3)) s := by
  have hh := (smallCircleRoot_parameter_hasDerivAt hs t).inv
    (smallCircleRoot_real_ne_zero hs t)
  convert hh using 1
  · funext q
    simp only [one_div, Pi.inv_apply]
  · field_simp [smallCircleRoot_real_ne_zero hs t]

theorem nativeSmallCirclePeriod_hasDerivAt {s : ℂ} (hs : s ∈ smallCircleDomain) :
    HasDerivAt nativeSmallCirclePeriod (nativeSmallCircleReciprocalPeriod s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => smallCircleRoot q (t : ℂ) * smallCircleVelocity (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (1 / 2 : ℂ) *
    (smallCircleVelocity (t : ℂ) / smallCircleRoot q (t : ℂ))
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (smallCircleDomain ×ˢ Icc (0 : ℝ) 1) :=
    smallCircleRoot_joint_continuous.mul smallCircleVelocity_joint_continuous.continuousOn
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (smallCircleDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (smallCircleVelocity_joint_continuous.continuousOn.div
      smallCircleRoot_joint_continuous (fun p hp => smallCircleRoot_real_ne_zero hp.1 p.2))
  have hd (q : ℂ) (hq : q ∈ smallCircleDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (smallCircleRoot_parameter_hasDerivAt hq t).mul_const (smallCircleVelocity (t : ℂ))
    convert hh using 1
    dsimp only [F']
    field_simp [smallCircleRoot_real_ne_zero hq t]
  have hi : HasDerivAt nativeSmallCirclePeriod
      ((1 / 2 : ℂ) * nativeSmallCircleReciprocalPeriod s) s := by
    unfold nativeSmallCirclePeriod nativeSmallCircleReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn smallCircleDomain_open hF hF' hd hs
  convert hi using 1
  ring

theorem nativeSmallCircleReciprocalPeriod_hasDerivAt {s : ℂ}
    (hs : s ∈ smallCircleDomain) :
    HasDerivAt nativeSmallCircleReciprocalPeriod
      (-nativeSmallCircleCubicReciprocalPeriod s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => smallCircleVelocity (t : ℂ) / smallCircleRoot q (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (-1 / 2 : ℂ) *
    (smallCircleVelocity (t : ℂ) / smallCircleRoot q (t : ℂ) ^ 3)
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (smallCircleDomain ×ˢ Icc (0 : ℝ) 1) :=
    smallCircleVelocity_joint_continuous.continuousOn.div smallCircleRoot_joint_continuous
      (fun p hp => smallCircleRoot_real_ne_zero hp.1 p.2)
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (smallCircleDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (smallCircleVelocity_joint_continuous.continuousOn.div
      (smallCircleRoot_joint_continuous.pow 3)
        (fun p hp => pow_ne_zero 3 (smallCircleRoot_real_ne_zero hp.1 p.2)))
  have hd (q : ℂ) (hq : q ∈ smallCircleDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (smallCircleRoot_inverse_parameter_hasDerivAt hq t).const_mul
      (smallCircleVelocity (t : ℂ))
    convert hh using 1
    · funext w
      dsimp only [F]
      ring
    · dsimp only [F']
      field_simp [smallCircleRoot_real_ne_zero hq t]
  have hi : HasDerivAt nativeSmallCircleReciprocalPeriod
      ((-1 / 2 : ℂ) * nativeSmallCircleCubicReciprocalPeriod s) s := by
    unfold nativeSmallCircleReciprocalPeriod nativeSmallCircleCubicReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn smallCircleDomain_open hF hF' hd hs
  convert hi using 1
  ring

theorem nativeSmallCirclePeriod_analytic :
    AnalyticOnNhd ℂ nativeSmallCirclePeriod smallCircleDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeSmallCirclePeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt)
    smallCircleDomain_open

theorem nativeSmallCircleReciprocalPeriod_analytic :
    AnalyticOnNhd ℂ nativeSmallCircleReciprocalPeriod smallCircleDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeSmallCircleReciprocalPeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt)
    smallCircleDomain_open

end WP.Analysis.PainleveNativeSmallCircle
