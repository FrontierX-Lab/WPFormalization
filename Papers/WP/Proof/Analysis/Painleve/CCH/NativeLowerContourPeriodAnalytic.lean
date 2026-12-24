import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourParameterJets
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic

/-! Actual differentiated two-piece integrals. Local domination is derived
by the existing compact parameter-interval theorem, not assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveBorel
open scoped Topology

def lowerPiecePeriod (arc : Bool) (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, lowerPieceRoot arc s (t : ℂ) * lowerPieceVelocity arc (t : ℂ)

def lowerPieceReciprocalPeriod (arc : Bool) (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc s (t : ℂ)

def lowerPieceCubicReciprocalPeriod (arc : Bool) (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc s (t : ℂ) ^ 3

def nativeLowerContourCubicReciprocalPeriod (s : ℂ) : ℂ :=
  lowerPieceCubicReciprocalPeriod false s + lowerPieceCubicReciprocalPeriod true s

lemma lowerPiecePeriod_integrable (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    IntervalIntegrable (fun t : ℝ => lowerPieceRoot arc s (t : ℂ) *
      lowerPieceVelocity arc (t : ℂ)) volume 0 1 :=
  ((lowerPieceRoot_real_continuous arc hs).mul
    (lowerPieceVelocity_real_continuous arc)).intervalIntegrable 0 1

lemma lowerPieceReciprocalPeriod_integrable (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    IntervalIntegrable (fun t : ℝ => lowerPieceVelocity arc (t : ℂ) /
      lowerPieceRoot arc s (t : ℂ)) volume 0 1 :=
  ((lowerPieceVelocity_real_continuous arc).div (lowerPieceRoot_real_continuous arc hs)
    (lowerPieceRoot_ne_zero arc hs)).intervalIntegrable 0 1

lemma lowerPieceCubicReciprocalPeriod_integrable (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    IntervalIntegrable (fun t : ℝ => lowerPieceVelocity arc (t : ℂ) /
      lowerPieceRoot arc s (t : ℂ) ^ 3) volume 0 1 :=
  ((lowerPieceVelocity_real_continuous arc).div ((lowerPieceRoot_real_continuous arc hs).pow 3)
    (fun t => pow_ne_zero 3 (lowerPieceRoot_ne_zero arc hs t))).intervalIntegrable 0 1

lemma lowerPieceVelocity_joint_continuous (arc : Bool) :
    Continuous (fun p : ℂ × ℝ => lowerPieceVelocity arc (p.2 : ℂ)) :=
  (lowerPieceVelocity_real_continuous arc).comp continuous_snd

lemma lowerPiecePeriod_hasDerivAt (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    HasDerivAt (lowerPiecePeriod arc) (lowerPieceReciprocalPeriod arc s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => lowerPieceRoot arc q (t : ℂ) * lowerPieceVelocity arc (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (1 / 2 : ℂ) *
    (lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc q (t : ℂ))
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    (lowerPieceRoot_joint_continuous arc).mul
      (lowerPieceVelocity_joint_continuous arc).continuousOn
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((lowerPieceVelocity_joint_continuous arc).continuousOn.div
      (lowerPieceRoot_joint_continuous arc) (fun p hp => lowerPieceRoot_ne_zero arc hp.1 p.2))
  have hd (q : ℂ) (hq : q ∈ lowerContourDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (lowerPieceRoot_parameter_hasDerivAt arc hq t).mul_const
      (lowerPieceVelocity arc (t : ℂ))
    convert hh using 1
    dsimp only [F']
    field_simp [lowerPieceRoot_ne_zero arc hq t]
  have hi : HasDerivAt (lowerPiecePeriod arc)
      ((1 / 2 : ℂ) * lowerPieceReciprocalPeriod arc s) s := by
    unfold lowerPiecePeriod lowerPieceReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn lowerContourDomain_open hF hF' hd hs
  convert hi using 1
  ring

lemma lowerPieceReciprocalPeriod_hasDerivAt (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    HasDerivAt (lowerPieceReciprocalPeriod arc) (-lowerPieceCubicReciprocalPeriod arc s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q t => lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc q (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun q t => (-1 / 2 : ℂ) *
    (lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc q (t : ℂ) ^ 3)
  have hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    (lowerPieceVelocity_joint_continuous arc).continuousOn.div (lowerPieceRoot_joint_continuous arc)
      (fun p hp => lowerPieceRoot_ne_zero arc hp.1 p.2)
  have hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((lowerPieceVelocity_joint_continuous arc).continuousOn.div
      ((lowerPieceRoot_joint_continuous arc).pow 3)
        (fun p hp => pow_ne_zero 3 (lowerPieceRoot_ne_zero arc hp.1 p.2)))
  have hd (q : ℂ) (hq : q ∈ lowerContourDomain) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' q t) q := by
    have hh := (lowerPieceRoot_parameter_inverse_hasDerivAt arc hq t).const_mul
      (lowerPieceVelocity arc (t : ℂ))
    convert hh using 1
    · funext w
      dsimp only [F]
      ring
    · dsimp only [F']
      field_simp [lowerPieceRoot_ne_zero arc hq t]
  have hi : HasDerivAt (lowerPieceReciprocalPeriod arc)
      ((-1 / 2 : ℂ) * lowerPieceCubicReciprocalPeriod arc s) s := by
    unfold lowerPieceReciprocalPeriod lowerPieceCubicReciprocalPeriod
    simpa only [F, F', intervalIntegral.integral_const_mul] using
      hasDerivAt_unitInterval_integral_of_continuousOn lowerContourDomain_open hF hF' hd hs
  convert hi using 1
  ring

/-- The result is for the original two-piece data, not a new period alias. -/
theorem nativeLowerContourPeriod_hasDerivAt {s : ℂ} (hs : s ∈ lowerContourDomain) :
    HasDerivAt nativeLowerContourPeriod (nativeLowerContourReciprocalPeriod s / 2) s := by
  have hh := (lowerPiecePeriod_hasDerivAt false hs).add (lowerPiecePeriod_hasDerivAt true hs)
  change HasDerivAt nativeLowerContourPeriod
    (lowerPieceReciprocalPeriod false s / 2 + lowerPieceReciprocalPeriod true s / 2) s at hh
  have he : lowerPieceReciprocalPeriod false s / 2 + lowerPieceReciprocalPeriod true s / 2 =
      nativeLowerContourReciprocalPeriod s / 2 := by
    rw [show nativeLowerContourReciprocalPeriod s =
      lowerPieceReciprocalPeriod false s + lowerPieceReciprocalPeriod true s by rfl]
    ring
  rwa [he] at hh

theorem nativeLowerContourReciprocalPeriod_hasDerivAt {s : ℂ} (hs : s ∈ lowerContourDomain) :
    HasDerivAt nativeLowerContourReciprocalPeriod
      (-nativeLowerContourCubicReciprocalPeriod s / 2) s := by
  have hh := (lowerPieceReciprocalPeriod_hasDerivAt false hs).add
    (lowerPieceReciprocalPeriod_hasDerivAt true hs)
  change HasDerivAt nativeLowerContourReciprocalPeriod
    (-lowerPieceCubicReciprocalPeriod false s / 2 +
      -lowerPieceCubicReciprocalPeriod true s / 2) s at hh
  have he : -lowerPieceCubicReciprocalPeriod false s / 2 +
      -lowerPieceCubicReciprocalPeriod true s / 2 =
        -nativeLowerContourCubicReciprocalPeriod s / 2 := by
    unfold nativeLowerContourCubicReciprocalPeriod
    ring
  rwa [he] at hh

theorem nativeLowerContourPeriod_analytic :
    AnalyticOnNhd ℂ nativeLowerContourPeriod lowerContourDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeLowerContourPeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt)
    lowerContourDomain_open

theorem nativeLowerContourReciprocalPeriod_analytic :
    AnalyticOnNhd ℂ nativeLowerContourReciprocalPeriod lowerContourDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeLowerContourReciprocalPeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt)
    lowerContourDomain_open

end WP.Analysis.PainleveNativeLowerContour
