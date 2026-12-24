import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleExactContour

/-! The actual circle period satisfies the original rho/4 Picard--Fuchs
operator on its actual domain. The original paper cycle/basis and numerical
connection problem remain separate. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

/-- The first derivative is a locally proved identity on the whole actual domain. -/
lemma nativeCirclePeriod_deriv {s : ℂ} (hs : s ∈ circleParameterDomain) :
    deriv nativeCirclePeriod s = nativeCircleReciprocalPeriod s / 2 :=
  (nativeCirclePeriod_hasDerivAt hs).deriv

theorem nativeCirclePeriod_second_hasDerivAt {s : ℂ} (hs : s ∈ circleParameterDomain) :
    HasDerivAt (deriv nativeCirclePeriod)
      (-(nativeRho s / 4) * nativeCirclePeriod s) s := by
  have hh := (nativeCircleReciprocalPeriod_hasDerivAt hs).div_const 2
  have hcoef : (-nativeCircleCubicReciprocalPeriod s / 2) / 2 =
      -(nativeRho s / 4) * nativeCirclePeriod s := by
    rw [nativeCircleCubicReciprocalPeriod_eq hs]
    ring
  rw [hcoef] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [circleParameterDomain_open.mem_nhds hs] with q hq
  exact nativeCirclePeriod_deriv hq

/-- Actual integral data, exact original rho/4 coefficient, with no period/PF premise. -/
theorem nativeCirclePeriod_picard_fuchs {s : ℂ} (hs : s ∈ circleParameterDomain) :
    deriv (deriv nativeCirclePeriod) s + (nativeRho s / 4) * nativeCirclePeriod s = 0 := by
  rw [(nativeCirclePeriod_second_hasDerivAt hs).deriv]
  ring

/-- Original coefficient displayed without a hidden rescaling of rho. -/
theorem nativeCirclePeriod_picard_fuchs_explicit {s : ℂ} (hs : s ∈ circleParameterDomain) :
    deriv (deriv nativeCirclePeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeCirclePeriod s = 0 := by
  have hc : nativeRho s / 4 = 5 / (12 * s * (3 * s + 4)) := by
    unfold nativeRho
    rw [div_div]
    congr 1
    ring
  simpa only [hc] using nativeCirclePeriod_picard_fuchs hs

lemma circleLiftRoot_opposite_parameter_hasDerivAt {s : ℂ}
    (hs : s ∈ circleParameterDomain) (t : ℝ) :
    HasDerivAt (fun q => -circleLiftRoot q (t : ℂ))
      (1 / (2 * (-circleLiftRoot s (t : ℂ)))) s := by
  have hh : HasDerivAt (fun q : ℂ => -circleLiftRoot q (t : ℂ))
      (-(1 / (2 * circleLiftRoot s (t : ℂ)))) s :=
    (circleLiftRoot_parameter_hasDerivAt hs t).neg
  convert hh using 1
  rw [mul_neg, div_neg]

/-- Flipping the actual sheet flips both period differentials. -/
lemma nativeCirclePeriod_opposite_sheet (s : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, (-circleLiftRoot s (t : ℂ)) * circleVelocity (t : ℂ)) =
      -nativeCirclePeriod s := by
  unfold nativeCirclePeriod
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  ring

lemma nativeCircleReciprocalPeriod_opposite_sheet (s : ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, circleVelocity (t : ℂ) / (-circleLiftRoot s (t : ℂ))) =
      -nativeCircleReciprocalPeriod s := by
  unfold nativeCircleReciprocalPeriod
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [div_neg]

theorem nativeCirclePeriod_opposite_picard_fuchs {s : ℂ} (hs : s ∈ circleParameterDomain) :
    deriv (deriv (fun q => -nativeCirclePeriod q)) s +
      (nativeRho s / 4) * (-nativeCirclePeriod s) = 0 := by
  have h2 := (nativeCirclePeriod_second_hasDerivAt hs).neg
  have heq : deriv (fun q => -nativeCirclePeriod q) =ᶠ[𝓝 s]
      (fun q => -deriv nativeCirclePeriod q) := by
    filter_upwards [circleParameterDomain_open.mem_nhds hs] with q hq
    rw [nativeCirclePeriod_deriv hq]
    exact ((nativeCirclePeriod_hasDerivAt hq).neg).deriv
  have hi := h2.congr_of_eventuallyEq heq
  rw [hi.deriv]
  ring

end WP.Analysis.PainleveNativeCircle
