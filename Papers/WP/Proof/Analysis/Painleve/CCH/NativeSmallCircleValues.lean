import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallCirclePeriods

/-! Exact values from genuine Mathlib Cauchy integrals on the unit circle.
No residue or period initial value is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeSmallCircle
open Complex Set Filter MeasureTheory Metric PainleveNativeElliptic PainleveNativeCircle
open scoped Topology

lemma smallCirclePhase_eq_circleMap (t : ℝ) :
    circlePhase (t : ℂ) = circleMap 0 1 (2 * Real.pi * t) := by
  simp only [circlePhase, circleMap, Complex.ofReal_one, one_mul, zero_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- Exact orientation and time normalization, valid for the actual integrals. -/
lemma smallCircleIntegral_eq_circleIntegral (f : ℂ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, smallCircleVelocity (t : ℂ) * f (circlePhase (t : ℂ))) =
      ∮ z in C(0, 1), f z := by
  let g : ℝ → ℂ := fun θ => deriv (circleMap 0 1) θ * f (circleMap 0 1 θ)
  have hh := intervalIntegral.smul_integral_comp_mul_left (f := g)
    (a := (0 : ℝ)) (b := 1) (2 * Real.pi)
  norm_num only [mul_zero, mul_one] at hh
  rw [circleIntegral]
  change _ = ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, g θ
  rw [← hh, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [g]
  rw [deriv_circleMap, ← smallCirclePhase_eq_circleMap]
  simp only [Complex.real_smul, smallCircleVelocity, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

lemma smallCircle_zero_radical_slit {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    1 + u / 3 ∈ slitPlane := by
  have hn : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
  have hr := (abs_le.mp (abs_re_le_norm u)).1
  apply Or.inl
  have he : (1 + u / 3).re = 1 + u.re / 3 := by norm_num [Complex.div_re]
  rw [he]
  linarith

lemma smallCircle_zero_radical_analytic {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (fun v => sqrt (1 + v / 3)) u := by
  exact (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
    (smallCircle_zero_radical_slit hu)).comp (f := fun v : ℂ => 1 + v / 3)
      (analyticAt_const.add (analyticAt_id.div_const (c := (3 : ℂ))))

lemma smallCircle_zero_radical_ne_zero {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    sqrt (1 + u / 3) ≠ 0 := by
  intro h
  have hh := Complex.cpow_nat_inv_pow (1 + u / 3) (by norm_num : (2 : ℕ) ≠ 0)
  change sqrt (1 + u / 3) ^ 2 = _ at hh
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact (slitPlane_ne_zero (smallCircle_zero_radical_slit hu)) hh.symm

/-- The actual r du period vanishes, by Cauchy--Goursat on its analytic integrand. -/
theorem nativeSmallCirclePeriod_zero : nativeSmallCirclePeriod 0 = 0 := by
  have hd : DifferentiableOn ℂ (fun u => u * sqrt (1 + u / 3))
      (closedBall (0 : ℂ) 1) := fun u hu =>
    DifferentiableAt.differentiableWithinAt
      (analyticAt_id.mul (smallCircle_zero_radical_analytic hu)).differentiableAt
  have hz := (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
    (by norm_num : (0 : ℝ) ≤ 1)
  rw [← smallCircleIntegral_eq_circleIntegral] at hz
  unfold nativeSmallCirclePeriod
  convert hz using 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smallCircleRoot, smallCircleRadicand, zero_div, add_zero]
  ring

/-- The actual du/r period is 2 pi i; Cauchy's formula computes the residue. -/
theorem nativeSmallCircleReciprocalPeriod_zero :
    nativeSmallCircleReciprocalPeriod 0 = 2 * (Real.pi : ℂ) * I := by
  have hd : DifferentiableOn ℂ (fun u => 1 / sqrt (1 + u / 3))
      (closedBall (0 : ℂ) 1) := fun u hu =>
    (analyticAt_const.div (smallCircle_zero_radical_analytic hu)
      (smallCircle_zero_radical_ne_zero hu)).differentiableAt.differentiableWithinAt
  have hz := hd.circleIntegral_sub_inv_smul (by norm_num : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  norm_num only [sub_zero, zero_div, add_zero, sqrt_one, div_one, smul_eq_mul, mul_one] at hz
  rw [← smallCircleIntegral_eq_circleIntegral] at hz
  unfold nativeSmallCircleReciprocalPeriod
  convert hz using 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smallCircleRoot, smallCircleRadicand, zero_div, add_zero]
  field_simp [circlePhase_ne_zero (t : ℂ)]

/-- Original period normalization, not a coordinate-rescaled derivative. -/
theorem nativeSmallCirclePeriod_zero_hasDerivAt :
    HasDerivAt nativeSmallCirclePeriod ((Real.pi : ℂ) * I) 0 := by
  have hh := nativeSmallCirclePeriod_hasDerivAt smallCircleDomain_zero
  rw [nativeSmallCircleReciprocalPeriod_zero] at hh
  convert hh using 1
  ring

theorem nativeSmallCirclePeriod_zero_deriv :
    deriv nativeSmallCirclePeriod 0 = (Real.pi : ℂ) * I :=
  nativeSmallCirclePeriod_zero_hasDerivAt.deriv

end WP.Analysis.PainleveNativeSmallCircle
