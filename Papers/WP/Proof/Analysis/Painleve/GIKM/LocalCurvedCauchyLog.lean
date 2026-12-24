import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalStraightCauchyJump

/-! The local logarithmic primitive on an analytically parameterized contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Metric MeasureTheory Set
open scoped Topology Interval

private lemma complex_dslope_comm (φ : ℂ → ℂ) (x y : ℂ) :
    dslope φ x y = dslope φ y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rw [dslope_of_ne φ hxy.symm, dslope_of_ne φ hxy, slope_comm]

private lemma analyticAt_dslope_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u z : ℂ} (hu : u ∈ U) (hz : z ∈ U) :
    AnalyticAt ℂ (dslope f u) z :=
  (((differentiableOn_dslope (hU.mem_nhds hu)).2 hf).analyticOnNhd hU) z hz

/-- The constant-density primitive on a regular analytic arc in its straightened coordinate. -/
def localCurvedCauchyLog (φ : ℂ → ℂ) (k : ℂ) (a b ε : ℝ) (z : ℂ) : ℂ :=
  localStraightCauchyLog a b ε z +
    log (dslope φ (b : ℂ) z / k) - log (dslope φ (a : ℂ) z / k)

/-- The curvature term is holomorphic through the arc whenever the local chords stay in the
same rotated slit plane. -/
theorem localCurvedCauchyLog_analyticAt {φ : ℂ → ℂ} {U : Set ℂ} {k z : ℂ} {a b ε : ℝ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (ha : (a : ℂ) ∈ U) (hb : (b : ℂ) ∈ U)
    (hz : z ∈ U) (he : ε ≠ 0) (hAZ : a < z.re) (hBZ : z.re < b)
    (hA : dslope φ (a : ℂ) z / k ∈ slitPlane) (hB : dslope φ (b : ℂ) z / k ∈ slitPlane) :
    AnalyticAt ℂ (localCurvedCauchyLog φ k a b ε) z := by
  exact ((localStraightCauchyLog_analyticAt he hAZ hBZ).add
    (((analyticAt_dslope_of_differentiableOn hU hφ hb hz).div_const).clog hB)).sub
    (((analyticAt_dslope_of_differentiableOn hU hφ ha hz).div_const).clog hA)

/-- The curvature term cancels from the side difference. -/
theorem localCurvedCauchyLog_jump (φ : ℂ → ℂ) (k : ℂ) {a x b : ℝ}
    (ha : a < x) (hb : x < b) :
    localCurvedCauchyLog φ k a b 1 x - localCurvedCauchyLog φ k a b (-1) x =
      2 * (Real.pi : ℂ) * I := by
  unfold localCurvedCauchyLog
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, localStraightCauchyLog_jump ha hb]

/-- The exact integral of the original constant density along the analytic arc. -/
theorem integral_localCurvedConstantCauchy {φ : ℂ → ℂ} {U : Set ℂ} {k z : ℂ}
    {a b ε : ℝ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hArc : ∀ s : ℝ, s ∈ [[a, b]] → (s : ℂ) ∈ U)
    (hCut : ∀ s : ℝ, s ∈ [[a, b]] → dslope φ z (s : ℂ) / k ∈ slitPlane)
    (hSide : 0 < ε * z.im) :
    (∫ s in a..b, deriv φ (s : ℂ) / (φ (s : ℂ) - φ z)) =
      localCurvedCauchyLog φ k a b ε z := by
  let F (s : ℝ) := log (dslope φ z (s : ℂ) / k)
  let P (s : ℝ) := deriv φ (s : ℂ) / (φ (s : ℂ) - φ z)
  let Q (s : ℝ) := ((s : ℂ) - z)⁻¹
  have hne (s : ℝ) : (s : ℂ) ≠ z := by
    intro h
    have hi : z.im = 0 := by rw [← h, ofReal_im]
    simp [hi] at hSide
  have hDenom (s : ℝ) (hs : s ∈ [[a, b]]) : φ (s : ℂ) - φ z ≠ 0 := by
    have hD : dslope φ z (s : ℂ) ≠ 0 := by
      intro h
      simpa [h] using slitPlane_ne_zero (hCut s hs)
    rw [← sub_smul_dslope φ z (s : ℂ), smul_eq_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (hne s)) hD
  have hDeriv (s : ℝ) (hs : s ∈ [[a, b]]) : HasDerivAt F (P s - Q s) s := by
    have hLocal : (fun w => dslope φ z w / k) =ᶠ[𝓝 (s : ℂ)]
        (fun w => ((w - z)⁻¹ * (φ w - φ z)) / k) :=
      (dslope_eventuallyEq_slope_of_ne φ (hne s)).mono
        (fun w hw => by
          change dslope φ z w / k = _
          simp only [slope_def_module, smul_eq_mul] at hw
          rw [hw])
    have hO := (hφ.differentiableAt (hU.mem_nhds (hArc s hs))).hasDerivAt
    have hInv := ((hasDerivAt_id (s : ℂ)).sub_const z).inv (sub_ne_zero.mpr (hne s))
    have hA := hInv.mul (hO.sub_const (φ z))
    have he := (hA.div_const k).congr_of_eventuallyEq hLocal
    have hT := ((hasDerivAt_log (hCut s hs)).comp (s : ℂ) he).comp_ofReal
    have hk : k ≠ 0 := by
      intro h
      simpa [h] using slitPlane_ne_zero (hCut s hs)
    convert hT using 1 <;> try rfl
    change P s - Q s = (dslope φ z (s : ℂ) / k)⁻¹ *
      ((-1 / ((s : ℂ) - z) ^ 2 * (φ (s : ℂ) - φ z) +
        ((s : ℂ) - z)⁻¹ * deriv φ (s : ℂ)) / k)
    dsimp only [P, Q]
    rw [dslope_of_ne φ (hne s), slope_def_module, smul_eq_mul]
    field_simp [hk, hDenom s hs, sub_ne_zero.mpr (hne s)]
    ring
  have hP : IntervalIntegrable P volume a b := by
    apply ContinuousOn.intervalIntegrable
    have hD : ContinuousOn (fun s : ℝ => deriv φ (s : ℂ)) [[a, b]] :=
      ((hφ.analyticOnNhd hU).deriv.continuousOn).comp continuous_ofReal.continuousOn hArc
    have hF' : ContinuousOn (fun s : ℝ => φ (s : ℂ)) [[a, b]] :=
      hφ.continuousOn.comp continuous_ofReal.continuousOn hArc
    exact hD.div (hF'.sub continuousOn_const) hDenom
  have hQ : IntervalIntegrable Q volume a b := by
    exact ((continuous_ofReal.sub continuous_const).inv₀
      (fun s => sub_ne_zero.mpr (hne s))).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hP.sub hQ)
  rw [intervalIntegral.integral_sub hP hQ, sub_eq_iff_eq_add] at hFTC
  rw [hFTC]
  change F b - F a + (∫ s in a..b, ((s : ℂ) - z)⁻¹) = _
  rw [integral_localStraightConstantCauchy a b ε hSide, localCurvedCauchyLog]
  simp only [F, complex_dslope_comm φ z]
  abel

end WP.Analysis
