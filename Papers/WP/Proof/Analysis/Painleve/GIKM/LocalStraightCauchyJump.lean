import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalAnalyticCauchyDensity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Holomorphic side extensions and the oriented jump on a finite straight contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Metric MeasureTheory Set
open scoped Topology Interval

/-- Endpoint primitives for the two holomorphic side extensions of the constant interval density. -/
def localStraightCauchyLog (a b ε : ℝ) (z : ℂ) : ℂ :=
  log (((b : ℂ) - z) * ((ε : ℂ) * I)) -
    log (((a : ℂ) - z) * ((ε : ℂ) * I))

private lemma rotatedReal_sub_im (x ε : ℝ) (z : ℂ) :
    (((x : ℂ) - z) * ((ε : ℂ) * I)).im = (x - z.re) * ε := by
  simp [Complex.mul_im]

private lemma rotatedReal_sub_re (x ε : ℝ) (z : ℂ) :
    (((x : ℂ) - z) * ((ε : ℂ) * I)).re = ε * z.im := by
  simp [Complex.mul_re]
  ring

/-- The integral on either open side is given by its actual logarithmic primitive. -/
theorem integral_localStraightConstantCauchy (a b ε : ℝ) {z : ℂ} (hz : 0 < ε * z.im) :
    (∫ s in a..b, ((s : ℂ) - z)⁻¹) = localStraightCauchyLog a b ε z := by
  have he : (ε : ℂ) * I ≠ 0 := mul_ne_zero
    (ofReal_ne_zero.mpr (left_ne_zero_of_mul (ne_of_gt hz))) I_ne_zero
  have hs (s : ℝ) : (s : ℂ) - z ≠ 0 := by
    intro heq
    have him := congrArg im heq
    simp at him
    have hzi : z.im = 0 := by linarith
    simp [hzi] at hz
  have hDeriv (s : ℝ) : HasDerivAt (fun t : ℝ => log (((t : ℂ) - z) * ((ε : ℂ) * I)))
      (((s : ℂ) - z)⁻¹) s := by
    have hS : (((s : ℂ) - z) * ((ε : ℂ) * I)) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inl (by rwa [rotatedReal_sub_re]))
    have hR : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s :=
      ofRealCLM.hasFDerivAt.hasDerivAt
    have hA := (hR.sub_const z).mul_const ((ε : ℂ) * I)
    have h := (Complex.hasDerivAt_log hS).scomp s hA
    have hM : (1 * ((ε : ℂ) * I)) • (((s : ℂ) - z) * ((ε : ℂ) * I))⁻¹ =
        ((s : ℂ) - z)⁻¹ := by
      rw [smul_eq_mul]
      rw [mul_inv, one_mul, mul_left_comm, mul_inv_cancel₀ he, mul_one]
    simpa only [Function.comp_def, hM] using h
  have hC : Continuous (fun s : ℝ => ((s : ℂ) - z)⁻¹) :=
    (continuous_ofReal.sub continuous_const).inv₀ hs
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
    (hC.intervalIntegrable a b)

/-- The endpoint logarithms extend through the open segment. -/
theorem localStraightCauchyLog_analyticAt {a b ε : ℝ} {z : ℂ} (he : ε ≠ 0)
    (ha : a < z.re) (hb : z.re < b) : AnalyticAt ℂ (localStraightCauchyLog a b ε) z := by
  have hLog (t : ℝ) (ht : t ≠ z.re) :
      AnalyticAt ℂ (fun w => log (((t : ℂ) - w) * ((ε : ℂ) * I))) z := by
    have hS : (((t : ℂ) - z) * ((ε : ℂ) * I)) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr (by
        rw [rotatedReal_sub_im]
        exact mul_ne_zero (sub_ne_zero.mpr ht) he))
    have hA : AnalyticAt ℂ (fun w : ℂ => ((t : ℂ) - w) * ((ε : ℂ) * I)) z :=
      (analyticAt_const.sub analyticAt_id).mul analyticAt_const
    exact hA.clog hS
  exact (hLog b hb.ne').sub (hLog a ha.ne)

private lemma log_pos_mul_I (r : ℝ) (hr : 0 < r) :
    log ((r : ℂ) * I) = (Real.log r : ℂ) + (Real.pi / 2 : ℝ) * I := by
  rw [log_ofReal_mul hr I_ne_zero]
  congr 1
  simp [Complex.log, arg_I]

private lemma log_pos_mul_neg_I (r : ℝ) (hr : 0 < r) :
    log ((r : ℂ) * (-I)) = (Real.log r : ℂ) - (Real.pi / 2 : ℝ) * I := by
  rw [log_ofReal_mul hr (neg_ne_zero.mpr I_ne_zero)]
  simp [Complex.log, arg_neg_I, sub_eq_add_neg]

/-- The upper minus lower constant-density trace is precisely the Cauchy normalization. -/
theorem localStraightCauchyLog_jump {a x b : ℝ} (ha : a < x) (hb : x < b) :
    localStraightCauchyLog a b 1 x - localStraightCauchyLog a b (-1) x =
      2 * (Real.pi : ℂ) * I := by
  rw [localStraightCauchyLog, localStraightCauchyLog]
  simp only [ofReal_one, ofReal_neg, one_mul, neg_mul]
  have hA : (((a : ℂ) - x) * I) = ((x - a : ℝ) : ℂ) * (-I) := by push_cast; ring
  have hN : (((a : ℂ) - x) * (-I)) = ((x - a : ℝ) : ℂ) * I := by push_cast; ring
  rw [hA, hN, ← ofReal_sub, log_pos_mul_I _ (sub_pos.mpr hb),
    log_pos_mul_neg_I _ (sub_pos.mpr ha),
    log_pos_mul_neg_I _ (sub_pos.mpr hb), log_pos_mul_I _ (sub_pos.mpr ha)]
  push_cast
  ring

/-- The two explicit local holomorphic extensions for an analytic straight density. -/
def localStraightAnalyticCauchy (a b ε : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * localStraightCauchyLog a b ε z + ∫ s in a..b, dslope f (s : ℂ) z

private lemma eventually_straightArc_mem_ball {a b : ℝ} {c : ℂ} {r : ℝ}
    (ha : (a : ℂ) ∈ ball c r) (hb : (b : ℂ) ∈ ball c r) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc a b)), ((s : ℝ) : ℂ) ∈ ball c r := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := a) (b := b))] with s hs
  have hab : a < b := hs.1.trans_le hs.2
  let u : ℝ := (b - s) / (b - a)
  let v : ℝ := (s - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr hab).le
  have hv : 0 ≤ v := div_nonneg (sub_pos.mpr hs.1).le (sub_pos.mpr hab).le
  have hOne : u + v = 1 := by
    dsimp [u, v]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  have hS : u • (a : ℂ) + v • (b : ℂ) = (s : ℂ) := by
    rw [real_smul, real_smul, ← ofReal_mul, ← ofReal_mul, ← ofReal_add]
    congr 1
    dsimp [u, v]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  rw [← hS]
  exact convex_ball c r ha hb hu hv hOne


/-- The extension is holomorphic at points between the endpoints, including on the segment. -/
theorem localStraightAnalyticCauchy_analyticAt {a b ε : ℝ} {c z : ℂ} {r R : ℝ}
    (he : ε ≠ 0) (ha : a < z.re) (hb : z.re < b)
    (hA : (a : ℂ) ∈ ball c r) (hB : (b : ℂ) ∈ ball c r) (hz : z ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hf : Measurable f) (hF : AnalyticOnNhd ℂ f (ball c R)) :
    AnalyticAt ℂ (localStraightAnalyticCauchy a b ε f) z := by
  have hab := ha.trans hb
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hInt : Integrable (fun _ : ℝ => (1 : ℂ)) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => (1 : ℂ))).intervalIntegrable a b).1
  have hD := localCauchyDividedDifference_differentiableOn continuous_ofReal.measurable hInt hf
    hr hF (eventually_straightArc_mem_ball hA hB)
  have hDD : DifferentiableOn ℂ (fun w => ∫ s in a..b, dslope f (s : ℂ) w) (ball c r) := by
    simpa only [intervalIntegral.integral_of_le hab.le, one_mul, μ] using hD
  have hZ : z ∈ ball c R := (mem_ball.mp hz).trans hr
  exact ((hF z hZ).mul (localStraightCauchyLog_analyticAt he ha hb)).add
    (hDD.analyticOnNhd isOpen_ball z hz)

/-- Off the straight segment, the extension is exactly the same interval Cauchy integral. -/
theorem localStraightAnalyticCauchy_eq_integral {a b ε : ℝ} {c z : ℂ} {r R : ℝ}
    (hab : a < b) (hside : 0 < ε * z.im)
    (hA : (a : ℂ) ∈ ball c r) (hB : (b : ℂ) ∈ ball c r) (hz : z ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hf : Measurable f) (hF : AnalyticOnNhd ℂ f (ball c R)) :
    localStraightAnalyticCauchy a b ε f z = ∫ s in a..b, f (s : ℂ) / ((s : ℂ) - z) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hInt : Integrable (fun _ : ℝ => (1 : ℂ)) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => (1 : ℂ))).intervalIntegrable a b).1
  have hne (s : ℝ) : (s : ℂ) ≠ z := by
    intro he
    have him : z.im = 0 := by rw [← he, ofReal_im]
    simp [him] at hside
  have hC : Continuous (fun s : ℝ => ((s : ℂ) - z)⁻¹) :=
    (continuous_ofReal.sub continuous_const).inv₀ (fun s => sub_ne_zero.mpr (hne s))
  have hK : Integrable (fun s : ℝ => (1 : ℂ) / ((s : ℂ) - z)) μ := by
    simpa only [one_div, μ, IntegrableOn] using (hC.intervalIntegrable a b).1
  have hEq := localCauchy_subtract_analyticDensity continuous_ofReal.measurable hInt hf hr hF
    (eventually_straightArc_mem_ball hA hB) hz (.of_forall hne) hK
  rw [localStraightAnalyticCauchy, ← integral_localStraightConstantCauchy a b ε hside]
  simpa only [intervalIntegral.integral_of_le hab.le, μ, one_div, one_mul] using hEq.symm

/-- Analytic interval densities inherit the oriented upper-minus-lower jump. -/
theorem localStraightAnalyticCauchy_jump {a x b : ℝ} {f : ℂ → ℂ} (ha : a < x) (hb : x < b) :
    localStraightAnalyticCauchy a b 1 f x - localStraightAnalyticCauchy a b (-1) f x =
      (2 * (Real.pi : ℂ) * I) * f x := by
  simp only [localStraightAnalyticCauchy, add_sub_add_right_eq_sub, ← mul_sub]
  rw [localStraightCauchyLog_jump ha hb, mul_comm]

end WP.Analysis
