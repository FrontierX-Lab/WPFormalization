import Papers.WP.Proof.Geometry.ActualCompactCalibration.CutoffScalars
import Papers.WP.Proof.Geometry.ActualCompactCalibration.CompactEstimate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace WP.V5.Stage1.CompactCalibration

/-- A literal globally smooth compact cutoff after zero extension from the
actual upper half plane. R is logarithmic height scale; M is horizontal scale. -/
def cuspCutoff (R M : ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then radialCutoff (z.re/M) * radialCutoff (Real.log z.im/R) else 0

theorem cuspCutoff_bounds (R M : ℝ) (z : ℂ) :
    0 ≤ cuspCutoff R M z ∧ cuspCutoff R M z ≤ 1 := by
  by_cases hy : 0 < z.im
  · rw [cuspCutoff, ite_eq_left hy]
    have ha := radialCutoff_bounds (z.re/M)
    have hb := radialCutoff_bounds (Real.log z.im/R)
    exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩
  · simp [cuspCutoff, hy]

theorem cuspCutoff_support_bounds (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    {z : ℂ} (hz : z ∈ Function.support (cuspCutoff R M)) :
    0 < z.im ∧ |z.re| ≤ 2*M ∧ Real.exp (-2*R) ≤ z.im ∧ z.im ≤ Real.exp (2*R) := by
  have hz0 : cuspCutoff R M z ≠ 0 := hz
  have hy : 0 < z.im := by
    by_contra hn
    exact hz0 (by simp [cuspCutoff, hn])
  rw [cuspCutoff, ite_eq_left hy] at hz0
  have hx : radialCutoff (z.re/M) ≠ 0 := left_ne_zero_of_mul hz0
  have ht : radialCutoff (Real.log z.im/R) ≠ 0 := right_ne_zero_of_mul hz0
  have hx' : |z.re/M| < 2 := lt_of_not_ge (fun h => hx (radialCutoff_zero h))
  have ht' : |Real.log z.im/R| < 2 := lt_of_not_ge (fun h => ht (radialCutoff_zero h))
  rw [abs_div, abs_of_pos hM] at hx'
  rw [abs_div, abs_of_pos hR] at ht'
  have hx'' := (div_lt_iff₀ hM).mp hx'
  have ht'' := (div_lt_iff₀ hR).mp ht'
  have hl : -2*R < Real.log z.im := by linarith [(abs_lt.mp ht'').1]
  have hu : Real.log z.im < 2*R := (abs_lt.mp ht'').2
  refine ⟨hy, hx''.le, ?_, ?_⟩
  · have h : Real.exp (-2*R) < z.im := by
      simpa only [Real.exp_log hy] using Real.exp_lt_exp.mpr hl
    exact h.le
  · have h : z.im < Real.exp (2*R) := by
      simpa only [Real.exp_log hy] using Real.exp_lt_exp.mpr hu
    exact h.le

theorem cuspCutoff_tsupport_positive (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    tsupport (cuspCutoff R M) ⊆ {z : ℂ | 0 < z.im} := by
  have hs : Function.support (cuspCutoff R M) ⊆
      {z : ℂ | Real.exp (-2*R) ≤ z.im} := by
    intro z hz
    exact (cuspCutoff_support_bounds R M hR hM hz).2.2.1
  have hc : tsupport (cuspCutoff R M) ⊆
      {z : ℂ | Real.exp (-2*R) ≤ z.im} :=
    closure_minimal hs (isClosed_le continuous_const Complex.continuous_im)
  intro z hz
  exact (Real.exp_pos _).trans_le (hc hz)

theorem cuspCutoff_hasCompactSupport (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    HasCompactSupport (cuspCutoff R M) := by
  have hs : Function.support (cuspCutoff R M) ⊆
      Metric.closedBall (0 : ℂ) (2*M + Real.exp (2*R)) := by
    intro z hz
    rcases cuspCutoff_support_bounds R M hR hM hz with ⟨hy, hx, _, hu⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add hx (by simpa only [abs_of_pos hy] using hu))
  exact (isCompact_closedBall (0 : ℂ) (2*M + Real.exp (2*R))).of_isClosed_subset
    isClosed_closure (closure_minimal hs Metric.isClosed_closedBall)

theorem cuspCutoff_contDiff (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    ContDiff ℝ ∞ (cuspCutoff R M) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hy : 0 < z.im
  · have hp : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
      (Complex.continuous_im.tendsto z).eventually (Ioi_mem_nhds hy)
    have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log w.im) z :=
      Complex.imCLM.contDiff.contDiffAt.log hy.ne'
    have hformula : ContDiffAt ℝ ∞
        (fun w : ℂ => radialCutoff (w.re/M) * radialCutoff (Real.log w.im/R)) z :=
      (radialCutoff_contDiff.contDiffAt.comp z
        (Complex.reCLM.contDiff.contDiffAt.div_const M)).mul
      (radialCutoff_contDiff.contDiffAt.comp z (hlog.div_const R))
    apply hformula.congr_of_eventuallyEq
    filter_upwards [hp] with w hw
    exact ite_eq_left hw
  · have hn : z ∉ tsupport (cuspCutoff R M) :=
      fun hz => hy (cuspCutoff_tsupport_positive R M hR hM hz)
    have he : cuspCutoff R M =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) z).congr_of_eventuallyEq he

/-- A concrete admissible compact test, rather than an assumed test-family field. -/
theorem actual_cusp_compact_calibration
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M) :
    IntegrableOn (fun z : ℂ => cuspCutoff R M z / z.im^2 -
      fderiv ℝ (cuspCutoff R M) z Complex.I / z.im) E ∧
      IntegrableOn (fun z : ℂ => |cuspCutoff R M z| / |z.im|) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, cuspCutoff R M z / z.im^2 -
        fderiv ℝ (cuspCutoff R M) z Complex.I / z.im| ≤
        ∫ z in frontier E, |cuspCutoff R M z| / |z.im|
          ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
  exact compact_plane_calibration_estimate E hE hfront (cuspCutoff R M)
    ((cuspCutoff_contDiff R M hR hM).of_le (by simp))
    (cuspCutoff_hasCompactSupport R M hR hM) (cuspCutoff_tsupport_positive R M hR hM)

end WP.V5.Stage1.CompactCalibration
