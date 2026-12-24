import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHolomorphicDominatedIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue

/-! Removing the constant-density singularity from a local contour Cauchy integral. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter Metric MeasureTheory Set
open scoped Topology

private lemma measurable_dslope_parameter {f : ℂ → ℂ} (hf : Measurable f) (z : ℂ) :
    Measurable (fun v => dslope f v z) := by
  classical
  have h : (fun v => dslope f v z) = fun v =>
      if v = z then deriv f z else (z - v)⁻¹ * (f z - f v) := by
    funext v
    rcases eq_or_ne v z with rfl | hv
    · simp
    · simp [hv, dslope_of_ne f hv.symm, slope_def_module, smul_eq_mul]
  rw [h]
  exact Measurable.ite (measurableSet_singleton z) measurable_const
    ((measurable_const.sub measurable_id).inv.mul (measurable_const.sub hf))

private lemma norm_dslope_le_of_norm_deriv_le {f : ℂ → ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) (hf : ∀ z ∈ U, DifferentiableAt ℂ f z)
    {B : ℝ} (hB : ∀ z ∈ U, ‖deriv f z‖ ≤ B) {u v : ℂ} (hu : u ∈ U) (hv : v ∈ U) :
    ‖dslope f u v‖ ≤ B := by
  rcases eq_or_ne v u with rfl | huv
  · simpa only [dslope_same] using hB v hv
  rw [dslope_of_ne _ huv, slope_def_module, smul_eq_mul, norm_mul, norm_inv]
  have hP : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hL := hU.norm_image_sub_le_of_norm_deriv_le hf hB hu hv
  exact (inv_mul_le_iff₀ hP).mpr (by simpa only [mul_comm] using hL)

/-- A regular analytic coordinate has all nearby chords in the same rotated slit plane. -/
theorem exists_ball_dslope_div_mem_slitPlane {f : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f c) (h₀ : deriv f c ≠ 0) :
    ∃ r > 0, AnalyticOnNhd ℂ f (ball c r) ∧
      ∀ u ∈ ball c r, ∀ v ∈ ball c r, dslope f u v / deriv f c ∈ slitPlane := by
  let k := deriv f c
  let g (w : ℂ) := f w - k * w
  have hK : 0 < ‖k‖ := norm_pos_iff.mpr h₀
  have hN : ∀ᶠ w in 𝓝 c, AnalyticAt ℂ f w ∧ ‖deriv f w - k‖ < ‖k‖ / 2 := by
    have hD : ContinuousAt (fun w => ‖deriv f w - k‖) c :=
      (hf.deriv.continuousAt.sub continuousAt_const).norm
    have hSmall : ‖deriv f c - k‖ < ‖k‖ / 2 := by
      change ‖k - k‖ < ‖k‖ / 2
      simpa only [sub_self, norm_zero] using half_pos hK
    exact hf.eventually_analyticAt.and (hD.eventually_lt_const hSmall)
  obtain ⟨r, hr, hR⟩ := eventually_nhds_iff_ball.mp hN
  have hG (w : ℂ) (hw : w ∈ ball c r) : HasDerivAt g (deriv f w - k) w := by
    have hLin : HasDerivAt (fun z : ℂ => k * z) k w := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul k
    exact ((hR w hw).1.differentiableAt.hasDerivAt).sub hLin
  refine ⟨r, hr, fun w hw => (hR w hw).1, fun u hu v hv => ?_⟩
  have hBound : ‖dslope g u v‖ ≤ ‖k‖ / 2 :=
    norm_dslope_le_of_norm_deriv_le (convex_ball c r)
      (fun w hw => (hG w hw).differentiableAt)
      (fun w hw => by rw [(hG w hw).deriv]; exact (hR w hw).2.le) hu hv
  have hDiff : dslope g u v = dslope f u v - k := by
    rcases eq_or_ne v u with rfl | hne
    · simpa only [dslope_same] using (hG v hv).deriv
    rw [dslope_of_ne g hne, dslope_of_ne f hne, slope_def_module, slope_def_module,
      smul_eq_mul, smul_eq_mul]
    dsimp only [g]
    field_simp [sub_ne_zero.mpr hne]
    ring
  have hEq : dslope f u v / k - 1 = dslope g u v / k := by
    rw [hDiff, sub_div, div_self h₀]
  apply ball_one_subset_slitPlane
  rw [mem_ball, dist_eq_norm, hEq, norm_div]
  exact (div_lt_iff₀ hK).mpr (by linarith only [hBound, hK])

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

/-- The Cauchy integral of the divided difference is holomorphic across the local arc. -/
theorem localCauchyDividedDifference_differentiableOn {p w : T → ℂ} (hp : Measurable p)
    (hw : Integrable w μ) {f : ℂ → ℂ} (hf : Measurable f) {c : ℂ} {r R : ℝ}
    (hr : r < R) (ha : AnalyticOnNhd ℂ f (ball c R))
    (hArc : ∀ᵐ s ∂μ, p s ∈ ball c r) :
    DifferentiableOn ℂ (fun z => ∫ s, w s * dslope f (p s) z ∂μ) (ball c r) := by
  have hclosed : closedBall c r ⊆ ball c R :=
    fun _ hz => (mem_closedBall.mp hz).trans_lt hr
  have hD : ContinuousOn (deriv f) (closedBall c r) :=
    fun v hv => (ha v (hclosed hv)).deriv.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hD
  have hDiff : DifferentiableOn ℂ f (ball c r) :=
    fun z hz => (ha z (hclosed (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  apply differentiableOn_integral_of_holomorphic_dominated
    (bound := fun s => B * ‖w s‖) isOpen_ball
  · intro z
    exact hw.aestronglyMeasurable.mul
      (((measurable_dslope_parameter hf z).comp hp).aestronglyMeasurable)
  · filter_upwards [hArc] with s hs
    have hConst : DifferentiableOn ℂ (fun _ : ℂ => w s) (ball c r) :=
      differentiableOn_const _
    exact hConst.mul ((differentiableOn_dslope (isOpen_ball.mem_nhds hs)).2 hDiff)
  · filter_upwards [hArc] with s hs z hz
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (norm_dslope_le_of_norm_deriv_le (convex_closedBall c r)
        (fun v hv => (ha v (hclosed hv)).differentiableAt) hB
        (ball_subset_closedBall hs) (ball_subset_closedBall hz)) (norm_nonneg _)
  · exact hw.norm.const_mul B

/-- Only the constant-density Cauchy integral can have a jump on an analytic local arc. -/
theorem localCauchy_subtract_analyticDensity {p w : T → ℂ} (hp : Measurable p)
    (hw : Integrable w μ) {f : ℂ → ℂ} (hf : Measurable f) {c : ℂ} {r R : ℝ}
    (hr : r < R) (ha : AnalyticOnNhd ℂ f (ball c R))
    (hArc : ∀ᵐ s ∂μ, p s ∈ ball c r)
    {z : ℂ} (hz : z ∈ ball c r) (hne : ∀ᵐ s ∂μ, p s ≠ z)
    (hKernel : Integrable (fun s => w s / (p s - z)) μ) :
    (∫ s, w s * f (p s) / (p s - z) ∂μ) =
      f z * (∫ s, w s / (p s - z) ∂μ) + ∫ s, w s * dslope f (p s) z ∂μ := by
  have hclosed : closedBall c r ⊆ ball c R :=
    fun _ hv => (mem_closedBall.mp hv).trans_lt hr
  have hD : ContinuousOn (deriv f) (closedBall c r) :=
    fun v hv => (ha v (hclosed hv)).deriv.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hD
  have hInt : Integrable (fun s => w s * dslope f (p s) z) μ := by
    apply (hw.norm.const_mul B).mono'
      (hw.aestronglyMeasurable.mul
        (((measurable_dslope_parameter hf z).comp hp).aestronglyMeasurable))
    filter_upwards [hArc] with s hs
    change ‖w s * dslope f (p s) z‖ ≤ B * ‖w s‖
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (norm_dslope_le_of_norm_deriv_le (convex_closedBall c r)
        (fun v hv => (ha v (hclosed hv)).differentiableAt) hB
        (ball_subset_closedBall hs) (ball_subset_closedBall hz)) (norm_nonneg _)
  rw [← integral_const_mul, ← integral_add (hKernel.const_mul (f z)) hInt]
  apply integral_congr_ae
  filter_upwards [hne] with s hs
  rw [dslope_of_ne _ hs.symm, slope_def_module, smul_eq_mul]
  field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hs.symm]
  ring

end WP.Analysis
