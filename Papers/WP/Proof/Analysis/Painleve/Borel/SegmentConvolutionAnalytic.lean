import Papers.WP.Proof.Analysis.Painleve.Borel.BorelConvolution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Analyticity of the actual straight-line convolution. The derivative bounds
used for differentiation under the integral are derived on compact products;
no analytic continuation of the integral is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory Set Filter Metric
open scoped Topology

/-- A complex parameter integral over a compact real interval is differentiable
when the integrand and its actual parameter derivative are jointly continuous. -/
lemma hasDerivAt_unitInterval_integral_of_continuousOn
    {U : Set ℂ} (hU : IsOpen U) {F F' : ℂ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 1))
    (hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (U ×ˢ Icc 0 1))
    (hd : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun w => F w t) (F' z t) z)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t : ℝ in 0..1, F w t) (∫ t : ℝ in 0..1, F' z t) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hclosed : closedBall z (ε / 2) ⊆ U := by
    intro w hw
    exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith)))
  have hslice (w : ℂ) (hw : w ∈ U) : ContinuousOn (F w) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hw, ht⟩)
  have hslice' (w : ℂ) (hw : w ∈ U) : ContinuousOn (F' w) (Icc (0 : ℝ) 1) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hw, ht⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z (ε / 2)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      (hF'.mono (Set.prod_mono hclosed Subset.rfl))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := ball z (ε / 2)) (bound := fun _ => C)
    (ball_mem_nhds z hhalf) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hslice w hw)).def'.aestronglyMeasurable
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hslice z hz)
  · exact (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hslice' z hz)).def'.aestronglyMeasurable
  · apply ae_of_all
    intro t ht w hw
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    exact hC (w, t) ⟨ball_subset_closedBall hw, ht'⟩
  · apply ae_of_all
    intro t ht w hw
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    exact hd w (hclosed (ball_subset_closedBall hw)) t ht'

/-- Convexity keeps every real radial fraction in the same set. -/
lemma complex_real_fraction_mem {U : Set ℂ} (hcv : Convex ℝ U)
    (h0 : 0 ∈ U) {z : ℂ} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ U := by
  simpa only [Complex.real_smul] using hcv.smul_mem_of_zero_mem h0 hz ht

/-- The literal convolution integrand is integrable, also for parameters on the
boundary of the original convex set. -/
lemma segmentConvolution_intervalIntegrable {K : Set ℂ} (hcv : Convex ℝ K)
    (h0 : 0 ∈ K) {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {z : ℂ} (hz : z ∈ K) :
    IntervalIntegrable (fun t : ℝ => f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  apply ContinuousOn.mul
  · exact hf.comp (by fun_prop) (fun t ht => complex_real_fraction_mem hcv h0 hz ht)
  · apply hg.comp (by fun_prop)
    intro t ht
    have h : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using complex_real_fraction_mem hcv h0 hz h

lemma segmentConvolution_integrand_aestronglyMeasurable {K : Set ℂ} (hcv : Convex ℝ K)
    (h0 : 0 ∈ K) {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {z : ℂ} (hz : z ∈ K) :
    AEStronglyMeasurable (fun t : ℝ => f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z))
      (volume.restrict (Ioc 0 1)) := by
  simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
    (segmentConvolution_intervalIntegrable hcv h0 hf hg hz).def'.aestronglyMeasurable

/-- Analyticity on an open convex set only needs analyticity of the actual
factors there; compactness of the entire domain is unnecessary. -/
lemma segmentConvolution_analyticOnNhd_of_open_convex {U : Set ℂ}
    (hU : IsOpen U) (hcv : Convex ℝ U) (h0 : 0 ∈ U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (segmentConvolution f g) U := by
  let A : ℂ × ℝ → ℂ := fun p => (p.2 : ℂ) * p.1
  let B : ℂ × ℝ → ℂ := fun p => (1 - (p.2 : ℂ)) * p.1
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hAmem : MapsTo A (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    exact complex_real_fraction_mem hcv h0 hp.1 hp.2
  have hBmem : MapsTo B (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    have ht : 1 - p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hp.2.2, by linarith [hp.2.1]⟩
    simpa only [B, Complex.ofReal_sub, Complex.ofReal_one] using
      complex_real_fraction_mem hcv h0 hp.1 ht
  let F : ℂ → ℝ → ℂ := fun z t => f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (deriv f ((t : ℂ) * z) * (t : ℂ)) * g ((1 - (t : ℂ)) * z) +
      f ((t : ℂ) * z) * (deriv g ((1 - (t : ℂ)) * z) * (1 - (t : ℂ)))
  have hcF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 1) :=
    (hf.continuousOn.comp hA.continuousOn hAmem).mul
      (hg.continuousOn.comp hB.continuousOn hBmem)
  have hcF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (U ×ˢ Icc 0 1) := by
    exact (((hf.deriv.continuousOn.comp hA.continuousOn hAmem).mul
      (by fun_prop)).mul (hg.continuousOn.comp hB.continuousOn hBmem)).add
        ((hf.continuousOn.comp hA.continuousOn hAmem).mul
          ((hg.deriv.continuousOn.comp hB.continuousOn hBmem).mul (by fun_prop)))
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' z t) z := by
    have htf : HasDerivAt (fun w => f ((t : ℂ) * w))
        (deriv f ((t : ℂ) * z) * (t : ℂ)) z := by
      simpa only [Function.comp_def, mul_one] using
        ((hf ((t : ℂ) * z) (hAmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul (t : ℂ))
    have htg : HasDerivAt (fun w => g ((1 - (t : ℂ)) * w))
        (deriv g ((1 - (t : ℂ)) * z) * (1 - (t : ℂ))) z := by
      simpa only [Function.comp_def, mul_one] using
        ((hg ((1 - (t : ℂ)) * z) (hBmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul (1 - (t : ℂ)))
    exact htf.mul htg
  have hI : DifferentiableOn ℂ (fun z => ∫ t : ℝ in 0..1, F z t) U := by
    intro z hz
    exact (hasDerivAt_unitInterval_integral_of_continuousOn hU hcF hcF' hd hz).differentiableAt.differentiableWithinAt
  exact analyticOnNhd_id.mul (hI.analyticOnNhd hU)

/-- The compact-convex continuation contract, for the already defined actual
straight-line integral. Boundary continuity also gives the separate
`segmentConvolution_intervalIntegrable` result at every point of `K`. -/
lemma segmentConvolution_analyticOnNhd {K : Set ℂ} (_hK : IsCompact K)
    (hcv : Convex ℝ K) (h0 : 0 ∈ interior K) {f g : ℂ → ℂ}
    (_hf : ContinuousOn f K) (_hg : ContinuousOn g K)
    (hfa : AnalyticOnNhd ℂ f (interior K)) (hga : AnalyticOnNhd ℂ g (interior K)) :
    AnalyticOnNhd ℂ (segmentConvolution f g) (interior K) :=
  segmentConvolution_analyticOnNhd_of_open_convex isOpen_interior hcv.interior h0 hfa hga

/-- The actual weighted line integral is the convolution of `z * f z`
with the constant function one. -/
lemma weightedSegmentPrimitive_eq_convolution (f : ℂ → ℂ) (p : ℂ) :
    p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p)) =
      segmentConvolution (fun z => z * f z) (fun _ => 1) p := by
  unfold segmentConvolution
  simp only [mul_one]
  have he : (fun t : ℝ => (t : ℂ) * p * f ((t : ℂ) * p)) =
      (fun t : ℝ => p * ((t : ℂ) * f ((t : ℂ) * p))) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul]
  ring

lemma weightedSegmentPrimitive_analyticOnNhd_of_open_convex {U : Set ℂ}
    (hU : IsOpen U) (hcv : Convex ℝ U) (h0 : 0 ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun p => p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p))) U := by
  have he : (fun p => p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p))) =
      segmentConvolution (fun z => z * f z) (fun _ => 1) :=
    funext (weightedSegmentPrimitive_eq_convolution f)
  rw [he]
  exact segmentConvolution_analyticOnNhd_of_open_convex hU hcv h0
    (analyticOnNhd_id.mul hf) analyticOnNhd_const

lemma weightedSegmentPrimitive_analyticOnNhd {K : Set ℂ} (_hK : IsCompact K)
    (hcv : Convex ℝ K) (h0 : 0 ∈ interior K) {f : ℂ → ℂ}
    (_hf : ContinuousOn f K) (hfa : AnalyticOnNhd ℂ f (interior K)) :
    AnalyticOnNhd ℂ (fun p => p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p)))
      (interior K) :=
  weightedSegmentPrimitive_analyticOnNhd_of_open_convex isOpen_interior hcv.interior h0 hfa

end WP.Analysis.PainleveBorel
