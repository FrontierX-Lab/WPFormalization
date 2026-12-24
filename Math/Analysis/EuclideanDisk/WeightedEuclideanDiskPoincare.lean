import Math.Analysis.EuclideanDisk.EuclideanDiskPoincare
import Math.Analysis.WeightedVariance

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff ENNReal

namespace WP.Analysis

/-- Transfer the same-disk estimate to a comparable measure using a pointwise
bound on the energy of the coordinate representative. -/
theorem weighted_euclidean_disk_poincare {c : ℂ} {r : ℝ} (hr : 0 < r)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : 0 < ν.real univ)
    {m M L : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hLow : ENNReal.ofReal m • volume.restrict (ball c r) ≤ ν)
    (hHigh : ν ≤ ENNReal.ofReal M • volume.restrict (ball c r))
    (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) (e : ℂ → ℝ)
    (he : Integrable e ν) (he0 : ∀ x, 0 ≤ e x)
    (hE : ∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ^ 2 ≤ L * e x) :
    (∫ z, (f z - (ν.real univ)⁻¹ * ∫ y, f y ∂ν)^2 ∂ν) ≤
      (16 * M * L / m) * r^2 * ∫ z, e z ∂ν := by
  let B := ball c r
  let μ : Measure ℂ := volume.restrict B
  let b := (μ.real univ)⁻¹ * ∫ y, f y ∂μ
  let g (x : ℂ) := ‖fderiv ℝ f x‖^2
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict B from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_lt_top_of_subset ball_subset_closedBall
      ((isCompact_closedBall c r).measure_lt_top (μ := volume)).ne⟩
  have hContInt {a : ℂ → ℝ} (ha : Continuous a) : Integrable a μ :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hMass : μ.real univ = volume.real B := by simp [μ, measureReal_def, Measure.restrict_apply]
  have hVar : (∫ z, (f z - b)^2 ∂μ) ≤ 16 * r^2 * ∫ z, g z ∂μ := by
    dsimp only [b]
    rw [hMass]
    exact euclidean_disk_poincare f hf c r hr
  have hEμ : Integrable e μ :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
      (he.mono_measure hLow)
  have hLμ : (∫ z, g z ∂μ) ≤ L * ∫ z, e z ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hContInt ((hf.continuous_fderiv (by norm_num)).norm.pow 2))
      (hEμ.const_mul L) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    exact hE z hz
  have hEν : m * (∫ z, e z ∂μ) ≤ ∫ z, e z ∂ν := by
    have h := integral_mono_measure hLow (ae_of_all _ he0) he
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hm.le, smul_eq_mul] at h
  have hUpper := integral_sq_sub_mean_le_of_measure_le hν hM hHigh
      (hContInt hf.continuous) (hContInt (hf.continuous.pow 2))
  refine hUpper.trans ?_
  calc
    _ ≤ M * (16 * r^2 * ∫ z, g z ∂μ) := mul_le_mul_of_nonneg_left hVar hM
    _ ≤ M * (16 * r^2 * (L * ∫ z, e z ∂μ)) := by
      gcongr
    _ = ((16 * M * L / m) * r^2) * (m * ∫ z, e z ∂μ) := by
      field_simp [hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hEν (by positivity)

end WP.Analysis
