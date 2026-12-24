import Math.Analysis.EuclideanDisk.EuclideanDiskPairEnergy

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff

namespace WP.Analysis

/-- The variance around the actual Lebesgue ball mean is controlled by the
unscaled energy on the same ball with a uniform radius-squared factor. -/
theorem euclidean_disk_poincare (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f)
    (c : ℂ) (r : ℝ) (hr : 0 < r) :
    (∫ z in ball c r, (f z - (volume.real (ball c r))⁻¹ * ∫ y in ball c r, f y)^2) ≤
      16 * r ^ 2 * ∫ z in ball c r, ‖fderiv ℝ f z‖ ^ 2 := by
  let B : Set ℂ := ball c r
  let μ : Measure ℂ := volume.restrict B
  let m : ℝ := volume.real B
  let b : ℝ := m⁻¹ * ∫ y, f y ∂μ
  let v (x : ℂ) := (f x - b)^2
  let g (x : ℂ) := ‖fderiv ℝ f x‖^2
  let d (p : ℂ × ℂ) := (f p.2 - f p.1)^2
  have hFin : volume B < ⊤ :=
    measure_lt_top_of_subset ball_subset_closedBall
      ((isCompact_closedBall c r).measure_lt_top (μ := volume)).ne
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict B from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hFin⟩
  have hMass : μ.real univ = m := by simp [μ, m, measureReal_def, Measure.restrict_apply]
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' hFin.ne
  have hContInt {a : ℂ → ℝ} (ha : Continuous a) : Integrable a μ :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hv : Integrable v μ := hContInt ((hf.continuous.sub continuous_const).pow 2)
  have hfI : Integrable f μ := hContInt hf.continuous
  have hg : Continuous g := (hf.continuous_fderiv (by norm_num)).norm.pow 2
  have hg0 (z : ℂ) : 0 ≤ g z := sq_nonneg _
  have hCentered : (∫ y, f y - b ∂μ) = 0 := by
    rw [integral_sub hfI (integrable_const _), integral_const, hMass, smul_eq_mul]
    dsimp only [b]
    field_simp [hm.ne']; ring
  have hdC : Continuous d := ((hf.continuous.comp continuous_snd).sub
    (hf.continuous.comp continuous_fst)).pow 2
  have hdI : Integrable d (μ.prod μ) := by
    rw [show μ = volume.restrict B from rfl, Measure.prod_restrict]
    exact (hdC.continuousOn.integrableOn_compact
      ((isCompact_closedBall c r).prod (isCompact_closedBall c r))).mono_set
      (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hInner (x : ℂ) : m * v x ≤ ∫ y, d (x, y) ∂μ := by
    have hPoly : (fun y => d (x, y)) =
        v - (fun y => (2 * (f x - b)) * (f y - b)) + (fun _ => v x) := by
      funext y
      change (f y - f x)^2 = (f y - b)^2 - (2 * (f x - b)) * (f y - b) + (f x - b)^2
      ring
    have hLin : Integrable (fun y => (2 * (f x - b)) * (f y - b)) μ :=
      (hfI.sub (integrable_const b)).const_mul (2 * (f x - b))
    rw [hPoly, integral_add' (hv.sub hLin) (integrable_const _), integral_sub' hv hLin,
      integral_const_mul, hCentered, mul_zero, sub_zero, integral_const, hMass, smul_eq_mul]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hLower : m * (∫ z, v z ∂μ) ≤ ∫ p, d p ∂μ.prod μ := by
    rw [← integral_const_mul, integral_prod d hdI]
    exact integral_mono (hv.const_mul m) hdI.integral_prod_left hInner
  let k (p : ℂ × ℂ) (t : ℝ) := g (affinePath p.1 p.2 t)
  let θ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hKCont : Continuous (Function.uncurry k) :=
    hg.comp (continuous_fst.fst.add (continuous_snd.smul
      (continuous_fst.snd.sub continuous_fst.fst)))
  have hKI : Integrable (Function.uncurry k) ((μ.prod μ).prod θ) := by
    rw [show μ = volume.restrict B from rfl, show θ = volume.restrict (Ioc (0 : ℝ) 1) from rfl,
      Measure.prod_restrict, Measure.prod_restrict]
    exact (hKCont.continuousOn.integrableOn_compact
      (((isCompact_closedBall c r).prod (isCompact_closedBall c r)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
        (prod_mono (prod_mono ball_subset_closedBall ball_subset_closedBall) Ioc_subset_Icc_self)
  have hUpper : (∫ p, d p ∂μ.prod μ) ≤
      (2 * r)^2 * ∫ p, ∫ t, k p t ∂θ ∂μ.prod μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hdI (hKI.integral_prod_left.const_mul _)
    rw [show μ = volume.restrict B from rfl, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)] with p hp
    have hp₁ : dist p.1 c < r := hp.1
    have hp₂ : dist c p.2 < r := by rw [dist_comm]; exact hp.2
    have hDist : ‖p.2 - p.1‖ ≤ 2 * r := by
      rw [← dist_eq_norm, dist_comm]
      exact (dist_triangle p.1 c p.2).trans (by linarith)
    have hNonneg : 0 ≤ ∫ t, k p t ∂θ := integral_nonneg fun _ => hg0 _
    exact (squared_difference_le_segment_energy f hf p.1 p.2).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDist _) hNonneg)
  have hHigh := disk_segment_energy_integral_le hg hg0 c r
  rw [← Measure.prod_restrict] at hHigh
  change (∫ p, ∫ t, k p t ∂θ ∂μ.prod μ) ≤ 4 * m * ∫ z, g z ∂μ at hHigh
  change (∫ z, v z ∂μ) ≤ 16 * r ^ 2 * ∫ z, g z ∂μ
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = m * ∫ z, v z ∂μ := by ring
    _ ≤ _ := hLower.trans (hUpper.trans (mul_le_mul_of_nonneg_left hHigh (sq_nonneg _)))
    _ = _ := by ring

end WP.Analysis
