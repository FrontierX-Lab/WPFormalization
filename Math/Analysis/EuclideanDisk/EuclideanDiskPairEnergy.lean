import Math.Analysis.EuclideanDisk.EuclideanDiskAffineSlice
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff

namespace WP.Analysis

private theorem disk_integrable_continuous {f : ℂ → ℝ} (hf : Continuous f) (c : ℂ) (r : ℝ) :
    IntegrableOn f (ball c r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

private theorem affinePath_reversed (x y : ℂ) (t : ℝ) :
    affinePath x y t = affinePath y x (1 - t) := by
  rw [affinePath_barycentric, affinePath_barycentric, sub_sub_cancel, add_comm]

private theorem segment_integrand_integrable_prod {g : ℂ → ℝ} (hg : Continuous g)
    (c : ℂ) (r : ℝ) :
    Integrable (fun p : ((ℂ × ℂ) × ℝ) => g (affinePath p.1.1 p.1.2 p.2))
      (((volume.restrict (ball c r)).prod (volume.restrict (ball c r))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hC : Continuous (fun p : ((ℂ × ℂ) × ℝ) => g (affinePath p.1.1 p.1.2 p.2)) := by
    unfold affinePath
    exact hg.comp (continuous_fst.fst.add (continuous_snd.smul
      (continuous_fst.snd.sub continuous_fst.fst)))
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact (hC.continuousOn.integrableOn_compact
    (((isCompact_closedBall c r).prod (isCompact_closedBall c r)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (prod_mono (prod_mono ball_subset_closedBall ball_subset_closedBall) Ioc_subset_Icc_self)

/-- The mean over both disk endpoints and unit time of the energy along each
segment is bounded using the affine slice in the endpoint with larger weight. -/
theorem disk_segment_energy_integral_le {g : ℂ → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z)
    (c : ℂ) (r : ℝ) :
    (∫ p in ball c r ×ˢ ball c r, (∫ t in Ioc (0 : ℝ) 1, g (affinePath p.1 p.2 t))
      ∂volume.prod volume) ≤ 4 * (volume.real (ball c r)) * ∫ z in ball c r, g z := by
  let B : Set ℂ := ball c r
  let μ : Measure ℂ := volume.restrict B
  let θ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let k (p : ℂ × ℂ) (t : ℝ) := g (affinePath p.1 p.2 t)
  let A : ℝ := ∫ z, g z ∂μ
  let m : ℝ := volume.real B
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict B from rfl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_lt_top_of_subset ball_subset_closedBall
      ((isCompact_closedBall c r).measure_lt_top (μ := volume)).ne⟩
  have hMass : μ.real univ = m := by
    simp [μ, m, measureReal_def, Measure.restrict_apply]
  have hθ : θ.real univ = 1 := by simp [θ, measureReal_def, Real.volume_Ioc]
  have hInt : Integrable (Function.uncurry k) ((μ.prod μ).prod θ) :=
    segment_integrand_integrable_prod hg c r
  have hK (s : ℝ) : Continuous (fun p : ℂ × ℂ => k p s) :=
    hg.comp (continuous_fst.add (continuous_const.smul (continuous_snd.sub continuous_fst)))
  have hKI (s : ℝ) : Integrable (fun p : ℂ × ℂ => k p s) (μ.prod μ) := by
    rw [show μ = volume.restrict B from rfl, Measure.prod_restrict]
    exact ((hK s).continuousOn.integrableOn_compact
      ((isCompact_closedBall c r).prod (isCompact_closedBall c r))).mono_set
      (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hHalf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      (∫ p, k p s ∂μ.prod μ) ≤ 4 * m * A := by
    rw [integral_prod_symm _ (hKI s)]
    calc
      _ ≤ ∫ _ : ℂ, 4 * A ∂μ := by
        apply integral_mono_ae ((hKI s).integral_prod_right) (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) (isOpen_ball (x := c) (ε := r)).measurableSet] with y hy
        exact disk_affine_slice_le hy hs g hg hn
      _ = _ := by rw [integral_const, hMass, smul_eq_mul]; ring
  have hAll (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      (∫ p, k p s ∂μ.prod μ) ≤ 4 * m * A := by
    by_cases h : s ≤ 1 / 2
    · exact hHalf s ⟨hs.1.le, h⟩
    · have hs' : 1 - s ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨sub_nonneg.mpr hs.2, by linarith⟩
      calc
        _ = ∫ p : ℂ × ℂ, k p.swap (1 - s) ∂μ.prod μ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun p => congrArg g (affinePath_reversed p.1 p.2 s))
        _ = ∫ p, k p (1 - s) ∂μ.prod μ := integral_prod_swap (μ := μ) (ν := μ) (fun p => k p (1 - s))
        _ ≤ _ := hHalf (1 - s) hs'
  rw [← Measure.prod_restrict]
  change (∫ p, ∫ s, k p s ∂θ ∂μ.prod μ) ≤ 4 * m * A
  rw [integral_integral_swap hInt]
  calc
    _ ≤ ∫ _ : ℝ, 4 * m * A ∂θ := by
      refine integral_mono_ae hInt.integral_prod_right (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hAll s hs
    _ = _ := by rw [integral_const, hθ, one_smul]

end WP.Analysis
