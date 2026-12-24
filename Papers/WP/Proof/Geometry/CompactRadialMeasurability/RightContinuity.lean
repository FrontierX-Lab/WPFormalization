import Papers.WP.Proof.Geometry.CompactRadialMeasurability.ClassMass
import Mathlib.MeasureTheory.Measure.Continuity

/-! The original finite measure of ambient closed balls is right continuous.
No geodesic or inward-approximation assumption is used. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem closedBall_mass_tendsto_right (X : CompactPointedMeasured) (r : ℝ) :
    Tendsto (fun t : ℝ => X.measure (closedBall X.root t)) (𝓝[>] r)
      (𝓝 (X.measure (closedBall X.root r))) := by
  have h := tendsto_measure_biInter_gt (μ := X.measure) (s := fun t : ℝ => closedBall X.root t)
    (a := r) (fun _ _ => isClosed_closedBall.nullMeasurableSet)
    (fun _ _ _ h => closedBall_subset_closedBall h)
    ⟨r+1, by linarith, measure_ne_top X.measure _⟩
  simpa only [Metric.biInter_gt_closedBall, Function.comp_def] using h

theorem exists_radial_mass_margin (X : CompactPointedMeasured) (r : ℝ) (a : ℝ≥0∞)
    (ha : X.measure (closedBall X.root r) < a) :
    ∃ ε : ℝ, 0 < ε ∧
      X.measure (closedBall X.root (r + 2 * ε)) + ENNReal.ofReal ε < a := by
  have hm : Tendsto (fun ε : ℝ => r + 2 * ε) (𝓝[>] 0) (𝓝[>] r) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun ε : ℝ => r + 2 * ε) (𝓝 0) (𝓝 (r + 2 * 0)) := by
        exact (show Continuous (fun ε : ℝ => r + 2 * ε) by fun_prop).tendsto 0
      simpa only [mul_zero, add_zero] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      change r < r + 2 * ε
      linarith
  have hmeasure := (closedBall_mass_tendsto_right X r).comp hm
  have he : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht := hmeasure.add he
  simp only [add_zero] at ht
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt := ht.eventually (Iio_mem_nhds ha)
  obtain ⟨ε, hε, hb⟩ := (Filter.Eventually.and hpos hlt).exists
  exact ⟨ε, hε, hb⟩

end WP.V5.MeasuredGeometry.RadialClass
