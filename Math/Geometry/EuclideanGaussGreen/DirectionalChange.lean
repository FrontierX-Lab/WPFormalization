import Math.Geometry.EuclideanGaussGreen.HorizontalSweep
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal MeasureTheory symmDiff

namespace WP.Geometry.Classical

/-- Points where membership changes under the horizontal backwards translation. -/
def horizontalChange (E : Set ℂ) (h : ℝ) : Set ℂ :=
  E ∆ ((fun z : ℂ => z - (h : ℂ)) ⁻¹' E)

theorem horizontalChange_measurable {E : Set ℂ} (hE : MeasurableSet E) (h : ℝ) :
    MeasurableSet (horizontalChange E h) :=
  hE.symmDiff (hE.preimage (measurable_id.sub measurable_const))

theorem horizontalChange_subset_sweep (E : Set ℂ) {h : ℝ} (hh : 0 ≤ h) :
    horizontalChange E h ⊆ horizontalSweep (frontier E) h := by
  intro z hz
  have hSide : (z ∈ E ∧ z - (h : ℂ) ∉ E) ∨ (z - (h : ℂ) ∈ E ∧ z ∉ E) :=
    Set.mem_symmDiff.mp hz
  have hFound : ∃ w ∈ frontier E, w ∈ segment ℝ z (z - (h : ℂ)) := by
    rcases hSide with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · exact exists_frontier_mem_segment_of_mem_notMem h₁ h₂
    · rw [segment_symm]
      exact exists_frontier_mem_segment_of_mem_notMem h₂ h₁
  obtain ⟨w, hwF, hw⟩ := hFound
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  refine ⟨_, hwF, t * h, ⟨mul_nonneg ht.1 hh, mul_le_of_le_one_left hh ht.2⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp only [smul_sub, sub_smul, one_smul, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Weighted horizontal difference estimate on the real compact test itself.
`K` is the fixed compact neighbourhood used for all small shifts in the application. -/
theorem lintegral_horizontalChange_le (E : Set ℂ) (hE : MeasurableSet E)
    {h : ℝ} (hh : 0 < h) {φ : ℂ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (K : Set ℂ) (hK : ∀ z, φ z ≠ 0 → ∀ t ∈ Icc (0 : ℝ) h, z - (t : ℂ) ∈ K) :
    ∫⁻ z in horizontalChange E h, ENNReal.ofReal |φ z| ≤
      ENNReal.ofReal h * ∫⁻ w in frontier E ∩ K, ENNReal.ofReal (|φ w| + (L : ℝ) * h) ∂μH[1] := by
  let A := horizontalChange E h
  let B := frontier E ∩ K
  let g : ℂ → ℝ := fun z => |φ z|
  let f : ℂ → ℝ := fun z => |φ z| + (L : ℝ) * h
  change (∫⁻ z in A, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal h * ∫⁻ z in B, ENNReal.ofReal (f z) ∂μH[1]
  have hg : Continuous g := hφ.continuous.abs
  have hf : Continuous f := hg.add continuous_const
  have hg0 : 0 ≤ g := fun z => abs_nonneg _
  have hf0 : 0 ≤ f := fun z => add_nonneg (abs_nonneg _) (mul_nonneg L.coe_nonneg hh.le)
  have hSubset (q : ℝ) (hq : 0 < q) :
      {z | q < g z} ∩ A ⊆ horizontalSweep ({z | q < f z} ∩ B) h := by
    rintro z ⟨hz, hza⟩
    obtain ⟨w, hwF, t, ht, hzEq⟩ := horizontalChange_subset_sweep E hh.le hza
    have hwEq : w = z - (t : ℂ) := eq_sub_of_add_eq hzEq.symm
    have hzNe : φ z ≠ 0 := by
      intro hzZero
      change q < |φ z| at hz
      rw [hzZero, abs_zero] at hz
      exact (not_lt_of_ge hq.le) hz
    have hwK : w ∈ K := by
      rw [hwEq]
      exact hK z hzNe t ht
    have hDist : dist z w ≤ h := by
      rw [dist_eq_norm, hzEq]
      have hEq : w + (t : ℂ) - w = (t : ℂ) := by abel
      rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    have hLip : |φ z - φ w| ≤ (L : ℝ) * h := by
      simpa only [Real.dist_eq] using hφ.dist_le_mul_of_le hDist
    have hG : g z ≤ f w := by
      change |φ z| ≤ |φ w| + (L : ℝ) * h
      calc
        |φ z| = |φ w + (φ z - φ w)| := by congr 1; ring
        _ ≤ |φ w| + |φ z - φ w| := abs_add_le _ _
        _ ≤ _ := add_le_add_right hLip _
    refine ⟨w, ⟨hz.trans_le hG, hwF, hwK⟩, t, ht, hzEq⟩
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hg0) hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hf0) hf.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have hqg : MeasurableSet {z | q < g z} := measurableSet_lt measurable_const hg.measurable
  have hqf : MeasurableSet {z | q < f z} := measurableSet_lt measurable_const hf.measurable
  rw [Measure.restrict_apply hqg, Measure.restrict_apply hqf]
  exact (measure_mono (hSubset q hq)).trans (volume_horizontalSweep_le _ hh)

end WP.Geometry.Classical
