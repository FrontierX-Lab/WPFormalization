import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ComplexHalfCollarMass
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2TraceFourier

/-! The original period-one complex circle mass is controlled by its
literal mean and angular energy. ALL integer Fourier modes and their zero
mode are retained; the coefficient is exactly (2*pi)^(-2). -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

theorem actual_circle_C1_mass_le_mean_energy (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hperiod : f 1 = f 0) :
    (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) ≤
      ‖∫ theta in (0 : ℝ)..1, f theta‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∫ theta in (0 : ℝ)..1, ‖deriv f theta‖ ^ 2 := by
  let C := (2 * Real.pi) ^ 2
  let a := fun k : ℤ => ‖actualCircleCoefficient f k‖ ^ 2
  let E := ∫ theta in (0 : ℝ)..1, ‖deriv f theta‖ ^ 2
  have hC : 0 < C := sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)
  have ha (k : ℤ) : 0 ≤ a k := sq_nonneg _
  have hfreq (k : ℤ) (hk : k ≠ 0) : C ≤ (2 * Real.pi * |(k : ℝ)|) ^ 2 := by
    have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
      by_cases hp : 0 < k
      · have hp' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        rw [abs_of_pos (by exact_mod_cast hp)]
        exact hp'
      · have hn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_neg (by linarith)]
        linarith
    have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hprod := mul_le_mul_of_nonneg_left habs hpi.le
    dsimp only [C]
    nlinarith
  have hnonzero (s : Finset ℤ) : C * ∑ k ∈ s.erase 0, a k ≤ E := by
    calc
      _ ≤ ∑ k ∈ s.erase 0, (2 * Real.pi * |(k : ℝ)|) ^ 2 * a k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hfreq k (Finset.ne_of_mem_erase hk)) (ha k)
      _ ≤ _ := actualCircleCoefficients_angular_energy (s.erase 0) f hf hperiod
  have hfinite (s : Finset ℤ) : C * ∑ k ∈ s, a k ≤ C * a 0 + E := by
    by_cases h0 : 0 ∈ s
    · rw [← Finset.sum_erase_add _ _ h0, mul_add]
      linarith [hnonzero s]
    · have he : s.erase 0 = s := Finset.erase_eq_of_notMem h0
      have h := hnonzero s
      rw [he] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hC.le (ha 0)))
  have hm : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).mpr
      ((hf.continuous.norm.pow 2).intervalIntegrable 0 1).1
  have hp := actualCircleCoefficients_full_parseval_L2 f hm
  have ht : Tendsto (fun s : Finset ℤ => C * ∑ k ∈ s, a k) atTop
      (𝓝 (C * ∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) := by
    have h := hp.mul_left C
    change Tendsto (fun s : Finset ℤ => ∑ k ∈ s, C * a k) atTop
      (𝓝 (C * ∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) at h
    simpa only [Finset.mul_sum] using h
  have hscaled := le_of_tendsto ht (Eventually.of_forall hfinite)
  have hc0 : actualCircleCoefficient f 0 = ∫ theta in (0 : ℝ)..1, f theta := by
    simp [actualCircleCoefficient, circleMode]
  change C * _ ≤ C * ‖actualCircleCoefficient f 0‖ ^ 2 + E at hscaled
  rw [hc0] at hscaled
  calc
    _ ≤ (C * ‖∫ theta in (0 : ℝ)..1, f theta‖ ^ 2 + E) / C :=
      (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hscaled)
    _ = _ := by
      rw [add_div, mul_div_cancel_left₀ _ hC.ne', div_eq_mul_inv]
      dsimp only [C, E]
      ac_rfl

end WP.V5.Stage1.FermiCollar
