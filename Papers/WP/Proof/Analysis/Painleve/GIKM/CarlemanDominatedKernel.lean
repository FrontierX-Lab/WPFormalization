import Papers.WP.Proof.Analysis.Painleve.GIKM.BoundedContourKernel
import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator

/-! Bounded contour operators with the Carleman inverse-sum estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private lemma norm_opposite_ray_base {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖((s : ℂ) * 1 - (t : ℂ) * (-1))⁻¹‖ = (s + t)⁻¹ := by
  have hZ : (s : ℂ) * 1 - (t : ℂ) * (-1) = ((s + t : ℝ) : ℂ) := by push_cast; ring
  rw [hZ, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hs ht)]

variable {K : ℝ × ℝ → ℂ} {C : ℝ}

private theorem integrable_carleman_dominated_rows (hK : Measurable K) (_hC : 0 ≤ C)
    (hBound : ∀ s t : ℝ, 0 < s → 0 < t → ‖K (s, t)‖ ≤ C / (s + t)) (f : CauchyHalfRayL2) :
    ∀ᵐ s ∂rayMeasure, Integrable (fun t => K (s, t) * f t) rayMeasure := by
  have hf := (Lp.stronglyMeasurable f).measurable
  obtain ⟨hBase, _, _⟩ := cross_ray_cauchy_memLp (v := 1) (w := -1) (by simp) (by simp)
    (by norm_num) hf (Lp.memLp f)
  have hPos := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
  filter_upwards [hBase, hPos] with s hs hs₀
  have hS : 0 < s := hs₀
  refine (hs.norm.const_mul C).mono'
    ((measurable_contourKernel_row hK s).mul hf).aestronglyMeasurable ?_
  filter_upwards [hPos] with t ht
  have hT : 0 < t := ht
  rw [norm_mul, norm_mul, norm_opposite_ray_base hS hT, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hBound s t hS hT) (norm_nonneg _)

private theorem carleman_dominated_integrals_memLp (hK : Measurable K)
    (hC : 0 ≤ C) (hBound : ∀ s t : ℝ, 0 < s → 0 < t → ‖K (s, t)‖ ≤ C / (s + t))
    (f : CauchyHalfRayL2) :
    MemLp (contourKernelIntegral rayMeasure K f) 2 rayMeasure ∧
      eLpNorm (contourKernelIntegral rayMeasure K f) 2 rayMeasure ≤
        ENNReal.ofReal (C * Real.pi) * eLpNorm f 2 rayMeasure := by
  have hf := (Lp.stronglyMeasurable f).measurable
  apply contourKernelIntegral_memLp_of_lintegral_square hK hf (Lp.memLp f)
  calc
    _ ≤ ∫⁻ s, (∫⁻ t, ‖K (s, t)‖ₑ * ‖f t‖ₑ ∂rayMeasure) ^ (2 : ℕ) ∂rayMeasure := by
      apply lintegral_mono
      intro s
      apply pow_le_pow_left' _ 2
      simpa only [contourKernelIntegral, enorm_mul] using
        enorm_integral_le_lintegral_enorm (μ := rayMeasure) (fun t => K (s, t) * f t)
    _ ≤ _ := by
      refine carleman_dominated_lintegral_square_bound (K := fun st => ‖K st‖ₑ) hC hf.enorm ?_
      intro s t hs ht
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hBound s t hs ht)

/-- A contour kernel with inverse-sum domination gives a bounded operator on the original half-line. -/
def carlemanDominatedKernelCLM (hK : Measurable K) (hC : 0 ≤ C)
    (hBound : ∀ s t : ℝ, 0 < s → 0 < t → ‖K (s, t)‖ ≤ C / (s + t)) :
    CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  boundedContourKernelCLM (integrable_carleman_dominated_rows hK hC hBound)
    (carleman_dominated_integrals_memLp hK hC hBound) (mul_nonneg hC Real.pi_pos.le)

theorem carlemanDominatedKernelCLM_ae (hK : Measurable K) (hC : 0 ≤ C)
    (hBound : ∀ s t : ℝ, 0 < s → 0 < t → ‖K (s, t)‖ ≤ C / (s + t))
    (f : CauchyHalfRayL2) :
    (carlemanDominatedKernelCLM hK hC hBound f : ℝ → ℂ) =ᵐ[rayMeasure]
      contourKernelIntegral rayMeasure K f :=
  boundedContourKernelCLM_ae _ _ _ f

theorem norm_carlemanDominatedKernelCLM_le (hK : Measurable K) (hC : 0 ≤ C)
    (hBound : ∀ s t : ℝ, 0 < s → 0 < t → ‖K (s, t)‖ ≤ C / (s + t)) :
    ‖carlemanDominatedKernelCLM hK hC hBound‖ ≤ C * Real.pi :=
  norm_boundedContourKernelCLM_le _ _ _

end WP.Analysis.PainleveCauchyActual
