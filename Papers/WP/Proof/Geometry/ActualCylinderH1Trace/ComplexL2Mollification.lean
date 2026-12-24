import Papers.WP.Proof.Spectral.NormalWeakH1.PlaneMollification
import Papers.WP.Proof.Geometry.ActualFermiNeumann.WeakCoordinateChangeAnalysis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! One real kernel approximates all real and imaginary components in the product plane. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.V5.Spectral.NormalWeakH1

private theorem kernelSmooth_realComponent {k : CoordinatePlane → ℝ} {f : CoordinatePlane → ℂ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (hf : MemLp f 2 volume)
    (A : ℂ →L[ℝ] ℝ) (p : CoordinatePlane) :
    A (kernelSmooth k f p) = realPlaneMollify k (A ∘ f) p := by
  have : (volume : Measure CoordinatePlane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hI := hkc.convolutionExists_left (L := scalarKernel) hk
    (hf.locallyIntegrable (by norm_num)) p
  change Integrable (fun t => k t • f (p - t)) volume at hI
  change A (∫ t, k t • f (p - t)) = ∫ t, k t • A (f (p - t))
  rw [← A.integral_comp_comm hI]
  simp only [map_smul]

theorem exists_complexKernelSmooth_sq_approximation {ι : Type*} [Finite ι]
    (f : ι → CoordinatePlane → ℂ) (hf : ∀ i, MemLp (f i) 2 volume)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ k : CoordinatePlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      tsupport k ⊆ Metric.ball 0 ρ ∧
      ∀ i, MemLp (kernelSmooth k (f i)) 2 volume ∧
        (∫ p, ‖kernelSmooth k (f i) p - f i p‖ ^ 2) < ε := by
  let F (i : ι × Bool) : CoordinatePlane → ℝ :=
    if i.2 then fun p => (f i.1 p).im else fun p => (f i.1 p).re
  have hRe (i : ι) : MemLp (fun p => (f i p).re) 2 volume := by
    apply (hf i).of_le (Complex.continuous_re.comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
    exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (f i p)
  have hIm (i : ι) : MemLp (fun p => (f i p).im) 2 volume := by
    apply (hf i).of_le (Complex.continuous_im.comp_aestronglyMeasurable (hf i).aestronglyMeasurable)
    exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using Complex.abs_im_le_norm (f i p)
  have hF : ∀ i, MemLp (F i) 2 volume := by
    rintro ⟨i, _ | _⟩
    · exact hRe i
    · exact hIm i
  obtain ⟨k, hk, hkc, hSupp, hApprox⟩ := exists_realPlaneMollify_sq_approximation F hF (half_pos hε) hρ
  refine ⟨k, hk, hkc, hSupp, fun i => ?_⟩
  let u := kernelSmooth k (f i)
  have huRe : (fun p => (u p).re) = realPlaneMollify k (F (i, false)) :=
    funext (kernelSmooth_realComponent hk.continuous hkc (hf i) Complex.reCLM)
  have huIm : (fun p => (u p).im) = realPlaneMollify k (F (i, true)) :=
    funext (kernelSmooth_realComponent hk.continuous hkc (hf i) Complex.imCLM)
  have hLpRe : MemLp (fun p => (u p).re) 2 volume := by
    rw [huRe]
    exact (hApprox (i, false)).1
  have hLpIm : MemLp (fun p => (u p).im) 2 volume := by
    rw [huIm]
    exact (hApprox (i, true)).1
  have hu : MemLp u 2 volume := by
    have hx : MemLp (fun p => ((u p).re : ℂ)) 2 volume := by
      apply hLpRe.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hLpRe.aestronglyMeasurable)
      exact ae_of_all _ fun p => by rw [Complex.norm_real]
    have hy : MemLp (fun p => ((u p).im : ℂ)) 2 volume := by
      apply hLpIm.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hLpIm.aestronglyMeasurable)
      exact ae_of_all _ fun p => by rw [Complex.norm_real]
    have hEq : (fun p => ((u p).re : ℂ)) + (fun p => ((u p).im : ℂ)) * (fun _ => Complex.I) = u :=
      funext fun p => Complex.re_add_im (u p)
    rw [← hEq]
    exact hx.add (hy.mul_const Complex.I)
  refine ⟨hu, ?_⟩
  have hx : Integrable (fun p : CoordinatePlane => ((u p).re - (f i p).re) ^ 2) volume :=
    (hLpRe.sub (hRe i)).integrable_sq
  have hy : Integrable (fun p : CoordinatePlane => ((u p).im - (f i p).im) ^ 2) volume :=
    (hLpIm.sub (hIm i)).integrable_sq
  have hPoint (p : CoordinatePlane) :
      ‖u p - f i p‖ ^ 2 = (((u p).re - (f i p).re)^2) + (((u p).im - (f i p).im)^2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  change (∫ p, ‖u p - f i p‖ ^ 2) < ε
  simp_rw [hPoint]
  rw [integral_add hx hy]
  have ha := (hApprox (i, false)).2
  have hb := (hApprox (i, true)).2
  rw [← huRe] at ha
  rw [← huIm] at hb
  change (∫ p, ((u p).re - (f i p).re)^2) < ε / 2 at ha
  change (∫ p, ((u p).im - (f i p).im)^2) < ε / 2 at hb
  linarith only [ha, hb]

end WP.V5.Stage1.FermiCollar
