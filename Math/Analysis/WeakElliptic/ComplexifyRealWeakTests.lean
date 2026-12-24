import Math.Analysis.WeakElliptic.WeakLocallyL2Regularity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

namespace WP.Analysis.WeakElliptic

private theorem contDiff_laplacian_continuous {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hD : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by simp)
  have hEval (v : Fin 2 → ℂ) : Continuous (fun z => iteratedFDeriv ℝ 2 f z v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℂ v).continuous.comp hD
  exact (hEval ![1, 1]).add (hEval ![Complex.I, Complex.I])

private theorem tsupport_laplacian_subset {f : ℂ → ℂ} : tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra h
  have he : f =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℂ)) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  apply hz
  simpa only [laplacian_const, Pi.zero_apply] using (laplacian_congr_nhds he).eq_of_nhds

private theorem integrable_locallyL2_test_mul {f g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : MemLp f 2 (volume.restrict K)) (hg : Continuous g) (hgS : tsupport g ⊆ K) :
    Integrable (fun z => g z * f z) volume := by
  have hLp := (memLp_indicator_iff_restrict hK.isClosed.measurableSet).2 hF
  have hG : MemLp g 2 (volume : Measure ℂ) :=
    hg.memLp_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport g) hgS)
  have hfg := hG.integrable_mul hLp
  apply hfg.congr
  apply ae_of_all
  intro x
  change g x * K.indicator f x = g x * f x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgS h))
    simp [h0]

/-- Tests with real and imaginary parts give the actual complex weak
identity from real tests, for a real locally L² eigenvector and potential. -/
theorem complex_weak_tests_of_real_weak_tests {U : Set ℂ} {f V : ℂ → ℝ}
    (hLocal : ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hU : IsOpen U) (hV : ContinuousOn V U)
    (hTest : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w, (Δ φ w) * f w) = ∫ w, φ w * V w * f w)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ w, (Δ φ w) * (f w : ℂ)) = ∫ w, φ w * (V w : ℂ) * (f w : ℂ) := by
  let K := tsupport φ
  have hLocalC : MemLp (fun w => (f w : ℂ)) 2 (volume.restrict K) := by
    have hf := hLocal K hφc hφU
    exact hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ (fun _ => by simp))
  have hLeft : Integrable (fun w => Δ φ w * (f w : ℂ)) volume :=
    integrable_locallyL2_test_mul hφc hLocalC (contDiff_laplacian_continuous hφ)
      (tsupport_laplacian_subset (f := φ))
  let q (w : ℂ) : ℂ := φ w * (V w : ℂ)
  have hQ : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ U
    · have hOn := hφ.continuous.continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hV)
      exact (hOn w hw).continuousAt (hU.mem_nhds hw)
    · have hZero : q =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h ↦ hw (hφU h))]
          with z hz
        change φ z * (V z : ℂ) = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact continuousAt_const.congr_of_eventuallyEq hZero
  have hRight : Integrable (fun w => φ w * (V w : ℂ) * (f w : ℂ)) volume :=
    integrable_locallyL2_test_mul hφc hLocalC hQ tsupport_mul_subset_left
  apply Complex.ext
  · change Complex.reCLM (∫ w, (Δ φ w) * (f w : ℂ)) =
      Complex.reCLM (∫ w, φ w * (V w : ℂ) * (f w : ℂ))
    rw [← Complex.reCLM.integral_comp_comm hLeft, ← Complex.reCLM.integral_comp_comm hRight]
    let φr : ℂ → ℝ := Complex.reCLM ∘ φ
    have hφr : ContDiff ℝ ∞ φr := Complex.reCLM.contDiff.comp hφ
    have hSupp : tsupport φr ⊆ tsupport φ := tsupport_comp_subset (map_zero Complex.reCLM) φ
    have hEqL : (fun w => ((Δ φ w) * (f w : ℂ)).re) = (fun w => Δ φr w * f w) := by
      funext w
      have hAt : ContDiffAt ℝ 2 φ w := hφ.contDiffAt.of_le (by simp)
      have hLaplacian : Δ φr w = (Δ φ w).re := hAt.laplacian_CLM_comp_left (l := Complex.reCLM)
      rw [hLaplacian]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hEqR : (fun w => (φ w * (V w : ℂ) * (f w : ℂ)).re) = (fun w => φr w * V w * f w) := by
      funext w
      simp only [φr, Function.comp_apply, Complex.reCLM_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    change (∫ w, ((Δ φ w) * (f w : ℂ)).re) = ∫ w, (φ w * (V w : ℂ) * (f w : ℂ)).re
    rw [hEqL, hEqR]
    exact hTest φr hφr (hφc.of_isClosed_subset (isClosed_tsupport φr) hSupp) (hSupp.trans hφU)
  · change Complex.imCLM (∫ w, (Δ φ w) * (f w : ℂ)) =
      Complex.imCLM (∫ w, φ w * (V w : ℂ) * (f w : ℂ))
    rw [← Complex.imCLM.integral_comp_comm hLeft, ← Complex.imCLM.integral_comp_comm hRight]
    let φi : ℂ → ℝ := Complex.imCLM ∘ φ
    have hφi : ContDiff ℝ ∞ φi := Complex.imCLM.contDiff.comp hφ
    have hSupp : tsupport φi ⊆ tsupport φ := tsupport_comp_subset (map_zero Complex.imCLM) φ
    have hEqL : (fun w => ((Δ φ w) * (f w : ℂ)).im) = (fun w => Δ φi w * f w) := by
      funext w
      have hAt : ContDiffAt ℝ 2 φ w := hφ.contDiffAt.of_le (by simp)
      have hLaplacian : Δ φi w = (Δ φ w).im := hAt.laplacian_CLM_comp_left (l := Complex.imCLM)
      rw [hLaplacian]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hEqR : (fun w => (φ w * (V w : ℂ) * (f w : ℂ)).im) = (fun w => φi w * V w * f w) := by
      funext w
      simp only [φi, Function.comp_apply, Complex.imCLM_apply, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    change (∫ w, ((Δ φ w) * (f w : ℂ)).im) = ∫ w, (φ w * (V w : ℂ) * (f w : ℂ)).im
    rw [hEqL, hEqR]
    exact hTest φi hφi (hφc.of_isClosed_subset (isClosed_tsupport φi) hSupp) (hSupp.trans hφU)

end WP.Analysis.WeakElliptic
