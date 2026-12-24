import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

namespace WP.Analysis.WeakElliptic
open TemperedDistribution

private theorem ae_eq_of_tempered_tests {u v : ℂ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℂ, ℂ), (∫ z, φ z • u z) = ∫ z, φ z • v z) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro φ hs hcs
  let G : ℂ → ℂ := fun z => (φ z : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hs
  have hGc : HasCompactSupport G :=
    hcs.comp_left (g := Complex.ofReal) (Complex.ofReal_zero)
  let F : 𝓢(ℂ, ℂ) := hGc.toSchwartzMap hG
  change (∫ z, (φ z) • u z) = ∫ z, (φ z) • v z
  have hF := h F
  change (∫ z, G z * u z) = ∫ z, G z * v z at hF
  simpa only [G, Complex.real_smul, smul_eq_mul] using hF

private theorem square_weight_memL2 :
    MemLp (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-1 : ℝ)) 2 volume := by
  let w (z : ℂ) := (1 + ‖z‖ ^ 2) ^ (-1 : ℝ)
  have hw : Continuous w := by
    have hg : w.HasTemperateGrowth := by dsimp only [w]; fun_prop
    exact hg.1.continuous
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ))
      (by norm_num [Complex.finrank_real_complex] : (Module.finrank ℝ ℂ : ℝ) < 2 * 2)
    rwa [show (-(2 * 2) / 2 : ℝ) = -2 by norm_num] at h
  apply hi.congr
  apply ae_of_all
  intro z
  change (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) = ‖(1 + ‖z‖ ^ 2) ^ (-1 : ℝ)‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem fourier_weight_integrable {u : 𝓢'(ℂ, ℂ)}
    {w₀ : Lp ℂ 2 (volume : Measure ℂ)}
    (hw₀ : 𝓕 u = (w₀ : 𝓢'(ℂ, ℂ)))
    (k : ℕ) (h : MemSobolev ((2*k+2 : ℕ) : ℝ) 2 u) :
    Integrable (fun z : ℂ => ‖z‖ ^ k * ‖w₀ z‖) volume := by
  let c : ℂ → ℝ := fun z => 1 + ‖z‖ ^ 2
  let g : ℂ → ℂ := fun z => (c z ^ (-(k : ℝ) - 1) : ℝ)
  let G : ℂ → ℂ := fun z => (c z ^ ((k : ℝ) + 1) : ℝ)
  have hc (z : ℂ) : 1 ≤ c z := by
    dsimp [c]
    linarith [sq_nonneg ‖z‖]
  have hG : G.HasTemperateGrowth := by dsimp only [G, c]; fun_prop
  have hg : g.HasTemperateGrowth := by dsimp only [g, c]; fun_prop
  have hn : ((2 * k + 2 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 := by push_cast; ring
  obtain ⟨wₖ, hwₖ⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp h
  rw [hn] at hwₖ
  change smulLeftCLM ℂ G (𝓕 u) = (wₖ : 𝓢'(ℂ, ℂ)) at hwₖ
  have hBound (z : ℂ) : ‖g z‖ ≤ 1 := by
    rw [show g z = (c z ^ (-(k : ℝ) - 1) : ℝ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hc z]) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hc z) (by linarith)
  have hgTop : MemLp g ⊤ (volume : Measure ℂ) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable 1 (ae_of_all _ hBound)
  let w : Lp ℂ 2 (volume : Measure ℂ) := hgTop.toLp g • wₖ
  have hGg : G * g = (fun _ : ℂ => (1 : ℂ)) := by
    funext z
    simp only [G, g, Pi.mul_apply, ← Complex.ofReal_mul]
    rw [← Real.rpow_add (show 0 < c z by linarith [hc z]),
      show (k : ℝ) + 1 + (-(k : ℝ) - 1) = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  have hW : (w : 𝓢'(ℂ, ℂ)) = 𝓕 u := by
    rw [show (w : 𝓢'(ℂ, ℂ)) = smulLeftCLM ℂ g (wₖ : 𝓢'(ℂ, ℂ)) from
        Lp.toTemperedDistribution_smul_eq (r := 2) hg hgTop wₖ,
      ← hwₖ, smulLeftCLM_smulLeftCLM_apply hG hg, hGg, smulLeftCLM_const, one_smul]
  have hAe : (w₀ : ℂ → ℂ) =ᵐ[volume] (w : ℂ → ℂ) := by
    apply ae_eq_of_tempered_tests
      ((Lp.memLp w₀).locallyIntegrable (by norm_num)) ((Lp.memLp w).locallyIntegrable (by norm_num))
    intro φ
    have he := DFunLike.congr_fun (hw₀.symm.trans hW.symm) φ
    simpa only [Lp.toTemperedDistribution_apply] using he
  have hProduct : (w : ℂ → ℂ) =ᵐ[volume] (fun z => g z * wₖ z) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hgTop.toLp g) wₖ, hgTop.coeFn_toLp] with z hz hwz
    rw [show w z = (hgTop.toLp g • wₖ : Lp ℂ 2 volume) z from rfl, hz]
    change (hgTop.toLp g) z • wₖ z = g z * wₖ z
    rw [hwz, smul_eq_mul]
  have hDom := square_weight_memL2.integrable_mul ((Lp.memLp wₖ).norm)
  refine hDom.mono' ((continuous_norm.pow k).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable w₀).norm) ?_
  filter_upwards [hAe.trans hProduct] with z hz
  change ‖‖z‖ ^ k * ‖w₀ z‖‖ ≤ c z ^ (-1 : ℝ) * ‖wₖ z‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hz, norm_mul,
    show g z = (c z ^ (-(k : ℝ) - 1) : ℝ) from rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hc z]) _)]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hx : ‖z‖ ≤ c z := by dsimp [c]; nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  calc
    ‖z‖ ^ k * c z ^ (-(k : ℝ) - 1) ≤ c z ^ k * c z ^ (-(k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith [hc z]),
        show (k : ℝ) + (-(k : ℝ) - 1) = -1 by ring]

private theorem inverse_fourier_represents_of_integrable
    {f w : Lp ℂ 2 (volume : Measure ℂ)}
    (hw : 𝓕 (f : 𝓢'(ℂ, ℂ)) = (w : 𝓢'(ℂ, ℂ)))
    (hInt : Integrable (w : ℂ → ℂ) volume) (hC : Continuous (𝓕⁻ (w : ℂ → ℂ))) :
    𝓕⁻ (w : ℂ → ℂ) =ᵐ[volume] (f : ℂ → ℂ) := by
  apply ae_eq_of_tempered_tests hC.locallyIntegrable ((Lp.memLp f).locallyIntegrable (by norm_num))
  intro φ
  have he : 𝓕⁻ (w : 𝓢'(ℂ, ℂ)) = (f : 𝓢'(ℂ, ℂ)) := by
    rw [← hw, FourierTransform.fourierInv_fourier_eq]
  have hTest := DFunLike.congr_fun he φ
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hTest
  rw [← hTest]
  have hFourier := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ ℂ)) (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
    (f := (φ : ℂ → ℂ)) (g := (w : ℂ → ℂ))
    Real.continuous_fourierChar (continuous_inner.neg) φ.integrable hInt
  have hFlip : (-(innerₗ ℂ)).flip = -(innerₗ ℂ) := by
    ext x y
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply]
    rw [real_inner_comm]
  rw [hFlip] at hFourier
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simpa only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
    using hFourier.symm


/-- An actual planar L² function with two weak Sobolev derivatives has a
continuous representative of the same function class. -/
theorem continuous_representative_of_sobolev_two {f : Lp ℂ 2 (volume : Measure ℂ)}
    (h : MemSobolev 2 2 (f : 𝓢'(ℂ, ℂ))) :
    ∃ u : ℂ → ℂ, Continuous u ∧ u =ᵐ[volume] (f : ℂ → ℂ) := by
  let w : Lp ℂ 2 (volume : Measure ℂ) := 𝓕 f
  have hw : 𝓕 (f : 𝓢'(ℂ, ℂ)) = (w : 𝓢'(ℂ, ℂ)) := Lp.fourier_toTemperedDistribution_eq f
  have hNorm : Integrable (fun z : ℂ => ‖w z‖) volume := by
    simpa only [pow_zero,one_mul] using fourier_weight_integrable hw 0 (by simpa using h)
  have hInt : Integrable (w : ℂ → ℂ) volume :=
    (integrable_norm_iff (Lp.aestronglyMeasurable w)).mp hNorm
  have hF : Continuous (𝓕 (w : ℂ → ℂ)) := by
    change Continuous (VectorFourier.fourierIntegral _ (volume : Measure ℂ) (innerₗ ℂ) (w : ℂ → ℂ))
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hInt
  have hC : Continuous (𝓕⁻ (w : ℂ → ℂ)) := by
    rw [show 𝓕⁻ (w : ℂ → ℂ) = (𝓕 (w : ℂ → ℂ)) ∘ (fun z : ℂ => -z) from
      funext (Real.fourierInv_eq_fourier_neg (w : ℂ → ℂ))]
    exact hF.comp continuous_neg
  exact ⟨_,hC,inverse_fourier_represents_of_integrable hw hInt hC⟩

/-- A planar L² function whose distribution belongs to every integer Sobolev
space has one smooth representative of the same L² class. -/
theorem smooth_representative_of_all_sobolev {f : Lp ℂ 2 (volume : Measure ℂ)}
    (h : ∀ n : ℕ, MemSobolev (n : ℝ) 2 (f : 𝓢'(ℂ, ℂ))) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ u =ᵐ[volume] (f : ℂ → ℂ) := by
  let w : Lp ℂ 2 (volume : Measure ℂ) := 𝓕 f
  have hw : 𝓕 (f : 𝓢'(ℂ, ℂ)) = (w : 𝓢'(ℂ, ℂ)) :=
    Lp.fourier_toTemperedDistribution_eq f
  have hM (n : ℕ) : Integrable (fun z : ℂ => ‖z‖ ^ n * ‖w z‖) volume :=
    fourier_weight_integrable hw n (h (2*n+2))
  have hWNorm : Integrable (fun z => ‖w z‖) volume := by
    simpa only [pow_zero, one_mul] using hM 0
  have hInt : Integrable (w : ℂ → ℂ) volume :=
    (integrable_norm_iff (Lp.aestronglyMeasurable w)).mp hWNorm
  let u : ℂ → ℂ := 𝓕⁻ (w : ℂ → ℂ)
  have hSmooth : ContDiff ℝ ∞ u := by
    have hFourier := Real.contDiff_fourier (N := (⊤ : ℕ∞)) (f := (w : ℂ → ℂ))
      (fun n _ => hM n)
    have hNeg := hFourier.comp (contDiff_id.neg (𝕜 := ℝ))
    have hu : u = (fun z => 𝓕 (w : ℂ → ℂ) (-z)) :=
      funext (Real.fourierInv_eq_fourier_neg (w : ℂ → ℂ))
    rw [hu]
    exact hNeg
  exact ⟨u,hSmooth,inverse_fourier_represents_of_integrable hw hInt hSmooth.continuous⟩

end WP.Analysis.WeakElliptic
