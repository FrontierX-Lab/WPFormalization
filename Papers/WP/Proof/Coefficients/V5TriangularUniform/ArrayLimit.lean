import Papers.WP.Proof.Coefficients.V5TriangularUniform.PointwiseLimit
import Papers.WP.Proof.Coefficients.V5TriangularUniform.ScaledInversion
import Math.Analysis.GaussianFourier

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma array_scaled_integral_tendsto (ps : ℕ→PMF ℕ) (hs ms : ℕ→ℕ) (zs : ℕ→ℝ) (c C : ℝ)
    (hc : 0<c) (hC : 0<C) (hh : ∀ j : ℕ,1≤hs j)
    (hsource : ∀ j : ℕ,TriangularHypotheses (ps j) (zs j) c C)
    (hcenter : ∀ j : ℕ,|(ms j:ℝ)-(hs j:ℝ)*lawMean (ps j)|≤1)
    (hscale : Tendsto (fun j : ℕ => (hs j:ℝ)*zs j) atTop atTop) :
    Tendsto (fun j : ℕ => ∫ t : ℝ,scaledProbabilityKernel (ps j) (hs j) (ms j) t) atTop
      (𝓝 (∫ t : ℝ,Complex.exp (-(t:ℂ)^2/2))) := by
  have hβ : 0<2*c/(Real.pi^2*C) := by positivity
  exact tendsto_integral_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(2*c/(Real.pi^2*C))*t^2))
    (fun j => (scaledProbabilityKernel_measurable (ps j) (hs j) (ms j)).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq hβ)
    (fun j => ae_of_all _ (fun t => scaledProbabilityKernel_gaussian_bound (ps j) (hs j) (ms j)
      (zs j) c C (hh j) hc hC (hsource j) t))
    (ae_of_all _ (array_scaled_kernel_tendsto ps hs ms zs c C hc hC hh hsource hcenter hscale))

lemma standard_gaussian_normalized_integral :
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,Complex.exp (-(t:ℂ)^2/2))=
      ((1/Real.sqrt (2*Real.pi):ℝ):ℂ) := by
  have hh := Analysis.gaussian_fourier_normalized 1 0 (by norm_num : (0:ℝ)<1)
  have hf : (fun t : ℝ => Complex.exp (-(0:ℂ)*(t:ℂ)*Complex.I)*
      Complex.exp (-(1:ℂ)/2*(t:ℂ)^2)) =
      (fun t : ℝ => Complex.exp (-(t:ℂ)^2/2)) := by
    funext t
    simp only [neg_zero,zero_mul,Complex.exp_zero,one_mul]
    congr 1
    ring
  simp only [Complex.ofReal_zero,Complex.ofReal_one] at hh
  rw [hf] at hh
  simpa only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one] using hh

lemma array_local_limit (ps : ℕ→PMF ℕ) (hs ms : ℕ→ℕ) (zs : ℕ→ℝ) (c C : ℝ)
    (hc : 0<c) (hC : 0<C) (hh : ∀ j : ℕ,1≤hs j)
    (hsource : ∀ j : ℕ,TriangularHypotheses (ps j) (zs j) c C)
    (hcenter : ∀ j : ℕ,|(ms j:ℝ)-(hs j:ℝ)*lawMean (ps j)|≤1)
    (hscale : Tendsto (fun j : ℕ => (hs j:ℝ)*zs j) atTop atTop) :
    Tendsto (fun j : ℕ => Real.sqrt (2*Real.pi*(hs j:ℝ)*lawVariance (ps j))*
      iidSumMass (ps j) (hs j) (ms j)) atTop (𝓝 (1:ℝ)) := by
  have hi := array_scaled_integral_tendsto ps hs ms zs c C hc hC hh hsource hcenter hscale
  have hcplx := hi.const_mul (((2*Real.pi:ℝ):ℂ)⁻¹)
  rw [standard_gaussian_normalized_integral] at hcplx
  have hmass : Tendsto (fun j : ℕ => (fluctuationScale (ps j) (hs j):ℂ)*(iidSumMass (ps j) (hs j) (ms j):ℂ))
      atTop (𝓝 ((1/Real.sqrt (2*Real.pi):ℝ):ℂ)) := by
    apply hcplx.congr'
    exact Eventually.of_forall (fun j => (scaled_fourier_inversion (ps j) (hs j) (ms j)
      (fluctuationScale_pos (ps j) (hs j) (zs j) c C (hh j) hc (hsource j))).symm)
  have hre : Tendsto (fun j : ℕ => fluctuationScale (ps j) (hs j)*iidSumMass (ps j) (hs j) (ms j))
      atTop (𝓝 (1/Real.sqrt (2*Real.pi))) := by
    simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
      Complex.continuous_re.continuousAt.tendsto.comp hmass
  have hlim := hre.const_mul (Real.sqrt (2*Real.pi))
  have hn : Real.sqrt (2*Real.pi)*(1/Real.sqrt (2*Real.pi))=1 := by
    have hp : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  rw [hn] at hlim
  apply hlim.congr'
  exact Eventually.of_forall (fun j => by
    have he : Real.sqrt (2*Real.pi*(hs j:ℝ)*lawVariance (ps j))=
        Real.sqrt (2*Real.pi)*fluctuationScale (ps j) (hs j) := by
      rw [mul_assoc,Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
      rfl
    dsimp only
    rw [he]
    ring)

end WP.V5.CoefficientsVolume.TriangularUniform
