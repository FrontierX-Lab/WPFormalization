import Papers.WP.Proof.Coefficients.V5TriangularUniform.ScaledKernel

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma scaled_kernel_integral (p : PMF ℕ) (h m : ℕ) (hσ : 0<fluctuationScale p h) :
    (∫ t : ℝ,scaledProbabilityKernel p h m t)=(fluctuationScale p h:ℂ)*
      ∫ θ : ℝ in (-Real.pi)..Real.pi,Complex.exp (-(Complex.I*θ*m))*(lawCharacteristic p θ)^h := by
  let σ : ℝ := fluctuationScale p h
  let F : ℝ→ℂ := fun θ => Complex.exp (-(Complex.I*θ*m))*(lawCharacteristic p θ)^h
  have hs : 0<σ := hσ
  have hset : {t : ℝ | |t/σ|≤Real.pi}=Icc (-Real.pi*σ) (Real.pi*σ) := by
    ext t
    simp only [mem_ofPred_eq,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le,neg_mul,mem_Icc]
  have he : scaledProbabilityKernel p h m={t : ℝ | |t/σ|≤Real.pi}.indicator (fun t : ℝ => F (t/σ)) := by
    funext t
    dsimp only [scaledProbabilityKernel,Set.indicator,F,mem_ofPred_eq,σ]
    split_ifs <;> simp [Complex.ofReal_div]
  rw [he,integral_indicator ((isClosed_le (by fun_prop) continuous_const).measurableSet),hset,
    integral_Icc_eq_integral_Ioc]
  have hle : -Real.pi*σ≤Real.pi*σ := by nlinarith [Real.pi_pos]
  rw [←intervalIntegral.integral_of_le hle,intervalIntegral.integral_comp_div F hs.ne',
    mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ hs.ne']
  rfl

lemma scaled_fourier_inversion (p : PMF ℕ) (h m : ℕ) (hσ : 0<fluctuationScale p h) :
    (fluctuationScale p h:ℂ)*(iidSumMass p h m:ℂ)=((2*Real.pi:ℝ):ℂ)⁻¹*
      ∫ t : ℝ,scaledProbabilityKernel p h m t := by
  rw [scaled_kernel_integral p h m hσ,iid_fourier_inversion]
  ring

end WP.V5.CoefficientsVolume.TriangularUniform
