import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelHyperbolicInnerIntegral
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Equation (5.15) for the actual radial kernel in (5.14). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral.DetectorProof
open Set Filter MeasureTheory
open scoped _root_.Topology

private def abelProduct (u ρ t : ℝ) : ℝ := Real.sinh ρ *
  (Real.sqrt (Real.cosh ρ-Real.cosh u) * Real.sqrt (Real.cosh t-Real.cosh ρ))⁻¹

private theorem abelProduct_nonneg {u ρ t : ℝ} (hu : 0 ≤ u) (hρ : u < ρ) :
    0 ≤ abelProduct u ρ t := by
  unfold abelProduct
  exact mul_nonneg (Real.sinh_nonneg_iff.mpr (hu.trans hρ.le)) (by positivity)

private theorem forward_abel_kernel_and_integrable (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (u : ℝ) (hu : 0 ≤ u) :
    (Real.sqrt 2 * (∫ ρ in Ioi u, radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) = f u) ∧
      IntegrableOn (fun ρ => radialKernel f ρ * Real.sinh ρ /
        Real.sqrt (Real.cosh ρ-Real.cosh u)) (Ioi u) ∧
      (∫ ρ in Ioi u, ‖radialKernel f ρ * Real.sinh ρ /
        Real.sqrt (Real.cosh ρ-Real.cosh u)‖) ≤ (Real.sqrt 2)⁻¹ * ∫ t : ℝ, ‖deriv f t‖ := by
  let ν : Measure ℝ := volume.restrict (Ioi u)
  let G := fun p : ℝ × ℝ => deriv f p.2 * abelProduct u p.1 p.2
  let F := {p : ℝ × ℝ | p.1 < p.2}.indicator G
  have hDF : Continuous (deriv f) := hSmooth.continuous_deriv (by simp)
  have hD : Integrable (deriv f) := hDF.integrable_of_hasCompactSupport hSupport.deriv
  have hFMeas : Measurable F := by
    have hG : Measurable G := by
      unfold G abelProduct
      fun_prop
    exact hG.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hR (t : ℝ) : (fun ρ => F (ρ,t)) = (Iio t).indicator (fun ρ => deriv f t * abelProduct u ρ t) := by
    funext ρ
    by_cases h : ρ<t <;> simp [F,G,h]
  have hSet (t : ℝ) : ν.restrict (Iio t) = volume.restrict (Ioo u t) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext x
    simp [and_comm]
  have hRow (t : ℝ) (ht : u<t) :
      Integrable (fun ρ => F (ρ,t)) ν ∧
      (∫ ρ, F (ρ,t) ∂ν) = deriv f t * Real.pi ∧
      (∫ ρ, ‖F (ρ,t)‖ ∂ν) = |deriv f t| * Real.pi := by
    have hI := integral_cosh_abel_inner u t hu ht
    change (∫ ρ in Ioo u t, abelProduct u ρ t) = Real.pi ∧
      IntegrableOn (fun ρ => abelProduct u ρ t) (Ioo u t) at hI
    refine ⟨?_,?_,?_⟩
    · rw [hR,integrable_indicator_iff measurableSet_Iio]
      change Integrable _ (ν.restrict (Iio t))
      rw [hSet]
      exact hI.2.const_mul _
    · rw [hR,integral_indicator measurableSet_Iio,hSet,integral_const_mul,hI.1]
    · have he : (fun ρ => ‖F (ρ,t)‖) = (Iio t).indicator
          (fun ρ => ‖deriv f t * abelProduct u ρ t‖) := by
        funext ρ
        change ‖F (ρ,t)‖ = (Iio t).indicator (fun x => ‖deriv f t * abelProduct u x t‖) ρ
        rw [show F (ρ,t) = _ from congrFun (hR t) ρ]
        by_cases h : ρ<t <;> simp [h]
      rw [he,integral_indicator measurableSet_Iio,hSet]
      calc
        _ = ∫ ρ in Ioo u t, |deriv f t| * abelProduct u ρ t := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro ρ hρ
          change ‖deriv f t * abelProduct u ρ t‖ = |deriv f t| * abelProduct u ρ t
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (abelProduct_nonneg hu hρ.1)]
        _ = _ := by rw [integral_const_mul,hI.1]
  have hAE : ∀ᵐ t ∂ν, t ∈ Ioi u := ae_restrict_mem measurableSet_Ioi
  have hIntF : Integrable F (ν.prod ν) := by
    apply (integrable_prod_iff' hFMeas.aestronglyMeasurable).mpr
    refine ⟨hAE.mono (fun t ht => (hRow t ht).1), ?_⟩
    exact (hD.norm.restrict.mul_const Real.pi).congr
      (hAE.mono fun t ht => by
        change ‖deriv f t‖ * Real.pi = ∫ ρ, ‖F (ρ,t)‖ ∂ν
        rw [(hRow t ht).2.2,Real.norm_eq_abs])
  have hOuter (ρ : ℝ) (hρ : u<ρ) :
      (∫ t, F (ρ,t) ∂ν) = (Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh u)) *
        (∫ t in Ioi ρ, deriv f t / Real.sqrt (Real.cosh t-Real.cosh ρ)) := by
    have he : (fun t => F (ρ,t)) = (Ioi ρ).indicator (fun t => G (ρ,t)) := by
      funext t
      by_cases h : ρ<t <;> simp [F,h]
    rw [he,integral_indicator measurableSet_Ioi]
    have hm : ν.restrict (Ioi ρ) = volume.restrict (Ioi ρ) := by
      rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr]
      exact fun _ ht => hρ.trans ht
    rw [hm,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change deriv f t * abelProduct u ρ t = _
    unfold abelProduct
    rw [mul_inv_rev]
    simp only [div_eq_mul_inv]
    ring
  have hFTC : (∫ t in Ioi u, deriv f t) = -f u :=
    HasCompactSupport.integral_Ioi_deriv_eq (hSmooth.of_le (by simp)) hSupport u
  let c : ℝ := -(1/(Real.sqrt 2*Real.pi))
  have hKernelFun (ρ : ℝ) (hρ : u < ρ) : radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u) = c * ∫ t, F (ρ,t) ∂ν := by
    change c * (∫ t in Ioi ρ, deriv f t / Real.sqrt (Real.cosh t-Real.cosh ρ)) *
      Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh u) = c * ∫ t, F (ρ,t) ∂ν
    rw [hOuter ρ hρ]
    ring
  have hKernel : (∫ ρ in Ioi u, radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) = c * ∫ ρ, ∫ t, F (ρ,t) ∂ν ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hAE.mono fun ρ hρ => hKernelFun ρ hρ)
  have hIK : IntegrableOn (fun ρ => radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) (Ioi u) :=
    (hIntF.integral_prod_left.const_mul c).congr (hAE.mono fun ρ hρ => (hKernelFun ρ hρ).symm)
  have hSwap : (∫ ρ, ∫ t, F (ρ,t) ∂ν ∂ν) = (∫ t, ∫ ρ, F (ρ,t) ∂ν ∂ν) :=
    (integral_prod _ hIntF).symm.trans (integral_prod_symm _ hIntF)
  have hVal : (∫ t, ∫ ρ, F (ρ,t) ∂ν ∂ν) = -f u * Real.pi := by
    calc
      _ = ∫ t, deriv f t * Real.pi ∂ν := integral_congr_ae (hAE.mono fun t ht => (hRow t ht).2.1)
      _ = _ := by rw [integral_mul_const]; exact congrArg (· * Real.pi) hFTC
  refine ⟨?_,hIK,?_⟩
  · rw [hKernel,hSwap,hVal]
    dsimp [c]
    field_simp [Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))]
  · let w := fun ρ => radialKernel f ρ * Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh u)
    have hNorm (ρ : ℝ) (hρ : u < ρ) : ‖w ρ‖ ≤ |c| *(∫ t, ‖F (ρ,t)‖ ∂ν) := by
      change ‖radialKernel f ρ * Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh u)‖ ≤ _
      rw [hKernelFun ρ hρ,norm_mul,Real.norm_eq_abs c]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg c)
    have hInner := (hIntF.norm.integral_prod_left.const_mul |c|)
    have hSwapNorm : (∫ ρ, ∫ t, ‖F (ρ,t)‖ ∂ν ∂ν) = (∫ t, ∫ ρ, ‖F (ρ,t)‖ ∂ν ∂ν) :=
      (integral_prod _ hIntF.norm).symm.trans (integral_prod_symm _ hIntF.norm)
    have hRowNorm : (∫ t, ∫ ρ, ‖F (ρ,t)‖ ∂ν ∂ν) = (∫ t, ‖deriv f t‖ ∂ν)*Real.pi := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hAE] with t ht
      change (∫ ρ, ‖F (ρ,t)‖ ∂ν) = ‖deriv f t‖ * Real.pi
      rw [(hRow t ht).2.2,Real.norm_eq_abs]
    have hC : |c| *Real.pi = (Real.sqrt 2)⁻¹ := by
      dsimp [c]
      rw [abs_neg,abs_of_pos (by positivity : 0 < 1/(Real.sqrt 2*Real.pi))]
      field_simp [Real.pi_ne_zero]
    change (∫ ρ, ‖w ρ‖ ∂ν) ≤ _
    calc
      _ ≤ ∫ ρ, |c| *(∫ t, ‖F (ρ,t)‖ ∂ν) ∂ν :=
        integral_mono_ae hIK.norm hInner (hAE.mono hNorm)
      _ = (Real.sqrt 2)⁻¹*(∫ t, ‖deriv f t‖ ∂ν) := by
        rw [integral_const_mul,hSwapNorm,hRowNorm,← hC]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hD.norm (ae_of_all _ fun _ => norm_nonneg _)) (by positivity)

/-- The original inverse Abel kernel has the forward Abel transform used
by the width-one pretrace formula, with the original Lebesgue measures. -/
theorem forward_abel_of_radialKernel (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (u : ℝ) (hu : 0 ≤ u) :
    Real.sqrt 2 * (∫ ρ in Ioi u, radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) = f u :=
  (forward_abel_kernel_and_integrable f hSmooth hSupport u hu).1

/-- The forward Abel integral of the actual kernel is absolutely integrable,
including at the zero endpoint. -/
theorem integrable_forward_abel_radialKernel (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (u : ℝ) (hu : 0 ≤ u) :
    IntegrableOn (fun ρ => radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) (Ioi u) :=
  (forward_abel_kernel_and_integrable f hSmooth hSupport u hu).2.1

/-- An absolute bound on the original forward integral, uniform in the
nonnegative lower radius. -/
theorem forward_abel_radial_norm_bound (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (u : ℝ) (hu : 0 ≤ u) :
    (∫ ρ in Ioi u, ‖radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)‖) ≤ (Real.sqrt 2)⁻¹ * ∫ t : ℝ, ‖deriv f t‖ :=
  (forward_abel_kernel_and_integrable f hSmooth hSupport u hu).2.2

/-- The original form of Huang (5.15) at every real Fourier coordinate. -/
theorem forward_abel_of_even_radialKernel (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) (u : ℝ) :
    Real.sqrt 2 * (∫ ρ in Ioi |u|, radialKernel f ρ * Real.sinh ρ /
      Real.sqrt (Real.cosh ρ-Real.cosh u)) = f u := by
  have hValue : f |u| = f u := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,hEven u]
  simpa only [Real.cosh_abs,hValue] using
    forward_abel_of_radialKernel f hSmooth hSupport |u| (abs_nonneg _)

end WP.V5.AmbientSpectral
