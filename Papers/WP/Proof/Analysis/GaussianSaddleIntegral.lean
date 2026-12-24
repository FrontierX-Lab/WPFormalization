import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian saddle convergence for a continuous complex phase on a finite interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace WP.Analysis

/-- A continuous circle amplitude with a single nondegenerate saddle converges
to the Gaussian integral after scaling the angle by the square root of the power. -/
theorem gaussian_saddle_integral {q a : ℝ → ℂ} {B β v : ℝ}
    (hq : Continuous q) (ha : Continuous a) (hβ : 0 < β) (_hv : 0 < v)
    (hB : 0 ≤ B) (hAmp : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖a t‖ ≤ B)
    (hDom : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖q t‖ ≤ Real.exp (-β * t ^ 2))
    (R : ℝ → ℂ) (hR : ContinuousAt R 0) (hR0 : R 0 = -(v : ℂ) / 2)
    (hExp : ∀ᶠ t : ℝ in 𝓝 0, q t = Complex.exp ((t : ℂ) ^ 2 * R t)) :
    Tendsto
      (fun n : ℕ => (Real.sqrt (n.succ : ℝ) : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ)
      atTop (𝓝 (a 0 * (Real.sqrt (2 * Real.pi / v) : ℂ))) := by
  let s (n : ℕ) : ℝ := Real.sqrt (n.succ : ℝ)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (by exact_mod_cast n.succ_pos)
  have hs2 (n : ℕ) : (s n) ^ 2 = (n.succ : ℝ) := Real.sq_sqrt (by positivity)
  have hsInf : Tendsto s atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  let domain (n : ℕ) := Icc (-(Real.pi * s n)) (Real.pi * s n)
  let scaled (n : ℕ) : ℝ → ℂ :=
    (domain n).indicator (fun t => a (t / s n) * q (t / s n) ^ n.succ)
  have hscaled (n : ℕ) : AEStronglyMeasurable (scaled n) volume :=
    (show Continuous (fun t : ℝ => a (t / s n) * q (t / s n) ^ n.succ) by
      fun_prop).aestronglyMeasurable.indicator measurableSet_Icc
  have hIntBound (n : ℕ) (t : ℝ) : ‖scaled n t‖ ≤ B * Real.exp (-β * t ^ 2) := by
    by_cases ht : t ∈ domain n
    · have hbase : t / s n ∈ Icc (-Real.pi) Real.pi := by
        refine ⟨(le_div_iff₀ (hs n)).2 ?_, (div_le_iff₀ (hs n)).2 ht.2⟩
        simpa only [neg_mul] using ht.1
      have hScale : (n.succ : ℝ) * (t / s n) ^ 2 = t ^ 2 := by
        rw [div_pow, ← hs2]
        field_simp [ne_of_gt (hs n)]
      simp only [scaled, indicator_of_mem ht, norm_mul, norm_pow]
      calc
        _ ≤ B * (Real.exp (-β * (t / s n) ^ 2)) ^ n.succ :=
          mul_le_mul (hAmp _ hbase) (pow_le_pow_left₀ (norm_nonneg _) (hDom _ hbase) _)
            (pow_nonneg (norm_nonneg _) _) hB
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 2
          linear_combination -β * hScale
    · simp only [scaled, indicator_of_notMem ht, norm_zero]
      positivity
  have hpoint (t : ℝ) :
      Tendsto (fun n => scaled n t) atTop
        (𝓝 (a 0 * Complex.exp ((t : ℂ) ^ 2 * R 0))) := by
    have hv0 : Tendsto (fun n => t / s n) atTop (𝓝 0) := hsInf.const_div_atTop t
    have hmem : ∀ᶠ n in atTop, t ∈ domain n := by
      have hπs : Tendsto (fun n => Real.pi * s n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop Real.pi_pos hsInf
      filter_upwards [hπs.eventually (eventually_ge_atTop |t|)] with n hn
      exact abs_le.mp hn
    have hC (n : ℕ) : (n.succ : ℂ) * ((t / s n : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
      have hScale : (n.succ : ℝ) * (t / s n) ^ 2 = t ^ 2 := by
        rw [div_pow, ← hs2]
        field_simp [ne_of_gt (hs n)]
      exact_mod_cast hScale
    have hlim :
        Tendsto (fun n => a (t / s n) * Complex.exp ((t : ℂ) ^ 2 * R (t / s n)))
          atTop (𝓝 (a 0 * Complex.exp ((t : ℂ) ^ 2 * R 0))) :=
      (ha.continuousAt.tendsto.comp hv0).mul
        (Complex.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hR.tendsto.comp hv0)))
    apply hlim.congr'
    filter_upwards [hmem, hv0.eventually hExp] with n hn he
    simp only [scaled, indicator_of_mem hn, he]
    rw [← Complex.exp_nat_mul]
    congr 2
    rw [← mul_assoc, hC]
  have hLim := tendsto_integral_of_dominated_convergence
    (fun t => B * Real.exp (-β * t ^ 2)) hscaled
    ((integrable_exp_neg_mul_sq hβ).const_mul B)
    (fun n => ae_of_all _ (hIntBound n)) (ae_of_all _ hpoint)
  have hscaleIntegral (n : ℕ) :
      (∫ t : ℝ, scaled n t) = (s n : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ := by
    have hle : -(Real.pi * s n) ≤ Real.pi * s n := by
      linarith [mul_pos Real.pi_pos (hs n)]
    change (∫ t : ℝ, (domain n).indicator (fun t => a (t / s n) * q (t / s n) ^ n.succ) t) = _
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    have hright : Real.pi * s n / s n = Real.pi :=
      mul_div_cancel_right₀ _ (ne_of_gt (hs n))
    simpa only [hright, neg_div, Complex.real_smul] using
      intervalIntegral.integral_comp_div (fun t => a t * q t ^ n.succ)
        (ne_of_gt (hs n)) (a := -(Real.pi * s n)) (b := Real.pi * s n)
  rw [show (fun n : ℕ => (Real.sqrt (n.succ : ℝ) : ℂ) *
      ∫ t in (-Real.pi)..Real.pi, a t * q t ^ n.succ) =
      (fun n => ∫ t : ℝ, scaled n t) from funext (fun n => (hscaleIntegral n).symm)]
  have hGaussian (t : ℝ) :
      Complex.exp ((t : ℂ) ^ 2 * R 0) = (Real.exp (-(v / 2) * t ^ 2) : ℂ) := by
    rw [hR0, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  have hValue : (∫ t : ℝ, a 0 * Complex.exp ((t : ℂ) ^ 2 * R 0)) =
      a 0 * (Real.sqrt (2 * Real.pi / v) : ℂ) := by
    simp_rw [hGaussian]
    rw [integral_const_mul, integral_complex_ofReal, integral_gaussian]
    congr 2
    ring
  exact hValue ▸ hLim

end WP.Analysis
