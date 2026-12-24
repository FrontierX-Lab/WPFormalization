import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelFluxProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The diagonal derivative's original Beta integral is exactly its
rescaled fixed-half-line flux integral. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

/-- The real radial derivative integrand at positive spectral
parameter and positive distance variable. -/
def freeKernelRealDerivativeProfile (s t x : ℝ) : ℝ :=
  x ^ (s - 1) * (1 - x) ^ (s - 1) * (4 * x + t) ^ (-s - 1)

private theorem free_kernel_flux_profile_scaled (s t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    t ^ 2 * freeKernelRealDerivativeProfile s t (t * u) =
      freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1) := by
  have hA : 0 ≤ 4 * u + 1 := by positivity
  have hCoeff : t ^ 2 * (t ^ (s - 1) * t ^ (-s - 1)) = 1 := by
    rw [← Real.rpow_add ht,show s - 1 + (-s - 1) = -2 by ring,Real.rpow_neg ht.le]
    norm_num [mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
  unfold freeKernelRealDerivativeProfile freeKernelFluxProfile
  rw [Real.mul_rpow ht.le hu,show 4 * (t * u) + t = t * (4 * u + 1) by ring,
    Real.mul_rpow ht.le hA]
  calc
    _ = (t ^ 2 * (t ^ (s - 1) * t ^ (-s - 1))) *
      (u ^ (s - 1) * (4 * u + 1) ^ (-s - 1) * (1 - t * u) ^ (s - 1)) := by ring
    _ = _ := by rw [hCoeff,one_mul]

/-- Exact scaling of the original diagonal Beta flux, with no
cutoff limit interchange in the change of variables. -/
theorem free_kernel_flux_scaling_identity (s t : ℝ) (ht : 0 < t) :
    t * (∫ x in Ioo (0 : ℝ) 1, freeKernelRealDerivativeProfile s t x) =
      ∫ u in Ioi (0 : ℝ), ({u : ℝ | t * u < 1}).indicator
        (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u := by
  let f := freeKernelRealDerivativeProfile s t
  let V := Ioo (0 : ℝ) (1 / t)
  let S : Set ℝ := {u | t * u < 1}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const).measurableSet
  have hV : S ∩ Ioi (0 : ℝ) = V := by
    ext u
    change (t * u < 1 ∧ 0 < u) ↔ (0 < u ∧ u < 1 / t)
    rw [and_comm,lt_div_iff₀ ht,mul_comm t]
  have hSub : t * (∫ u in V, f (t * u)) = ∫ x in Ioo (0 : ℝ) 1, f x := by
    have hd : (0 : ℝ) ≤ 1 / t := by positivity
    have h := intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 0) (b := 1 / t) t
    rw [mul_zero, mul_one_div_cancel ht.ne', intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,smul_eq_mul] at h
    exact h
  change t * (∫ x in Ioo (0 : ℝ) 1, f x) = _
  calc
    _ = t ^ 2 * (∫ u in V, f (t * u)) := by rw [← hSub]; ring
    _ = ∫ u in V, t ^ 2 * f (t * u) := by rw [integral_const_mul]
    _ = ∫ u in V, freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact free_kernel_flux_profile_scaled s t u ht hu.1.le
    _ = _ := by
      change (∫ u in V, freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) =
        ∫ u, S.indicator (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u
          ∂volume.restrict (Ioi (0 : ℝ))
      rw [integral_indicator hS, Measure.restrict_restrict hS,hV]

end WP.V5.Spectral.SchulzeExact
