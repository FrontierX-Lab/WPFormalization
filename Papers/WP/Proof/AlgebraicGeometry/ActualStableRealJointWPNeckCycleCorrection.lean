import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleDrift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The averaged adjustment is intrinsic and the adjusted phase translates exactly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {H G : ℝ → ℂ} {k l : ℝ}

theorem correction_congr (hc : Continuous H) (hd : Continuous G)
    (hk : 0 < k) (hl : 0 < l)
    (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω)
    (hq : ∀ a, G (a + l) = G a + (l : ℂ) * Ω)
    (he : ∀ a, Complex.exp (H a) = Complex.exp (G a)) :
    correction H k = correction G l := by
  have h := periodic_drift hp
  rw [drift_congr hc hd he] at h
  unfold correction
  rw [drift_congr hc hd he]
  exact mean_unique (continuous_drift hd) hk hl h (periodic_drift hq)

theorem correction_shift (hc : Continuous H) (hk : 0 < k)
    (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω) (t : ℝ) :
    correction (fun s => H (s + t)) k =
      correction H k + t - (H t - H 0).im / (2 * Real.pi) := by
  have he : drift (fun s => H (s+t)) = fun s => drift H (s+t) - drift H t := by
    funext s
    simp only [drift,zero_add,Complex.sub_im]
    ring
  have hu : Continuous (fun s => drift H (s+t)) :=
    (continuous_drift hc).comp (continuous_id.add continuous_const)
  unfold correction
  rw [he,intervalIntegral.integral_sub (hu.intervalIntegrable _ _) intervalIntegrable_const,
    integral_shift (periodic_drift hp),intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    sub_div,mul_div_cancel_left₀ _ hk.ne']
  simp only [drift,Complex.sub_im]
  ring

theorem mean_increment (hc : Continuous H) (hk : 0 < k)
    (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω) (t : ℝ) :
    (∫ s in (0 : ℝ)..k, (H (t + s) - H s).im / (2 * Real.pi)) / k = t := by
  have he (s : ℝ) :
      (H (t + s) - H s).im / (2 * Real.pi) = drift H (s+t) - drift H s + t := by
    simp only [drift,add_comm t s,Complex.sub_im]
    ring
  have hu : Continuous (fun s => drift H (s+t)) :=
    (continuous_drift hc).comp (continuous_id.add continuous_const)
  simp_rw [he]
  have hw := hu.intervalIntegrable (μ := volume) 0 k
  have hv := (continuous_drift hc).intervalIntegrable (μ := volume) 0 k
  rw [intervalIntegral.integral_add (hw.sub hv) intervalIntegrable_const,
    intervalIntegral.integral_sub hw hv,integral_shift (periodic_drift hp),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_self,zero_add,
    mul_div_cancel_left₀ _ hk.ne']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
