import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCorrection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Change of logarithmic frames for the period correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {H G R : ℝ → ℂ} {k l : ℝ}

theorem correction_frame (hc : Continuous H) (hd : Continuous G) (hr : Continuous R)
    (hk : 0 < k) (hl : 0 < l)
    (hp : ∀ a, H (a + k) = H a + (k : ℂ) * Ω)
    (hq : ∀ a, G (a + l) = G a + (l : ℂ) * Ω) (ht : Periodic R k)
    (he : ∀ a, Complex.exp (G a) = Complex.exp (R a) * Complex.exp (H a)) :
    correction G l - correction H k =
      (∫ a in (0 : ℝ)..k, (R a).im / (2 * Real.pi)) / k - (R 0).im / (2 * Real.pi) := by
  have eq : correction G l = correction (fun a => R a + H a) k := by
    refine correction_congr hd (hr.add hc) hl hk hq ?_ ?_
    · intro a
      rw [ht a,hp a,add_assoc]
    intro a
    rw [Complex.exp_add,he a]
  let f := fun a => (R a).im / (2 * Real.pi)
  have hf : Continuous f := (Complex.continuous_im.comp hr).div_const _
  have h : drift (fun a => R a + H a) = fun a => drift H a + (f a - f 0) := by
    funext a
    simp only [drift,Complex.sub_im,Complex.add_im,f]
    ring
  rw [eq]
  unfold correction
  have hf' : Continuous (fun a => f a - f 0) := hf.sub continuous_const
  rw [h,intervalIntegral.integral_add ((continuous_drift hc).intervalIntegrable _ _)
    (hf'.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_div,sub_div,
    mul_div_cancel_left₀ _ hk.ne',add_sub_cancel_left]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
