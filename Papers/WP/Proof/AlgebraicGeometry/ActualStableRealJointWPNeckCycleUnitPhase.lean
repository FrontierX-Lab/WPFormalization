import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The corrected unit reading has the positive circle character. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


def unitPhase (z : ℂ) (s : ℝ) := z / (‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Ω)

theorem norm_unitPhase {z : ℂ} (hz : z ≠ 0) (s : ℝ) : ‖unitPhase z s‖ = 1 := by
  rw [unitPhase,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz),Complex.norm_exp]
  simp

theorem continuousAt_unitPhase {E : Type*} [TopologicalSpace E] {z : E → ℂ} {s : E → ℝ}
    {x : E} (hz : ContinuousAt z x) (hn : z x ≠ 0) (hs : ContinuousAt s x) :
    ContinuousAt (fun y => unitPhase (z y) (s y)) x := by
  have h : (‖z x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  unfold unitPhase
  exact (hz.div (Complex.continuous_ofReal.continuousAt.comp hz.norm) h).mul
    (((Complex.continuous_ofReal.continuousAt.comp hs).mul continuousAt_const).cexp)

theorem unitPhase_exp (z : ℂ) (s : ℝ) :
    unitPhase (Complex.exp z) s = Complex.exp ((z.im : ℂ) * Complex.I + (s : ℂ) * Ω) := by
  rw [unitPhase,Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_sub,← Complex.exp_add]
  rw [show z - z.re = (z.im : ℂ) * Complex.I by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,Complex.re_add_im]]

theorem unitPhase_shift {u v z w : ℂ} {s r t : ℝ}
    (hu : Complex.exp u = z) (hv : Complex.exp v = w)
    (h : r = s + t - (v - u).im / (2 * Real.pi)) :
    unitPhase w r = unitPhase z s * Complex.exp ((t : ℂ) * Ω) := by
  rw [← hu,← hv,h,unitPhase_exp,unitPhase_exp,← Complex.exp_add,Complex.sub_im]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
