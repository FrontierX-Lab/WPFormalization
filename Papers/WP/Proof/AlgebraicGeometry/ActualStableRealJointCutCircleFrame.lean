import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass

/-! Differential of a local unit phase with the exact sign of the collision gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)



open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {z f : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}

theorem phase_smooth (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0)
    (hB : ContinuousAt B x)
    (hf : ContDiffAt ℝ 1 (fun y => unitPhase (z y) (B y)) x) : ContDiffAt ℝ 1 B x := by
  apply exp_phase_smooth hB
  have hc : ContDiffAt ℝ 1 (fun y => (‖z y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hz.norm ℝ hn)
  refine ((hf.mul hc).mul (hz.inv hn)).congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt.eventually_ne hn] with y hy
  have hy' : (‖z y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  simp only [unitPhase,Pi.inv_apply]
  field_simp


def frameLog (u w : ℂ) := Complex.log (u⁻¹ * w) + Complex.log u

theorem frameLog_exp {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    Complex.exp (frameLog u w) = w := by
  rw [frameLog,Complex.exp_add,Complex.exp_log (mul_ne_zero (inv_ne_zero hu) hw),
    Complex.exp_log hu,mul_right_comm,inv_mul_cancel₀ hu,one_mul]

def readPhase (u w : ℂ) (s : ℝ) := (frameLog u w).im / (2 * Real.pi) + s

theorem read_character {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (s : ℝ) :
    unitPhase w s = Complex.exp ((readPhase u w s : ℂ) * Ω) := by
  conv_lhs => rw [← frameLog_exp hu hw, unitPhase_exp]
  congr 1
  simp only [readPhase, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
