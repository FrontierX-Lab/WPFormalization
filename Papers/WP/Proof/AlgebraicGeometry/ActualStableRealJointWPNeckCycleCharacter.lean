import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleDerivative

/-! The period-one character and the shifted reading. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

def wave (s : ℝ) := Complex.exp ((s : ℂ) * Ω)

theorem wave_ne (s : ℝ) : wave s ≠ 0 := Complex.exp_ne_zero _

theorem wave_norm (s : ℝ) : ‖wave s‖ = 1 := by simp [wave,Complex.norm_exp]

theorem wave_add (s t : ℝ) : wave (s + t) = wave s * wave t := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_period (k : ℕ) : Periodic wave (k : ℝ) := by
  have h : Periodic wave 1 := by
    intro t
    rw [wave_add,wave,wave,Complex.ofReal_one,one_mul,Complex.exp_two_pi_mul_I,mul_one]
  simpa using h.nat_mul k

theorem wave_regular : ContDiff ℝ 1 wave := by
  have h : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  exact (h.mul contDiff_const).cexp

def demod (f : ℝ → ℂ) (s : ℝ) := f s / wave s

theorem demod_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (demod f) := hf.div wave_regular.continuous wave_ne

theorem demod_period {f : ℝ → ℂ} {k : ℕ} (hp : Periodic f (k : ℝ)) :
    Periodic (demod f) (k : ℝ) := fun t => by rw [demod,demod,hp t,wave_period k t]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
