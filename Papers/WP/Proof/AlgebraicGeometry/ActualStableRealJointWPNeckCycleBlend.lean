import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! Logarithmic interpolation stays in the same punctured disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


def clamp (s : ℝ) := max 0 (min 1 s)

theorem clamp_mem (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem exp_blend {r : ℝ} (hr : 0 < r) (s : ℝ) {z w : ℂ}
    (hz : Complex.exp z ∈ ball 0 r) (hw : Complex.exp w ∈ ball 0 r) :
    Complex.exp ((1 - clamp s) • z + clamp s • w) ∈ ball 0 r := by
  rw [mem_ball_zero_iff,Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr] at hz hw ⊢
  rw [Complex.add_re,Complex.smul_re,Complex.smul_re]
  have h := (convex_Iio (Real.log r)) hz hw (sub_nonneg.mpr (clamp_mem s).2)
    (clamp_mem s).1 (sub_add_cancel 1 (clamp s))
  exact h

theorem integer_shift {H : ℝ → ℂ} (hf : ∀ t, H (t + 1) = H t + Ω)
    (i : ℤ) (t : ℝ) : H (t + (i:ℝ)) = H t + (i:ℂ) * Ω := by
  have hp : Periodic (fun s : ℝ => H s - (s:ℂ)*Ω) 1 := by
    intro s
    dsimp only
    rw [hf]
    push_cast
    ring
  have h := hp.zsmul i t
  simp only [zsmul_eq_mul,mul_one,Complex.ofReal_add,Complex.ofReal_intCast] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (by ring)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
