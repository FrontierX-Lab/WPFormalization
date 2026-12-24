import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleBranch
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

def corrected (z : V → ℂ) (B : V → ℝ) (y : V) :=
  Weak.df (fun w => readPhase (z y) (z w) (B w)) y

theorem phase_speed (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0)
    (hB : ContinuousAt B x) (hf : ContDiffAt ℝ 1 (fun y => unitPhase (z y) (B y)) x)
    {c : ℝ → V} {τ : V} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), unitPhase (z (c t)) (B (c t)) =
      unitPhase (z x) (B x) * Complex.exp ((t : ℂ) * Ω)) :
    corrected z B x ![τ] = 1 := by
  have hm := phase_smooth hz hn hB hf
  have h := (read_phase_derivative hz hn
    (by rw [inv_mul_cancel₀ hn]; exact Complex.one_mem_slitPlane) hm).1
  let r := fun y => readPhase (z x) (z y) (B y)
  have hr : HasFDerivAt r (fderiv ℝ r x) (c 0) := by
    rw [h₀]
    exact (h.differentiableAt one_ne_zero).hasFDerivAt
  exact (hr.comp_hasDerivAt 0 hd).unique (((hasDerivAt_id' (0 : ℝ)).const_add
    (r x)).congr_of_eventuallyEq (shift_germ hz.continuousAt hn hB hd.continuousAt h₀ ht))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
