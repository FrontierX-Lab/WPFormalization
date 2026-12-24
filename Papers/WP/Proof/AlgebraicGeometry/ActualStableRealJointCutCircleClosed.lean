import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleSpeed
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

theorem corrected_apply (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x)
    (v : V) : corrected z B x ![v] = ((z x)⁻¹ * fderiv ℝ z x v).im / (2 * Real.pi) +
      fderiv ℝ B x v :=
  (read_phase_derivative hz hn
    (by rw [inv_mul_cancel₀ hn]; exact Complex.one_mem_slitPlane) hB).2 v

theorem corrected_closed (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x) :
    Differentials (corrected z B) 0 x := by
  have h : (z x)⁻¹ * z x ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hn]
    exact Complex.one_mem_slitPlane
  have hD := (read_phase_derivative hz hn h hB).1
  refine (Differentials.exact hD).congr ?_ .rfl
  filter_upwards [hz.eventually (by simp),hB.eventually (by simp),
    hz.continuousAt.eventually_ne hn,
    (hz.continuousAt.const_mul (z x)⁻¹).eventually (Complex.isOpen_slitPlane.mem_nhds h)]
    with y hy hB' hn' hs
  ext v
  rw [show v = ![v 0] by funext j; fin_cases j; rfl,corrected_apply hy hn' hB']
  exact ((read_phase_derivative hy hn hs hB').2 (v 0)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
