import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleUnit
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

theorem phase_log {Y : Type*} [TopologicalSpace Y] {c : Y → ℂ} {y : Y}
    (hc : ContinuousAt c y) (hy : c y = 0) :
    ∀ᶠ v in 𝓝 y, Complex.log (Complex.exp (c v)) = c v := by
  have hm := Complex.continuous_im.continuousAt.comp hc
  filter_upwards [hm.eventually (Ioo_mem_nhds
    (show -Real.pi < (c y).im by rw [hy,Complex.zero_im]; exact neg_lt_zero.mpr Real.pi_pos)
    (show (c y).im < Real.pi by rw [hy,Complex.zero_im]; exact Real.pi_pos))]
    with v hv using Complex.log_exp hv.1 hv.2.le

theorem exp_phase_smooth (hB : ContinuousAt B x)
    (hc : ContDiffAt ℝ 1 (fun y => Complex.exp ((B y : ℂ) * Ω)) x) :
    ContDiffAt ℝ 1 B x := by
  let u := fun y => ((B y : ℂ) - B x) * Ω
  have hu : ContinuousAt u x :=
    ((Complex.continuous_ofReal.continuousAt.comp hB).sub continuousAt_const).mul
      continuousAt_const
  have hz : u x = 0 := by simp [u]
  have hh : ContDiffAt ℝ 1 (fun y => Complex.exp (u y)) x := by
    simp only [u,sub_mul,Complex.exp_sub]
    exact hc.div_const _
  have hcl : ContDiffAt ℂ 1 Complex.log (Complex.exp (u x)) := by
    rw [hz,Complex.exp_zero]
    exact Complex.contDiffAt_log Complex.one_mem_slitPlane
  have ht : ContDiffAt ℝ 1 (Complex.log ∘ (fun y => Complex.exp (u y))) x :=
    (hcl.restrict_scalars ℝ).comp x hh
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x ht
  refine ((hi.div_const (2 * Real.pi)).add (contDiffAt_const (c := B x))).congr_of_eventuallyEq ?_
  filter_upwards [phase_log hu hz] with y hy
  simp [hy,u]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
