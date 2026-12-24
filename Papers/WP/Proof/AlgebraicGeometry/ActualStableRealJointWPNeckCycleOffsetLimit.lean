import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRealCorrection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The normalized argument adjustment vanishes with the approximation error. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem realCorrection_tendsto {I : Type*} {l : Filter I} {z w : I → ℂ} {B : I → ℝ}
    (hf : ∀ᶠ i in l, ‖unitPhase (z i) (B i)‖ = 1)
    (hw : Tendsto (fun i => w i - unitPhase (z i) (B i)) l (𝓝 0)) :
    Tendsto (fun i => realCorrection (z i) (B i) (w i) - B i) l (𝓝 0) := by
  let f := fun i => unitPhase (z i) (B i)
  have hr : Tendsto (fun i => w i / f i) l (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hf,Metric.tendsto_nhds.mp hw ε hε] with i hi hi'
    change ‖f i‖ = 1 at hi
    rw [dist_eq_norm,div_sub_one (norm_ne_zero_iff.mp (by simp [hi] : ‖f i‖ ≠ 0)),
      norm_div,hi,div_one]
    simpa only [dist_zero_right] using hi'
  have hc : ContinuousAt offsetArgument 1 :=
    (Complex.continuous_im.continuousAt.comp (f := Complex.log)
      (Complex.contDiffAt_log (n := 1) Complex.one_mem_slitPlane).continuousAt).div_const _
  have h := hc.tendsto.comp hr
  simpa only [realCorrection,add_sub_cancel_left,comp_def,offsetArgument,Complex.log_one,
    Complex.zero_im,zero_div,f] using h

theorem realCorrection_agree {I : Type*} {l : Filter I}
    {z w z' w' : I → ℂ} {B C : I → ℝ}
    (h : Tendsto (fun i => C i - B i) l (𝓝 0))
    (hf : ∀ᶠ i in l, ‖unitPhase (z i) (B i)‖ = 1)
    (hw : Tendsto (fun i => w i - unitPhase (z i) (B i)) l (𝓝 0))
    (hf' : ∀ᶠ i in l, ‖unitPhase (z' i) (C i)‖ = 1)
    (hw' : Tendsto (fun i => w' i - unitPhase (z' i) (C i)) l (𝓝 0)) :
    Tendsto (fun i => realCorrection (z' i) (C i) (w' i) - realCorrection (z i) (B i) (w i))
      l (𝓝 0) := by
  have hm := ((realCorrection_tendsto hf' hw').add h).sub (realCorrection_tendsto hf hw)
  rw [zero_add,sub_zero] at hm
  refine hm.congr' (Eventually.of_forall fun i => ?_)
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
