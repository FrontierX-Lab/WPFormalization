import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A smooth cutoff supported inside a real chart turns the local form
into a smooth compactly supported form on the whole coordinate space. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem contDiff_chartCutoff {U : Set E} (hU : IsOpen U)
    {cutoff : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hCut : ContDiff ℝ ∞ cutoff) (hSub : tsupport cutoff ⊆ U)
    (hα : ContDiffOn ℝ ∞ α U) : ContDiff ℝ ∞ (fun x => cutoff x • α x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hCut.contDiffAt.smul (hα.contDiffAt (hU.mem_nhds hx))
  · have hZero : cutoff =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSub h))
    have hEq : (fun y => cutoff y • α y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hZero] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- Integrability of a genuine chart coefficient after a compact cutoff, for
the original measure on the coordinate space. -/
theorem integrable_chartCutoff_coefficient [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {cutoff : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hCut : ContDiff ℝ ∞ cutoff) (hSupp : HasCompactSupport cutoff) (hSub : tsupport cutoff ⊆ U)
    (hα : ContDiffOn ℝ ∞ α U) (v : Fin n → E) :
    Integrable (fun x => (cutoff x • α x) v) μ := by
  let ev := ContinuousAlternatingMap.apply ℝ E ℝ v
  have hForm : HasCompactSupport (fun x => cutoff x • α x) := hSupp.smul_right
  have hContinuous := ev.continuous.comp (contDiff_chartCutoff hU hCut hSub hα).continuous
  exact hContinuous.integrable_of_hasCompactSupport (hForm.comp_left ev.map_zero)

end WP.Geometry.Cohomology
