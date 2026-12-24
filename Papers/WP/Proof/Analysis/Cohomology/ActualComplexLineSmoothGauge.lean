import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineGaugeCurvature

/-! Smoothness of the genuine logarithmic connection correction on a nonzero
complex transition, including smooth terms cut off inside a chart. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_complexLineGaugeForm {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (h₀ : g x ≠ 0) :
    ContDiffAt ℝ ∞ (complexLineGaugeForm g) x := by
  have hInv : AnalyticAt ℝ (Inv.inv : ℂ → ℂ) (g x) :=
    (analyticAt_inv (𝕜 := ℂ) h₀).restrictScalars
  have hInvComp : ContDiffAt ℝ ∞ (fun y => (g y)⁻¹) x := hInv.contDiffAt.comp x hg
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  let T := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  exact T.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp x (hInvComp.smul hD)

/-- Chart cutoff of the logarithmic correction. Near points outside the chart's
transition domain the weight must vanish on an entire neighborhood. -/
theorem contDiffOn_weightedComplexLineGaugeForm {s u : Set E} (hU : IsOpen u)
    {g : E → ℂ} {weight : E → ℝ} (hw : ContDiffOn ℝ ∞ weight s)
    (hG : ContDiffOn ℝ ∞ g u) (h₀ : ∀ x ∈ u, g x ≠ 0)
    (hSupport : ∀ x ∈ s, x ∉ u → weight =ᶠ[𝓝 x] 0) :
    ContDiffOn ℝ ∞ (fun x => weight x • complexLineGaugeForm g x) s := by
  intro x hx
  by_cases hu : x ∈ u
  · have hGauge := contDiffAt_complexLineGaugeForm (hG.contDiffAt (hU.mem_nhds hu)) (h₀ x hu)
    exact (hw x hx).smul hGauge.contDiffWithinAt
  · have hZero : (fun y => weight y • complexLineGaugeForm g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hSupport x hx hu] with y hy
      simp [hy]
    exact (contDiffAt_const.congr_of_eventuallyEq hZero).contDiffWithinAt

end WP.Geometry.Cohomology
