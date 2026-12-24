import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogBarrier

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

def DominatedAt (ρ : E → ℝ) (x : E) (s : E → ℝ) (D : ℝ) :=
  ‖s x‖ ≤ D ∧ ContDiffAt ℝ ∞ s x ∧ ∀ u, planeTrace s u (J u) x ≤
    -(normal ρ x u) ^ 2 - ‖u‖ ^ 2

theorem near_line {p : RealModel d} {f : Model d → ℂ} {w : RealModel d → ℝ}
    (hf : AnalyticAt ℂ f (c p)) (hw : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ w y)
    (hp : 0 < w p) (hu : squareWeight f w p < 1) :
    ∃ (s : E → ℝ) (D : ℝ), ∀ᶠ y in 𝓝 p, f (c y) ≠ 0 →
      DominatedAt (squareWeight f w) y s D := by
  obtain ⟨B,hb,h₁⟩ := trace_control (hw.self_of_nhds.log hp.ne')
  let g := fun y : E => (B + 1) * penalty y
  have hg : ContinuousAt g p := continuousAt_const.mul penalty_smooth.continuous.continuousAt
  have hc : ContinuousAt (squareWeight f w) p :=
    (((hf.continuousAt.comp (complexify d).continuousAt).norm).pow 2).mul
      hw.self_of_nhds.continuousAt
  refine ⟨barrierAt B (squareWeight f w),1 + (‖g p‖ + 1),?_⟩
  filter_upwards [(complexify d).continuousAt.eventually hf.eventually_analyticAt,
    hw.eventually_nhds,hw.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp),
    hc.eventually (gt_mem_nhds hu),h₁,hg.norm.eventually (gt_mem_nhds
      (show ‖g p‖ < ‖g p‖ + 1 by linarith))] with y hy hs hp' hu' ht hg' hz
  have ha := (depth_regular hy hz hs.self_of_nhds hp').2
  have hh : 1 < depthOf (squareWeight f w) y := by
    unfold depthOf
    linarith [Real.log_neg ha hu']
  exact ⟨(norm_add_le _ _).trans (add_le_add (cap_small hh) hg'.le),
    barrier_trace hy hz hs hp' hu' hb ht⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
