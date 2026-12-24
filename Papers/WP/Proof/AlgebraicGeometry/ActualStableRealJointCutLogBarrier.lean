import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogTraceControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogLine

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

def barrierAt (B : ℝ) (ρ : E → ℝ) (y : E) := cap (depthOf ρ y) + (B + 1) * penalty y

theorem barrier_trace {f : Model d → ℂ} {w : RealModel d → ℝ}
    (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y) (hp : 0 < w x)
    (hu : squareWeight f w x < 1) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ u, ‖planeTrace (fun z => Real.log (w z)) u (J u) x‖ ≤ B * ‖u‖ ^ 2) :
    ContDiffAt ℝ ∞ (barrierAt B (squareWeight f w)) x ∧ ∀ u,
      planeTrace (barrierAt B (squareWeight f w)) u (J u) x ≤
        -(normal (squareWeight f w) x u) ^ 2 - ‖u‖ ^ 2 := by
  let r := squareWeight f w
  obtain ⟨hd,ha⟩ := depth_regular hf hz hw.self_of_nhds hp
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (depthOf r) y := by
    filter_upwards [hw,(complexify d).continuousAt.eventually hf.eventually_analyticAt,
      (hf.continuousAt.comp (complexify d).continuousAt).eventually_ne hz,
      hw.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy' hy₂ hy₃
    obtain ⟨h₁,h₂⟩ := depth_regular hy' hy₂ hy hy₃
    exact contDiffAt_const.sub (h₁.log h₂.ne')
  have hd' : 1 < depthOf r x := by
    unfold depthOf r
    linarith [Real.log_neg ha hu]
  have hc : ContDiffAt ℝ ∞ (cap ∘ depthOf r) x :=
    (cap_smooth hd').comp x hs.self_of_nhds
  refine ⟨hc.add (contDiffAt_const.mul penalty_smooth.contDiffAt),fun u => ?_⟩
  have hy := height_trace hs (hd.differentiableAt (by simp)) ha hd' u
  have hq : planeTrace (depthOf r) u (J u) x ≤ B * ‖u‖ ^ 2 := by
    rw [show r = squareWeight f w from rfl,depth_line hf hz hw.self_of_nhds hp]
    exact (neg_le_abs _).trans (ht u)
  have h₁ := mul_le_mul_of_nonneg_left hq (slope_unit hd').1
  have h₂ := mul_le_of_le_one_left (show 0 ≤ B * ‖u‖ ^ 2 by positivity) (slope_unit hd').2
  have h₃ := mul_le_mul_of_nonneg_left (penalty_trace x u) (show 0 ≤ B + 1 by positivity)
  change planeTrace (fun y => (cap ∘ depthOf r) y + (B+1) * penalty y) u (J u) x ≤
    -(normal r x u) ^ 2 - ‖u‖ ^ 2
  rw [planeTrace_add hc penalty_smooth.contDiffAt]
  change (B + 1) * planeTrace penalty u (J u) x ≤ _ at h₃
  linarith only [hy,h₁,h₂,h₃]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
