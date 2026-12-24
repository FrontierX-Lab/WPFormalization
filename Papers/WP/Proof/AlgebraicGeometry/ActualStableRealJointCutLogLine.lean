import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogDepth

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

variable {f : Model d → ℂ} {w : RealModel d → ℝ}

def squareWeight (f : Model d → ℂ) (w : E → ℝ) (x : E) := ‖f (c x)‖ ^ 2 * w x

theorem depth_line (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x) (u : E) :
    planeTrace (depthOf (squareWeight f w)) u (J u) x =
      -planeTrace (fun z => Real.log (w z)) u (J u) x := by
  have he : depthOf (squareWeight f w) =ᶠ[𝓝 x] fun y =>
      logDepth f y + (-1 : ℝ) * (fun z => Real.log (w z)) y := by
    filter_upwards [(hf.continuousAt.comp (complexify d).continuousAt).eventually_ne hz,
      hw.continuousAt.eventually_ne hp.ne'] with y hy hy'
    change f (c y) ≠ 0 at hy
    simp only [depthOf,squareWeight,logDepth,neg_one_mul,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)) hy']
    ring
  rw [planeTrace_congr he,planeTrace_add (logDepth_smooth hf hz) (hw.log hp.ne'),
    show planeTrace (logDepth f) u (J u) x = 0 from logDepth_trace hf hz u,
    zero_add,neg_one_mul]

theorem depth_regular (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x) :
    ContDiffAt ℝ ∞ (squareWeight f w) x ∧ 0 < squareWeight f w x := by
  exact ⟨((((hf.contDiffAt.restrict_scalars ℝ).comp x
    (complexify d).contDiff.contDiffAt).norm_sq ℝ).mul hw),
    mul_pos (pow_pos (norm_pos_iff.mpr hz) _) hp⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
