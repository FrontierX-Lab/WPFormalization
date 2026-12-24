import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCore

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


open ComplexEtale.Collision

theorem angular_multiple {I J : Type} {C : OpenSmoothChartArrows I J E}
    {L : OpenComplexLineFrames C} (w : Weight L) (s : OpenLineSection L)
    (D : OpenComplexLineConnection C L) (δ : ℝ) (i : I) (x : E) :
    Weight.angle s (w.nearZero s D δ) i x =
      (1 - (w.outside s δ).weight i x) • Weight.angle s D i x := by
  let F := complexLineGaugeForm (fun y => (s.coord i y)⁻¹) x
  let b := (w.outside s δ).weight i x
  have hh : F - (w.nearZero s D δ).localForm i x = (1 - b) • (F - D.localForm i x) := by
    change F - ((1 - b) • D.localForm i x + b • F) = _
    module
  let K := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin 1)
    realChernCoefficient
  change K (F - (w.nearZero s D δ).localForm i x) = (1 - b) • K (F - D.localForm i x)
  rw [hh,map_smul]
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
