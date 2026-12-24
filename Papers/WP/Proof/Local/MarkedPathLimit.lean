import Papers.WP.Proof.Local.MarkedPathJoint
import Papers.WP.Proof.Local.MarkedPathEvaluation

/-! Joint weak convergence on the conditioned half-type physical contour and signed labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open WP.V5.Brownian.TangentCoding
local instance pathWeakSpace : MeasurableSpace C(I, ℝ) := borel _
local instance pathWeakBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem child_joint_evaluations (J : Finset I) :
    Tendsto (fun n => (childPathProbability n).map (continuousPathJointEvaluationVector J)) atTop
      (𝓝 (scaledSnakeProbability.map (continuousPathJointEvaluationVector J))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro w
  let e := (Fintype.equivFin J).symm
  simp only [vector_characteristic _ J w e]
  rw [scaledSnakeProbability,ProbabilityMeasure.toMeasure_map,
    integral_map continuous_snakeScale.aemeasurable
      (continuous_clockTest _ _ _ _).aestronglyMeasurable]
  exact clockTest_limit _ _ _ _

theorem original_half_joint_physical_limit :
    Tendsto childPathProbability atTop (𝓝 scaledSnakeProbability) :=
  child_joint_of_evaluations child_joint_evaluations

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
