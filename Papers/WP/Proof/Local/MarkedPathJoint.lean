import Papers.WP.Proof.Local.MarkedPathProbability
import Papers.WP.Proof.Local.OriginalLabelTightness

/-! Upgrade joint evaluations on the original physical child to joint weak convergence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

open WP.V5.Brownian.BC.SpatialTransfer

theorem child_first_tight :
    IsTightMeasureSet (range fun n => ((childPathProbability n).map Prod.fst :
      Measure C(I, ℝ))) := by
  apply (tight_range (originalHalfTypePhysicalContourHeight_weak_limit
    originalHalfTypePhysicalContourExcursionProbability)).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  simp only [childPathProbability,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (measurable_childPath n)]
  rfl

theorem child_joint_of_evaluations {Q : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : ∀ J : Finset I, Tendsto
      (fun n => (childPathProbability n).map (continuousPathJointEvaluationVector J)) atTop
      (𝓝 (Q.map (continuousPathJointEvaluationVector J)))) :
    Tendsto childPathProbability atTop (𝓝 Q) := by
  have ht := label_start_tight childPathProbability Q h
  simp_rw [childPath_snd] at ht
  have hl := childLabel_modulus.tight ht
  refine tendsto_pair_continuousPath_probabilityMeasure_of_jointEvalVector child_first_tight ?_ h
  simp_rw [childPath_snd]
  exact hl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
