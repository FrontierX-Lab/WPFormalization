import Papers.WP.Proof.Local.MarkedRankTest

/-! Actual fixed-leaf spatial limit tested by bounded continuous arity functionals. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

local instance testLimitSpace : MeasurableSpace C(I, ℝ) := borel _
local instance testLimitBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem rank_arity_limit (b : J → ℝ) (x : J → I)
    (z : C(I, ℝ) → ℂ) (hc : Continuous z) (hz : ∀ f, ‖z f‖ ≤ 1) :
    Tendsto (fun n : ℕ =>
      ∫ t, z (originalOrdinaryTreeArityPath t) * rankPhase b x (n+1) t
        ∂ChildLaw.conditionedChild (n+1))
      atTop (𝓝 (∫ f, z f * rankTarget b x f ∂actualArityRadialExcursionProbability)) := by
  let p : ProbabilityMeasure C(I, ℝ) := ⟨Measure.dirac 0,inferInstance⟩
  let F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f => z f * rankTarget b x f) (hc.mul (rankTarget_continuous b x)) 1 (fun f => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (rankTarget_norm _ _ _))
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (originalOrdinaryLeafConditionedArity_weak_limit p) F
  have h₁ : Tendsto (fun n : ℕ =>
      ∫ t, z (originalOrdinaryTreeArityPath t) * rankTarget b x (originalOrdinaryTreeArityPath t)
        ∂ChildLaw.conditionedChild (n+1))
      atTop (𝓝 (∫ f, z f * rankTarget b x f ∂actualArityRadialExcursionProbability)) := by
    apply h.congr'
    filter_upwards with n
    exact integral_map (measurable_originalOrdinaryTreeArityPath.aemeasurable
      (μ := ChildLaw.conditionedChild (n+1))) F.continuous.measurable.aestronglyMeasurable
  have h₂ := rank_test_vanishes b x (fun _ w => z (wordArity w)) fun _ _ => hz _
  have hh := h₂.add h₁
  simp only [wordArity_eq, sub_add_cancel,zero_add] at hh
  exact hh

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
