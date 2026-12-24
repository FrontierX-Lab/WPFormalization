import Papers.WP.Proof.RandomGeometry.V5BCNative.BCContinuousPathFiniteEvaluations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Euclidean joint evaluation laws give the paired evaluations used
to identify weak limits of original continuous paths. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set WithLp
open scoped Topology

namespace WP.V5.Brownian.BC

variable {T : Type*} [TopologicalSpace T]

/-- The first and second path are read on the two copies of one finite
set of original times. -/
def continuousPathJointEvaluationVector (J : Finset T) (x : C(T, ℝ) × C(T, ℝ)) :
    EuclideanSpace ℝ (J ⊕ J) :=
  toLp 2 (Sum.elim (fun t : J => x.1 t.val) (fun t : J => x.2 t.val))

theorem continuous_continuousPathJointEvaluationVector (J : Finset T) :
    Continuous (continuousPathJointEvaluationVector J) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ⊕ J => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro t
  cases t with
  | inl s => exact (continuous_eval_const s.val).comp continuous_fst
  | inr s => exact (continuous_eval_const s.val).comp continuous_snd

private def pairEvaluationOfVector (J : Finset T) (v : EuclideanSpace ℝ (J ⊕ J)) :
    J → ℝ × ℝ :=
  fun t => (v (Sum.inl t), v (Sum.inr t))

omit [TopologicalSpace T] in
private theorem continuous_pairEvaluationOfVector (J : Finset T) :
    Continuous (pairEvaluationOfVector J) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ⊕ J => ℝ)
  refine continuous_pi fun t => ?_
  exact ((continuous_apply (Sum.inl t)).comp E.continuous).prodMk
    ((continuous_apply (Sum.inr t)).comp E.continuous)

private theorem pairEvaluationOfVector_comp (J : Finset T) :
    pairEvaluationOfVector J ∘ continuousPathJointEvaluationVector J =
      fun f t => (f.1 (t : T), f.2 (t : T)) := rfl

variable [SecondCountableTopology T] [LocallyCompactSpace T]

/-- Euclidean joint characteristic-function convergence, through the
finite evaluation laws it determines, is enough when both path marginals
are tight. -/
theorem tendsto_pair_continuousPath_probabilityMeasure_of_jointEvalVector
    {P : ℕ → ProbabilityMeasure (C(T, ℝ) × C(T, ℝ))}
    {Q : ProbabilityMeasure (C(T, ℝ) × C(T, ℝ))}
    (hFirst : IsTightMeasureSet (range fun n => ((P n).map Prod.fst : Measure C(T, ℝ))))
    (hSecond : IsTightMeasureSet (range fun n => ((P n).map Prod.snd : Measure C(T, ℝ))))
    (h : ∀ J : Finset T, Tendsto (fun n => (P n).map (continuousPathJointEvaluationVector J)) atTop
      (𝓝 (Q.map (continuousPathJointEvaluationVector J)))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_pair_continuousPath_probabilityMeasure_of_joint_finite_eval hFirst hSecond
  intro J
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h J)
    (continuous_pairEvaluationOfVector J)
  have hMap (p : ProbabilityMeasure (C(T, ℝ) × C(T, ℝ))) :
      (p.map (continuousPathJointEvaluationVector J)).map (pairEvaluationOfVector J) =
        p.map (fun f (t : J) => (f.1 (t : T), f.2 (t : T))) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_pairEvaluationOfVector J).measurable
      (continuous_continuousPathJointEvaluationVector J).measurable, pairEvaluationOfVector_comp]
  simpa only [hMap] using hPush

end WP.V5.Brownian.BC
