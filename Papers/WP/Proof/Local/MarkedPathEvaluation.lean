import Papers.WP.Proof.Local.MarkedPathFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCContinuousPathJointEvaluationVectors
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Joint Euclidean evaluations for the two continuous coordinates on one probability law. -/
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
local instance pathVectorSpace : MeasurableSpace C(I, ℝ) := borel _
local instance pathVectorBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

open scoped InnerProductSpace

def snakeScale (p : C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) × C(I, ℝ) :=
  (originalBCContourHeightScale • p.1, labelRatio • p.2)

theorem continuous_snakeScale : Continuous snakeScale :=
  ((continuous_const_smul _).comp continuous_fst).prodMk
    ((continuous_const_smul _).comp continuous_snd)

def scaledSnakeProbability := unitSnakePairLaw.map snakeScale

theorem vector_characteristic (P : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)))
    (J : Finset I) (w : EuclideanSpace ℝ (J ⊕ J)) (e : Fin (Fintype.card J) ≃ J) :
    charFun ((P.map (continuousPathJointEvaluationVector J)).toMeasure) w =
      ∫ p, clockTest (fun i => (e i).val) (fun i => (e i).val)
        (fun i => w (.inl (e i))) (fun i => w (.inr (e i))) p ∂P.toMeasure := by
  rw [charFun_apply,ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_continuousPathJointEvaluationVector J).aemeasurable
    (by apply Continuous.aestronglyMeasurable; fun_prop)]
  apply integral_congr_ae
  filter_upwards with p
  rw [clockTest,linearTest,linearTest,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  congr 3
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [Real.inner_apply,continuousPathJointEvaluationVector,WithLp.ofLp_toLp,
    Sum.elim_inl,Sum.elim_inr]
  congr 1 <;> apply Fintype.sum_equiv e.symm <;> intro i <;> simp [mul_comm]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
