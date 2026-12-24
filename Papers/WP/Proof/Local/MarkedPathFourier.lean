import Papers.WP.Proof.Local.MarkedPathProbability
import Papers.WP.Proof.Local.MarkedSignedFourier

/-! Joint Fourier convergence after continuous interpolation on the original clock. -/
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
local instance jointClockSpace : MeasurableSpace C(I, ℝ) := borel _
local instance jointClockBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

variable {k : ℕ} (s x : Fin k → I) (d b : Fin k → ℝ)

def clockTest (p : C(I, ℝ) × C(I, ℝ)) := linearTest s d p.1 * linearTest x b p.2

theorem continuous_clockTest : Continuous (clockTest s x d b) :=
  ((continuous_linearTest _ _).comp continuous_fst).mul
    ((continuous_linearTest _ _).comp continuous_snd)

theorem clockTest_norm (p : C(I, ℝ) × C(I, ℝ)) : ‖clockTest s x d b p‖ ≤ 1 := by
  rw [clockTest,norm_mul,linearTest_norm,linearTest_norm,one_mul]

theorem clockTest_difference :
    Tendsto (fun n : ℕ =>
      (∫ p, clockTest s x d b p ∂(childPathProbability n).toMeasure) -
      (∫ t, physicalTest s x d b (n+1) t ∂ChildLaw.conditionedChild (n+1)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := ∑ j, |b j|
  have hL : 0 ≤ L := by unfold L; positivity
  let a := ε / (2 * (L + 1))
  have ha : 0 < a := by unfold a; positivity
  have he : L * a ≤ ε / 2 := by
    rw [show a = ε / (2 * (L + 1)) from rfl, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨r,hr,h⟩ := original_child_signed_modulus hδ ha
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h,(tendsto_add_atTop_nat 1).eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr))] with n hh hs
  let μ := ChildLaw.conditionedChild (n+1)
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ (Nat.succ_pos n)
  let A := (signedGood (n+1) r a)ᶜ
  have hm : μ.real A ≤ ε / 8 :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).mp hh
  have hf := continuous_clockTest s x d b
  have hb (t : FiniteTree) (ht : t ∉ A) :
      ‖clockTest s x d b (childPath n t) - physicalTest s x d b (n+1) t‖ ≤ L * a := by
    have ht' := not_not.mp ht
    rw [clockTest,physicalTest,childPath,← mul_sub,norm_mul,linearTest_norm,one_mul]
    exact signedPhase_bound b x (F := signedPath (n+1) t) (G := signedValue (n+1) t)
      (signedPath_near ht' hs.le)
  rw [dist_zero_right,childPathProbability,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_childPath _).aemeasurable hf.aestronglyMeasurable]
  refine (bounded_test_difference (μ := μ) (hf.measurable.comp (measurable_childPath n))
    (physicalTest_measurable s x d b _) (fun _ => clockTest_norm _ _ _ _ _)
    (physicalTest_norm s x d b _) A (mul_nonneg hL ha.le) hb).trans_lt ?_
  linarith

theorem clockTest_limit :
    Tendsto (fun n : ℕ => ∫ p, clockTest s x d b p ∂(childPathProbability n).toMeasure)
      atTop (𝓝 (∫ p : C(I, ℝ) × C(I, ℝ),
        linearTest s d (originalBCContourHeightScale • p.1) *
        linearTest x b (labelRatio • p.2)
          ∂(unitSnakePairLaw : Measure (C(I, ℝ) × C(I, ℝ))))) := by
  have ht := (clockTest_difference s x d b).add (original_child_signed_characteristic s x d b)
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
