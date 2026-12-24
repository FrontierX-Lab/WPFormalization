import Papers.WP.Proof.Local.MarkedRankExcursion

/-! The limiting characteristic function uses a single excursion and its snake label. -/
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
local instance jointTreeSpace : MeasurableSpace C(I, ℝ) := borel _
local instance jointTreeBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

variable {k : ℕ} (s x : Fin k → I) (d b : Fin k → ℝ)

theorem linear_scale (c : ℝ) (f : C(I, ℝ)) :
    linearTest s d (c • f) = linearTest s (fun j => d j * c) f := by
  simp only [linearTest,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]

theorem rank_joint_eq :
    (∫ f, linearTest s d (originalOrdinaryPhysicalArityScale • f) *
      rankTarget b x f
        ∂(actualArityRadialExcursionProbability : Measure C(I, ℝ))) =
    ∫ p : C(I, ℝ) × C(I, ℝ), linearTest s d (originalBCContourHeightScale • p.1) *
      linearTest x b (labelRatio • p.2)
        ∂(unitSnakePairLaw : Measure (C(I, ℝ) × C(I, ℝ))) := by
  simp_rw [linear_scale]
  rw [mixedTest_target]
  have hm : Measurable (fun e : C(ℝ, ℝ) => arityScale • originalNormalizedRadialUnitPath e) :=
    (continuous_const_smul _).measurable.comp measurable_originalNormalizedRadialUnitPath
  have hc : Continuous (fun f => linearTest s (fun j => d j * originalOrdinaryPhysicalArityScale)
      f * rankTarget b x f) := (continuous_linearTest _ _).mul (rankTarget_continuous b x)
  rw [actualArityRadialExcursionProbability,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable
      hc.aestronglyMeasurable,
    integral_map measurable_originalNormalizedRadialUnitPath.aemeasurable
      (mixedTest _ _ _ _).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with e
  simp only [linear_scale, mul_assoc,
    originalOrdinaryPhysicalArityScale_mul_arityScale_eq_published,rank_gaussian_eq]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
