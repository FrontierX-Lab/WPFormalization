import Papers.WP.Proof.Local.MarkedPathTight

/-! The physical child-label law satisfies the modulus criterion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def childLabelProbability (n : ℕ) : ProbabilityMeasure C(I, ℝ) :=
  (originalHalfTypeFixedLeafProbability n).map (signedPath (n+1))

theorem childLabel_modulus : eventualModulus childLabelProbability := by
  intro ε δ hε hδ
  obtain ⟨r,hr,h⟩ := signedPath_modulus hδ hε
  refine ⟨r,hr,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn
  rw [childLabelProbability,ProbabilityMeasure.toMeasure_map, Measure.map_apply
    (measurable_signedPath _) (oscillates_open _ _).measurableSet]
  refine le_trans (measure_mono ?_) hn
  rintro t ⟨x,y,he,hh⟩
  exact ⟨x,y,he,hh.le⟩

def childPath (n : ℕ) (t : FiniteTree) : C(I, ℝ) × C(I, ℝ) :=
  (finiteNormalizedContourHeight t,signedPath (n+1) t)

theorem measurable_childPath (n : ℕ) : Measurable (childPath n) :=
  measurable_finiteNormalizedContourHeight.prodMk (measurable_signedPath _)

def childPathProbability (n : ℕ) : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  (originalHalfTypeFixedLeafProbability n).map (childPath n)

theorem childPath_snd (n : ℕ) :
    (childPathProbability n).map Prod.snd = childLabelProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [childPathProbability,childLabelProbability,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (measurable_childPath n)]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
