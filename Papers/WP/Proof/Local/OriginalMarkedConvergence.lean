import Papers.WP.Proof.Local.OriginalMarkedPair

/-! An independent phase acts on the pair recorded by the conditioned forest. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

local instance jointRecSpace : MeasurableSpace C(I, ℝ) := borel _
local instance jointRecBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def recodedPair (k : ℕ) (z : I × FiniteForestSeed) : ContourPair :=
  pairTurn (z.1,storedPair k z.2)

theorem measurable_recodedPair (k : ℕ) : Measurable (recodedPair k) :=
  continuous_pairTurn.measurable.comp (measurable_id.prodMap (measurable_storedPair k))

def recodedPairLaw (k : ℕ) : ProbabilityMeasure ContourPair :=
  (continuousPhase.prod (markedForest k)).map (recodedPair k)

private theorem pair_sf {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    SFinite P.toMeasure := inferInstance

theorem recodedPairLaw_eq (k : ℕ) :
    recodedPairLaw k = (continuousPhase.prod (selectedPairLaw k)).map pairTurn := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold recodedPairLaw selectedPairLaw
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  let := pair_sf (markedForest k)
  have he := Measure.map_prod_map continuousPhase.toMeasure (markedForest k).toMeasure
    measurable_id (measurable_storedPair k)
  rw [Measure.map_id] at he
  rw [he,Measure.map_map continuous_pairTurn.measurable
    (measurable_id.prodMap (measurable_storedPair k))]
  rfl

theorem recodedPair_limit :
    Tendsto recodedPairLaw atTop (𝓝 scaledSnakeProbability) := by
  have hp : Tendsto (fun k => continuousPhase.prod (selectedPairLaw k)) atTop
      (𝓝 (continuousPhase.prod scaledSnakeProbability)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds selectedPair_limit)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_pairTurn
  rw [independent_pairTurn] at hl
  rw [funext recodedPairLaw_eq]
  exact hl

end WP.V5.Brownian.BC.SelectedChildJoint
