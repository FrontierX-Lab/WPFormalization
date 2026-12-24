import Papers.WP.Proof.Local.OriginalCloseMark
import Papers.WP.Proof.Local.OriginalMarkedRecoding

/-! A common compact set and side budget for the two paths read on the same retained tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

local instance budgetSpace : MeasurableSpace C(I, ℝ) := borel _
local instance budgetBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def pairBudget (k A : ℕ) (K : Set ContourPair) (v : ℝ) : Set FiniteForestSeed :=
  portBudget (k+1) A ∩ storedPair k ⁻¹' K ∩ treeRead k ⁻¹' goodChild v

theorem measurable_pairBudget (k A : ℕ) {K : Set ContourPair} (hK : IsCompact K) (v : ℝ) :
    MeasurableSet (pairBudget k A K v) :=
  ((measurableSet_portBudget _ _).inter
    (measurable_storedPair k hK.measurableSet)).inter
      (measurable_treeRead k (measurableSet_goodChild v))

theorem pairBudget_high (v : ℝ) (hv : 0 < v) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ContourPair, IsCompact K ∧ ∃ A : ℕ, ∀ᶠ k in atTop,
      (finiteConditionedForestLaw (k+2)).real (pairBudget k A K v)ᶜ ≤ 2 * ε := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have ht := isTightMeasureSet_of_isCompact_closure
    selectedPair_limit.isCompact_insert_range.closure
  obtain ⟨K,hK,hc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨A,hA⟩ := portBudget_mass_tight δ hδ
  refine ⟨K,hK,A,?_⟩
  filter_upwards [hA,selected_high hv hδ] with k hk hs
  have hl := hc (selectedPairLaw k : Measure ContourPair)
    ⟨selectedPairLaw k,mem_insert_of_mem _ (mem_range_self k),rfl⟩
  rw [selectedPairLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_storedPair k) hK.measurableSet.compl] at hl
  let P := finiteConditionedForestLaw (k+2)
  let : IsProbabilityMeasure P := markedForest_prob k
  have hy : P.real (storedPair k ⁻¹' K)ᶜ ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have ha : P.real (portBudget (k+1) A)ᶜ ≤ δ := by
    rw [measureReal_compl (measurableSet_portBudget _ _)]
    have hp : P.real univ = 1 := by simp [measureReal_def]
    change 1 - δ ≤ P.real _ at hk
    linarith
  rw [pairBudget,compl_inter,compl_inter]
  have he := (measureReal_union_le (μ := P) _ _).trans (add_le_add ha hy)
  exact (measureReal_union_le (μ := P) _ _).trans
    ((add_le_add he hs).trans (by unfold δ; linarith))

end WP.V5.Brownian.BC.FiniteForestCoding
