import Papers.WP.Proof.Local.MarkedHeightClose


/-! Compare the height and scaled original arity path in the same realization. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

open private scaledComparisonPath measurable_scaledComparisonPath continuous_physicalArityScale_path
  ordinaryMatchedVisitGridTime_error_vanishes from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit

theorem child_height_close :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild (n + 1)).real
      {t | ε ≤ dist (finiteNormalizedContourHeight t)
        (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t)} < η := by
  let p := originalHalfTypePhysicalContourExcursionProbability
  let μ := originalHalfTypeFixedLeafProbability
  let size (n : ℕ) := n + 1
  let A (_ : ℕ) := scaledComparisonPath
  let Q := originalHalfTypePhysicalContourExcursionProbability
  let grid (_ : ℕ) := originalOrdinaryMatchedVisitGridTime
  have hSize : Tendsto size atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  have hExact (n : ℕ) : ∀ᵐ t ∂(μ n).toMeasure, t.1.numLeaves = size n := by
    change ∀ᵐ t ∂ChildLaw.conditionedChild (n + 1), t.1.numLeaves = n + 1
    unfold ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize (n + 1))) _
  have hMeas (n : ℕ) : AEMeasurable (A n) (μ n).toMeasure :=
    measurable_scaledComparisonPath.aemeasurable
  have hWeak : Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 Q) := by
    have hc := ProbabilityMeasure.continuous_map continuous_physicalArityScale_path
    have hMap := hc.continuousAt.tendsto.comp (originalOrdinaryLeafConditionedArity_weak_limit p)
    apply hMap.congr'
    filter_upwards with n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    change ((ChildLaw.conditionedChild (n + 1)).map originalOrdinaryTreeArityPath).map
      (fun f : C(I, ℝ) => originalOrdinaryPhysicalArityScale • f) = _
    exact Measure.map_map continuous_physicalArityScale_path.measurable
      measurable_originalOrdinaryTreeArityPath
  apply height_close_of_visit_end
    μ size hSize hExact A hMeas Q hWeak grid
  · intro ε η hε hη
    filter_upwards [ordinaryMatchedVisitGridTime_error_vanishes p ε η hε hη] with n hn
    apply lt_of_le_of_lt _ hn
    apply measureReal_mono
    · intro t ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, hi.trans (le_max_right _ _)⟩
    · exact measure_ne_top (μ n).toMeasure _
  · intro ε η hε hη
    filter_upwards [ordinaryMatchedVisitGridTime_error_vanishes p ε η hε hη] with n hn
    apply lt_of_le_of_lt _ hn
    apply measureReal_mono
    · intro t ht
      obtain ⟨i, hi⟩ := ht
      exact ⟨i, hi.trans (le_max_left _ _)⟩
    · exact measure_ne_top (μ n).toMeasure _

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
