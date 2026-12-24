import Papers.WP.Proof.Local.OriginalRankPair

/-! Integrate the simultaneous comparison with its original small-angle exceptional set. -/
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

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

open private marked_sf from Papers.WP.Proof.Local.RecordedForestHeight

theorem fullRoot_probability (k : ℕ) : IsProbabilityMeasure (fullRootLaw k) := by
  let := markedForest_prob k
  let := cycle_probability (k+1)
  unfold fullRootLaw
  infer_instance

theorem portion_pair (K : Set ContourPair) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε)
    (A : ℕ) (X Y : Set ContourPair) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXY : ∀ x ∈ X, ∀ y, dist y x < ε → y ∈ Y) :
    ∀ᶠ k in atTop, retainedFraction (k + 1) A *
      ((volume : Measure I).prod (finiteConditionedForestLaw (k + 2)))
        (recodedPair k ⁻¹' X ∩ univ ×ˢ pairBudget k A K (ε / 2 / 12)) ≤
        fullRootLaw k (fullPair k ⁻¹' Y ∪ angleLoss k) := by
  filter_upwards [pair_port_comparison K hK ε hε A] with k hk
  let := markedForest_prob k
  let := marked_sf k
  let := cycle_probability (k + 1)
  have hE := ((measurable_recodedPair k) hX).inter
    (MeasurableSet.univ.prod (measurable_pairBudget k A hK (ε / 2 / 12)))
  have hn : retainedFraction (k + 1) A ≠ ∞ := by
    unfold retainedFraction
    finiteness
  have hA := ((measurable_fullPair k) hY).union (measurableSet_angleLoss k)
  rw [fullRootLaw,Measure.prod_apply hA,Measure.prod_apply_symm hE,← lintegral_const_mul' _ _ hn]
  apply lintegral_mono_ae
  filter_upwards [actual_finiteConditionedForestLaw_ae_support (k + 2),ae_all_roots k]
    with d hs hr
  by_cases hd : d ∈ pairBudget k A K (ε / 2 / 12)
  · exact le_trans (mul_le_mul_right (measure_mono (fun _ hx => hx.1)) _)
      (hk d hd hs hr X Y hXY)
  · have hh : (fun x : I => (x,d)) ⁻¹' (recodedPair k ⁻¹' X ∩
        univ ×ˢ pairBudget k A K (ε / 2 / 12)) = ∅ := by
      ext u
      exact iff_false_intro (fun h => hd h.2.2)
    rw [hh,measure_empty,mul_zero]
    exact bot_le

end WP.V5.Brownian.BC.FiniteForestCoding
