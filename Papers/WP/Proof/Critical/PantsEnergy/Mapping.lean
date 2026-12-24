import Papers.WP.Proof.Critical.PantsEnergy.Chart
import Papers.WP.Proof.Probability.PointMeasureDilation
import Papers.WP.Proof.Probability.PointMeasureRestriction

/-! Genuine pushforward of Radon counting measures by the literal energy
homeomorphism, and its ordinary PPP mapping property. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.PantsEnergy
open Set MeasureTheory ProbabilityTheory WP.Probability
open WP.V5.Task2.CriticalMoving
open scoped Topology NNReal ENNReal CompactlySupported

def energyPointMeasure (ξ : PointMeasure ℝ≥0) : PointMeasure ActualOperator.LowEnergy where
  toMeasure := ξ.toMeasure.map energyHomeomorph
  locallyFinite := by
    constructor
    intro x
    obtain ⟨U,hU,hfin⟩ := ξ.locallyFinite.finiteAtNhds (energyHomeomorph.symm x)
    refine ⟨energyHomeomorph.symm ⁻¹' U,
      energyHomeomorph.symm.continuous.continuousAt hU,?_⟩
    rw [energyHomeomorph.measurableEmbedding.map_apply]
    simpa only [← Set.preimage_comp,Homeomorph.symm_comp_self,Set.preimage_id] using hfin
  regular := by
    exact Measure.Regular.map energyHomeomorph
  integerOnRelCompact := by
    intro B hB hc
    rw [energyHomeomorph.measurableEmbedding.map_apply]
    apply ξ.integerOnRelCompact _ (hB.preimage energyHomeomorph.continuous.measurable)
    rw [← energyHomeomorph.preimage_closure]
    exact energyHomeomorph.isCompact_preimage.mpr hc

lemma energyPointMeasure_integral (ξ : PointMeasure ℝ≥0)
    (f : C_c(ActualOperator.LowEnergy,ℝ)) :
    (∫ x,f x ∂(energyPointMeasure ξ).toMeasure)=
      ∫ x,(f.comp energyHomeomorph.toCocompactMap) x ∂ξ.toMeasure :=
  integral_map energyHomeomorph.continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable

lemma energyPointMeasure_continuous : Continuous energyPointMeasure := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  simp only [Function.comp_def,energyPointMeasure_integral]
  exact pointMeasure_vague_test_continuous (f.comp energyHomeomorph.toCocompactMap)

def energyWindowPreimage (B : RelCompactBorelWindow ActualOperator.LowEnergy) :
    RelCompactBorelWindow ℝ≥0 where
  carrier := energyHomeomorph ⁻¹' B.carrier
  measurableSet := B.measurableSet.preimage energyHomeomorph.continuous.measurable
  compactClosure := by
    rw [← energyHomeomorph.preimage_closure]
    exact energyHomeomorph.isCompact_preimage.mpr B.compactClosure

lemma energyPointMeasure_count (ξ : PointMeasure ℝ≥0)
    (B : RelCompactBorelWindow ActualOperator.LowEnergy) :
    (energyPointMeasure ξ).count _ B=ξ.count _ (energyWindowPreimage B) := by
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec,← PointMeasure.count_spec]
  exact energyHomeomorph.measurableEmbedding.map_apply _ _

def energyPointLaw (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) :
    ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy) :=
  Q.map energyPointMeasure

instance energyPush_finiteOnCompacts (ν : Measure ℝ≥0) [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (ν.map energyHomeomorph) :=
  Measure.IsFiniteMeasureOnCompacts.map ν energyHomeomorph

lemma energyPointLaw_isPoisson (ν : Measure ℝ≥0) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 ν Q) :
    IsPoissonPointProcessLaw ActualOperator.LowEnergy (ν.map energyHomeomorph)
      (energyPointLaw Q) := by
  intro d B hd
  let C : Fin d → RelCompactBorelWindow ℝ≥0 := fun i => energyWindowPreimage (B i)
  have hC : DisjointWindows ℝ≥0 C := fun _ _ hij => (hd hij).preimage _
  have h := hQ d C hC
  have hr : windowRates ℝ≥0 ν C=
      windowRates ActualOperator.LowEnergy (ν.map energyHomeomorph) B := by
    funext i
    change (ν (energyHomeomorph ⁻¹' (B i).carrier)).toNNReal=_
    rw [windowRates,energyHomeomorph.measurableEmbedding.map_apply]
  have he : windowCountVector ActualOperator.LowEnergy B ∘ energyPointMeasure=
      windowCountVector ℝ≥0 C := by
    funext ξ i
    exact energyPointMeasure_count ξ (B i)
  let _ : LocallyCompactSpace ActualOperator.LowEnergy :=
    energyHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have hm : Measurable (windowCountVector ActualOperator.LowEnergy B) :=
    Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (B i))
  refine ⟨hm.aemeasurable,?_⟩
  change ((Q : Measure (PointMeasure ℝ≥0)).map energyPointMeasure).map
    (windowCountVector ActualOperator.LowEnergy B)=_
  rw [Measure.map_map hm energyPointMeasure_continuous.measurable,he,h.map_eq,hr]

end WP.V5.Stage1.PantsEnergy
