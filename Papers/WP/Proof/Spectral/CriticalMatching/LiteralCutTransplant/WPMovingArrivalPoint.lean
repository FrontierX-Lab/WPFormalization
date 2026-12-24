import Papers.WP.Proof.Probability.PointMeasureMapping
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueTails

/-! The genuine arrival-time point process of the moving spectral edge. -/

noncomputable section

set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open WP.Probability WP.V5.Spectral.HeckeScalarProof WP.V5.Task2.CriticalMoving
open scoped ENNReal NNReal _root_.Topology

private theorem edgeConstant_pos : 0 < edgeIntensityConstant := by
  unfold edgeIntensityConstant
  positivity

/-- The original change of coordinate from a positive deficit to its
unit-intensity arrival time. -/
def movingArrivalTime (x : EdgeDeficit) : ℝ≥0 :=
  ⟨edgeIntensityConstant / x.val, div_nonneg edgeConstant_pos.le x.property.le⟩

theorem movingArrivalTime_pos (x : EdgeDeficit) : 0 < movingArrivalTime x :=
  div_pos edgeConstant_pos x.property

theorem measurable_movingArrivalTime : Measurable movingArrivalTime :=
  (measurable_const.div measurable_subtype_coe).subtype_mk

private theorem movingArrivalTime_preimage_prefix (t : ℝ≥0) (ht : 0 < t) :
    movingArrivalTime ⁻¹' Iic t = {x : EdgeDeficit | edgeIntensityConstant / (t : ℝ) ≤ x.val} := by
  ext x
  change edgeIntensityConstant / x.val ≤ (t : ℝ) ↔ edgeIntensityConstant / (t : ℝ) ≤ x.val
  have ht' : 0 < (t : ℝ) := ht
  rw [div_le_iff₀ x.property, div_le_iff₀ ht', mul_comm (t : ℝ)]

private theorem movingArrivalTime_preimage_zero :
    movingArrivalTime ⁻¹' Iic (0 : ℝ≥0) = ∅ := by
  ext x
  simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
  exact (movingArrivalTime_pos x).not_ge

/-- Lebesgue intensity on the nonnegative arrival-time line. -/
def movingRateOneIntensity : Measure ℝ≥0 :=
  (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

theorem movingRateOneIntensity_prefix (t : ℝ≥0) :
    movingRateOneIntensity (Iic t) = t := by
  have hEmb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [movingRateOneIntensity, hEmb.comap_apply]
  have hImage : ((↑) : ℝ≥0 → ℝ) '' Iic t = Icc 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, ht⟩
      exact ⟨⟨x, hx⟩, ht, rfl⟩
  rw [hImage, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

private theorem movingArrival_pushIntensity_prefix (t : ℝ≥0) :
    Measure.map movingArrivalTime movingEdgeIntensity (Iic t) = t := by
  rw [Measure.map_apply measurable_movingArrivalTime measurableSet_Iic]
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · simp only [movingArrivalTime_preimage_zero, measure_empty, ENNReal.coe_zero]
  · have hκ := edgeConstant_pos
    have ht' : 0 < (t : ℝ) := ht
    rw [movingArrivalTime_preimage_prefix t ht, movingEdgeIntensity_upper_tail _ (div_pos hκ ht')]
    rw [div_div_cancel₀ hκ.ne', ENNReal.ofReal_coe_nnreal]

private theorem movingArrivalTime_injective : Function.Injective movingArrivalTime := by
  intro x y h
  have he : edgeIntensityConstant / x.val = edgeIntensityConstant / y.val :=
    congrArg Subtype.val h
  apply Subtype.ext
  have hc := (div_eq_div_iff x.property.ne' y.property.ne').mp he
  exact (mul_left_cancel₀ edgeConstant_pos.ne' hc).symm

private theorem movingArrival_pushIntensity_atomless (t : ℝ≥0) :
    Measure.map movingArrivalTime movingEdgeIntensity {t} = 0 := by
  rw [Measure.map_apply measurable_movingArrivalTime (measurableSet_singleton t)]
  rcases (movingArrivalTime ⁻¹' {t}).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h, measure_empty]
  · change movingArrivalTime x = t at hx
    have h : movingArrivalTime ⁻¹' {t} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, ← hx, movingArrivalTime_injective.eq_iff]
    rw [h]
    have hEmb : MeasurableEmbedding (Subtype.val : EdgeDeficit → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have hz : ((volume : Measure ℝ).comap (Subtype.val : EdgeDeficit → ℝ)) {x} = 0 := by
      rw [hEmb.comap_apply, Set.image_singleton]
      exact measure_singleton _
    rw [movingEdgeIntensity, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]

private theorem movingRateOneIntensity_atomless (t : ℝ≥0) :
    movingRateOneIntensity {t} = 0 := by
  have hEmb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [movingRateOneIntensity, hEmb.comap_apply, Set.image_singleton]
  exact measure_singleton _

private theorem icc_arrival_measure (μ : Measure ℝ≥0)
    (hPrefix : ∀ t : ℝ≥0, μ (Iic t) = t)
    (hNull : ∀ t : ℝ≥0, μ {t} = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    μ (Icc a b) = (b : ℝ≥0∞) - (a : ℝ≥0∞) := by
  have hset : Icc a b = Iic b \ Iio a := by
    ext t
    simp only [mem_Icc, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt]
    exact and_comm
  have hsub : Iio a ⊆ Iic b := fun _ ht => (lt_of_lt_of_le ht hab).le
  have hsmall : μ (Iio a) = a := (measure_congr (Iio_ae_eq_Iic' (hNull a))).trans (hPrefix a)
  rw [hset, measure_sdiff hsub measurableSet_Iio.nullMeasurableSet, hPrefix b, hsmall]
  rw [hsmall]
  exact ENNReal.coe_ne_top

/-- The inverse-deficit coordinate sends the original edge intensity to
unit Lebesgue intensity on its whole arrival-time carrier. -/
theorem movingEdgeIntensity_map_arrivalTime :
    Measure.map movingArrivalTime movingEdgeIntensity = movingRateOneIntensity := by
  apply Measure.ext_of_Icc'
  · intro a b hab
    rw [icc_arrival_measure _ movingArrival_pushIntensity_prefix
      movingArrival_pushIntensity_atomless hab]
    exact ((tsub_le_self : (b : ℝ≥0∞) - a ≤ b).trans_lt ENNReal.coe_lt_top).ne
  · intro a b hab
    rw [icc_arrival_measure _ movingArrival_pushIntensity_prefix
      movingArrival_pushIntensity_atomless hab,
      icc_arrival_measure _ movingRateOneIntensity_prefix movingRateOneIntensity_atomless hab]

instance : IsFiniteMeasureOnCompacts movingRateOneIntensity where
  lt_top_of_isCompact := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.bddAbove
    apply (measure_mono (show K ⊆ Iic r from hr)).trans_lt
    rw [movingRateOneIntensity_prefix]
    exact ENNReal.coe_lt_top

instance : NullSingletonClass movingRateOneIntensity :=
  ⟨movingRateOneIntensity_atomless⟩

/-- Read the actual point measure in arrival-time coordinates. Each
deficit contributes one arrival per unit of its spectral multiplicity. -/
def movingArrivalPoint (ξ : PointMeasure EdgeDeficit) : PointMeasure ℝ≥0 :=
  borelPointMeasureMap movingArrivalTime measurable_movingArrivalTime ξ

theorem measurable_movingArrivalPoint : Measurable movingArrivalPoint :=
  measurable_borelPointMeasureMap movingArrivalTime measurable_movingArrivalTime

private theorem movingArrivalPoint_toMeasure (ξ : PointMeasure EdgeDeficit)
    (hTail : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞) :
    (movingArrivalPoint ξ).toMeasure = Measure.map movingArrivalTime ξ.toMeasure := by
  apply borelPointMeasureMap_toMeasure
  intro K hK
  obtain ⟨r, hr⟩ := hK.bddAbove
  have hR : 0 < r+1 := zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)
  have hSub : K ⊆ Iic (r+1) := fun x hx => (hr hx).trans (le_add_of_nonneg_right zero_le)
  apply (measure_mono (preimage_mono hSub)).trans_lt
  rw [movingArrivalTime_preimage_prefix _ hR]
  exact hTail _ (div_pos edgeConstant_pos (show 0 < ((r+1 : ℝ≥0) : ℝ) from hR))

theorem movingArrivalPoint_prefix (ξ : PointMeasure EdgeDeficit)
    (hTail : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞)
    (t : ℝ≥0) :
    (movingArrivalPoint ξ).toMeasure (Iic t) =
      if 0 < t then ξ.toMeasure {x : EdgeDeficit | edgeIntensityConstant/(t:ℝ) ≤ x.val} else 0 := by
  rw [movingArrivalPoint_toMeasure ξ hTail,
    Measure.map_apply measurable_movingArrivalTime measurableSet_Iic]
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · simp [movingArrivalTime_preimage_zero]
  · rw [ite_eq_left ht, movingArrivalTime_preimage_prefix t ht]

/-- Unit-rate Poisson law on the actual whole arrival-time line. -/
def movingArrivalPoissonLaw : ProbabilityMeasure (PointMeasure ℝ≥0) :=
  movingEdgePoissonLaw.map movingArrivalPoint

theorem movingArrivalPoissonLaw_isPoisson :
    IsPoissonPointProcessLaw ℝ≥0 movingRateOneIntensity movingArrivalPoissonLaw := by
  have hQ := (poissonPointProcessLaw_allFinite_iff_relCompact EdgeDeficit movingEdgeIntensity
    movingEdgePoissonLaw).mpr movingEdgePoissonLaw_isPoisson
  let : IsFiniteMeasureOnCompacts (Measure.map movingArrivalTime movingEdgeIntensity) :=
    movingEdgeIntensity_map_arrivalTime.symm ▸
      inferInstanceAs (IsFiniteMeasureOnCompacts movingRateOneIntensity)
  obtain ⟨T, R, _, hLaw, hMap, hPoisson⟩ := poisson_mapping_allFinite movingEdgeIntensity
    movingEdgePoissonLaw hQ movingArrivalTime measurable_movingArrivalTime
  have hEq :
      T =ᵐ[(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit))] movingArrivalPoint := by
    filter_upwards [hMap] with ξ hξ
    apply pointMeasure_ext_toMeasure
    rw [hξ]
    symm
    apply borelPointMeasureMap_toMeasure
    intro K hK
    rw [← Measure.map_apply measurable_movingArrivalTime hK.measurableSet, ← hξ]
    exact hK.measure_lt_top
  have hR : R = movingArrivalPoissonLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hLaw.map_eq, movingArrivalPoissonLaw, movingEdgePoissonLaw.toMeasure_map]
    exact Measure.map_congr hEq
  have transfer (ν₁ ν₂ : Measure ℝ≥0) [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂]
      (h : ν₁ = ν₂) (hLaw : IsPoissonPointProcessLawAllFinite ℝ≥0 ν₁ R) :
      IsPoissonPointProcessLawAllFinite ℝ≥0 ν₂ R := by
    subst ν₂
    exact hLaw
  rw [← hR]
  exact (poissonPointProcessLaw_allFinite_iff_relCompact ℝ≥0 movingRateOneIntensity R).mp
    (transfer _ _ movingEdgeIntensity_map_arrivalTime hPoisson)

end WP.V5.Stage1.LiteralCutTransplant
