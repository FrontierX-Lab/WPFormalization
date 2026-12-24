import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourSignedLabelModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRawCodingLimit
import Papers.WP.Proof.Probability.V5TruncatedDistanceStability.WeakStability

/-! The small-angle cutoff transfers weak convergence of the continuous
signed-label interpolation together with the height to the original raw coding. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling RawOrdinaryContour
open WP.Probability WP.Probability.TruncatedDistanceStability

local instance labelWeakPathMeasurable : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance labelWeakPathBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

private theorem originalContourAngleCutoff_le_halfPi (n : ℕ) (hn : 0 < n) :
    originalContourAngleCutoff n ≤ Real.pi / 2 := by
  unfold originalContourAngleCutoff
  have hRealN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCube : (2 : ℝ) ≤ ((n : ℝ) + 1)^3 := calc
    2 ≤ (2 : ℝ)^3 := by norm_num
    _ ≤ ((n : ℝ) + 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hCube

/-- Under the original fixed-leaf probabilities, replacing the exact raw
fixed-vertex labels by their continuous interpolation costs vanishing
distance in the actual label space. -/
theorem actual_raw_label_interpolation_error_probability (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => (strictFiniteBCTreeLaw (k + 1)).real {t | ε ≤
      dist (ofContinuous (continuousActualOrdinaryLabelPath (k + 1) t))
        (actualScaledLabels (k + 1) t)}) atTop (𝓝 0) := by
  let m (k : ℕ) := strictFiniteBCTreeLaw (k + 1)
  have hSmall := original_fixedSize_small_angle_vanishes.comp (tendsto_add_atTop_nat 1)
  have hRate := (original_signed_label_cutoff_scale_vanishes.const_mul (5 : ℝ)).comp
    (tendsto_add_atTop_nat 1)
  rw [mul_zero] at hRate
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [(tendsto_order.mp hSmall).2 η hη, (tendsto_order.mp hRate).2 ε hε]
    with k hSmall' hRate'
  let N := k + 1
  let ν := m k
  let _ : IsProbabilityMeasure ν := actual_strict_finite_probability N (Nat.succ_pos k)
  let a := originalContourAngleCutoff N
  let E : Set (StrictFiniteTree 0) := Subtype.val ⁻¹' originalContourSmallAngleEvent a
  let S : Set (StrictFiniteTree 0) := {t | t.val.1.numLeaves ≠ N}
  have hS : ν.real S = 0 := by
    rw [measureReal_def, ae_iff.mp (strict_bc_tree_ae_actual_size N (Nat.succ_pos k)),
      ENNReal.toReal_zero]
  have hEn : ν.real E < η := by
    have ha : MeasurableSet (originalContourSmallAngleEvent a) :=
      measurableSet_originalContourSmallAngleEvent _
    rw [measureReal_def, ← Measure.map_apply measurable_subtype_coe ha]
    change ((strictFiniteBCTreeLaw N).map Subtype.val (originalContourSmallAngleEvent a)).toReal < η
    rw [strictFiniteBCTreeLaw_map_val N (Nat.succ_pos k)]
    exact hSmall'
  have hEF : {t | ε ≤ dist (ofContinuous (continuousActualOrdinaryLabelPath N t))
      (actualScaledLabels N t)} ⊆ E ∪ S := by
    intro t h
    by_contra hz
    have hSize : t.val.1.numLeaves = N := by
      by_contra h'
      exact hz (Or.inr h')
    have ht : t.val ∉ originalContourSmallAngleEvent a := fun h' => hz (Or.inl h')
    have hh := actual_raw_label_interpolation_error_le_of_smallAngles N t hSize a
      (originalContourAngleCutoff_pos N)
      (originalContourAngleCutoff_le_halfPi N (Nat.succ_pos k)) ht
    exact (not_le_of_gt (hh.trans_lt hRate')) h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hu := measureReal_union_le (μ := ν) E S
  have hμ := measureReal_mono (μ := ν) hEF
  linarith

/-- Joint convergence of the continuous height and continuous signed
interpolation supplies joint convergence on the exact raw coding space. -/
theorem actual_rawCoding_weak_of_interpolated_height_label
    (Q : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)))
    (hWeak : Tendsto (fun k : ℕ => (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map
      (fun t => (finiteNormalizedContourHeight t.val, continuousActualOrdinaryLabelPath (k + 1) t)))
      atTop (𝓝 Q)) :
    Tendsto (fun k : ℕ => (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map
      (actualRawCodingObservation (k + 1))) atTop
      (𝓝 (Q.map (fun p => (p.1, ofContinuous p.2)))) := by
  let μ (k : ℕ) := strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)
  let A (k : ℕ) (t : StrictFiniteTree 0) :=
    (finiteNormalizedContourHeight t.val, continuousActualOrdinaryLabelPath (k + 1) t)
  let Y (k : ℕ) := actualRawCodingObservation (k + 1)
  let f (p : C(I, ℝ) × C(I, ℝ)) : OriginalRawCodingObservation := (p.1, ofContinuous p.2)
  let X (k : ℕ) := f ∘ A k
  have hA (k : ℕ) : AEMeasurable (A k) (μ k).toMeasure :=
    ((measurable_finiteNormalizedContourHeight.comp measurable_subtype_coe).prodMk
      (measurable_continuousActualOrdinaryLabelPath (k + 1))).aemeasurable
  have hf : Continuous f := continuous_fst.prodMk (continuous_ofContinuous.comp continuous_snd)
  have hX (k : ℕ) : AEMeasurable (X k) (μ k).toMeasure := hf.measurable.comp_aemeasurable (hA k)
  have hY (k : ℕ) : AEMeasurable (Y k) (μ k).toMeasure :=
    (measurable_actualRawCodingObservation (k + 1)).aemeasurable
  have hQMap : Q.map id = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    simp
  have hLawA : LawConverges (fun n => (μ n).toMeasure) A Q.toMeasure id := by
    apply (lawConverges_iff_tendstoInDistribution _ A _ id hA aemeasurable_id).mpr
    refine ⟨hA, aemeasurable_id, ?_⟩
    change Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 (Q.map id))
    rwa [hQMap]
  have hLawX : LawConverges (fun n => (μ n).toMeasure) X Q.toMeasure f :=
    lawConverges_continuous_comp _ _ _ _ _ hf hLawA
  let D (k : ℕ) (t : StrictFiniteTree 0) :=
    dist (ofContinuous (continuousActualOrdinaryLabelPath (k + 1) t)) (actualScaledLabels (k + 1) t)
  have hD (k : ℕ) : AEMeasurable (D k) (μ k).toMeasure :=
    ((continuous_ofContinuous.measurable.comp (measurable_continuousActualOrdinaryLabelPath _)).dist
      (measurable_actualScaledLabels _)).aemeasurable
  let R (k : ℕ) (t : StrictFiniteTree 0) := min 1 (D k t)
  have hR (k : ℕ) : Integrable (R k) (μ k).toMeasure := by
    apply Integrable.of_bound (aemeasurable_const.min (hD k)).aestronglyMeasurable 1
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (show 0 ≤ R k t from le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
  have hMean : Tendsto (fun k => ∫ t, R k t ∂(μ k).toMeasure) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hSmall := (tendsto_order.mp (actual_raw_label_interpolation_error_probability
      (ε / 3) (by positivity))).2 (ε / 3) (by positivity)
    filter_upwards [hSmall] with k hk
    let B : Set (StrictFiniteTree 0) := {t | ε / 3 ≤ D k t}
    have hB : NullMeasurableSet B (μ k).toMeasure :=
      nullMeasurableSet_le aemeasurable_const (hD k)
    have hBound := integral_abs_le_of_small_exception (μ k).toMeasure (R k) (hR k)
      B hB 1 (ε / 3) (by positivity)
      (fun t => by
        rw [abs_of_nonneg (show 0 ≤ R k t from le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
      (fun t ht => by
        rw [abs_of_nonneg (show 0 ≤ R k t from le_min zero_le_one dist_nonneg)]
        exact (min_le_right _ _).trans (le_of_lt (lt_of_not_ge ht)))
    rw [Real.dist_eq, sub_zero]
    change (μ k).toMeasure.real B < ε / 3 at hk
    linarith
  have hXY (k : ℕ) (t : StrictFiniteTree 0) : min 1 (dist (X k t) (Y k t)) ≤ R k t := by
    change min 1 (dist (finiteNormalizedContourHeight t.val,
      ofContinuous (continuousActualOrdinaryLabelPath (k + 1) t))
      (finiteNormalizedContourHeight t.val, actualScaledLabels (k + 1) t)) ≤ _
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, R, D, le_refl]
  have hLawY := lawConverges_of_expected_truncated_distance (fun n => (μ n).toMeasure) X Y
    Q.toMeasure f hX hY hf.measurable.aemeasurable R hR hXY hMean hLawX
  exact ((lawConverges_iff_tendstoInDistribution _ Y _ f hY hf.measurable.aemeasurable).mp
    hLawY).tendsto

end WP.V5.Brownian.BC
