import Papers.WP.Proof.Probability.V5MeasureTotalVariation
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.SourceTarget
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.StarCarrier

/-! The identical actual finite/live/cemetery and infinite full-prefix measures,
observed before any probability-proof wrapper is constructed. No density-loss
TV, new model or limit assumption is introduced. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.MeasurePrefixTV
open Common Common.Followup GrowingPrefixTV

def infinitePrefixMeasure (θ : SpineType) (h : ℕ) : Measure (FullPrefixCarrier h) :=
  (prefixMeasure h θ.val).map (Sum.inr : PrefixData h→FullPrefixCarrier h)

def prefixEventTV (θ : SpineType) (N h : ℕ) : ℝ :=
  WP.V5.Brownian.Classical.measureTotalVariationDistance
    (finiteActualPrefixLaw θ.val N h) (infinitePrefixMeasure θ h)

def nativeEventTV (θ : SpineType) (N h : ℕ) : ℝ :=
  if 0<N then prefixEventTV θ N h else 0

/-- Probability is a theorem about the raw measure, never stored in its DATA. -/
lemma finitePrefixMeasure_probability (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    IsProbabilityMeasure (finiteActualPrefixLaw θ.val N h) :=
  finiteActualPrefixLaw_probability θ N h hN

lemma infinitePrefixMeasure_probability (θ : SpineType) (h : ℕ) :
    IsProbabilityMeasure (infinitePrefixMeasure θ h) := by
  let :=prefix_probability θ h
  unfold infinitePrefixMeasure
  infer_instance

/-- Exact old/new equality. The old side intentionally retains its original
probability-wrapper DATA; this bridge is not an association endpoint. -/
lemma prefixEventTV_eq_old (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    prefixEventTV θ N h=prefixTV θ N hN h := rfl

lemma nativeEventTV_eq_old (θ : SpineType) (N h : ℕ) :
    nativeEventTV θ N h=nativePrefixTV θ N h := rfl

/-- Original Y.4, in the identical raw actual-measure representation. -/
theorem actual_prefix_tv_identity (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    prefixEventTV θ N h=
      1-∫ p,(min (prefixRNDensity θ.val N h p) 1).toReal ∂prefixMeasure h θ.val := by
  rw [prefixEventTV_eq_old θ N h hN]
  exact actual_prefix_tv_expectation_identity θ N hN h

/-- Whole original Y.1 with the same universal constant and original native N.
No initial-type sequence, monotonicity or eventually positive depth is assumed. -/
theorem actual_growing_prefix_comparison :
    ∃ C : ℝ,0<C ∧
      (∀ θ : SpineType,∀ δ : ℝ,0<δ → δ≤1 →
        Filter.limsup (fun N=>nativeEventTV θ N (floorSqrtDepth δ N)) atTop≤C*δ) ∧
      (∀ θ : SpineType,∀ h : ℕ→ℕ,
        Tendsto (fun N=>(h N:ℝ)/Real.sqrt (N:ℝ)) atTop (𝓝 0) →
          Tendsto (fun N=>nativeEventTV θ N (h N)) atTop (𝓝 0)) := by
  simpa only [nativeEventTV_eq_old] using actual_native_growing_prefix_comparison

open VertexRoot (halfType)
open SourceConstruction (strictLaw strictLaw_cylinders)

/-- Equation (Y.4) as the exact event-supremum distance between the
original finite marked-tree prefix and the original strict BC trajectory
prefix. The expectation is taken directly on the strict trajectory. -/
theorem actual_prefix_tv_identity_on_strict_source (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    WP.V5.Brownian.Classical.measureTotalVariationDistance
      ((fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h))
      ((strictLaw θ).map (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h))) =
      1 - ∫ w, (min (prefixRNDensity θ.val N h (takePrefix h w.val)) 1).toReal ∂strictLaw θ := by
  let S : ClassicalSpineSource θ := ⟨strictLaw θ, inferInstance, strictLaw_cylinders θ⟩
  have hInfinite : (infinitePrefixProbability θ h).toMeasure =
      (strictLaw θ).map (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)) :=
    infinitePrefixProbability_original_source θ S h
  have hTV : WP.V5.Brownian.Classical.measureTotalVariationDistance
      ((fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h))
      ((strictLaw θ).map (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h))) =
      prefixEventTV θ N h := by
    rw [← finitePrefixProbability_original_pushforward θ N h hN,← hInfinite]
    rfl
  have hF : Measurable (fun p => (min (prefixRNDensity θ.val N h p) 1).toReal) :=
    ENNReal.measurable_toReal.comp ((measurable_prefixRNDensity θ.val N h).min measurable_const)
  have hInt := integral_map (μ := strictLaw θ)
    (measurable_spinePrefix θ h).aemeasurable hF.aestronglyMeasurable
  rw [strictLaw_cylinders θ h] at hInt
  rw [hTV,actual_prefix_tv_identity θ N h hN,hInt]

private theorem halfType_strict_prefix_probability (h : ℕ) :
    (infinitePrefixProbability halfType h).toMeasure =
      (strictLaw halfType).map (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)) := by
  let S : ClassicalSpineSource halfType :=
    ⟨strictLaw halfType, inferInstance, strictLaw_cylinders halfType⟩
  exact infinitePrefixProbability_original_source halfType S h

private theorem halfType_fixed_depth_TV (h : ℕ) :
    Tendsto (positiveSizeTV halfType (fun _ => h)) atTop (𝓝 0) := by
  apply growing_prefix_TV_tendsto_zero
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 2)).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using (tendsto_const_nhds (x := (h : ℝ))).mul hpow

/-- At each fixed original angular depth the conditioned finite marked law
converges in total variation to the concrete strict half-type trajectory
used by the original Kesten identification. The finite early-tip outcome
remains part of the observed prefix carrier. -/
theorem actual_conditioned_halfType_prefix_TV_to_strict (h : ℕ) :
    Tendsto (fun n : ℕ => WP.V5.Brownian.Classical.measureTotalVariationDistance
      ((fixedSizeMarkedTreeMeasure halfType.val (n + 1)).map (actualPrefixCode h))
      ((strictLaw halfType).map
        (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)))) atTop (𝓝 0) := by
  have hEq :
      (fun n : ℕ => WP.V5.Brownian.Classical.measureTotalVariationDistance
        ((fixedSizeMarkedTreeMeasure halfType.val (n + 1)).map (actualPrefixCode h))
        ((strictLaw halfType).map
          (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h)))) =
        positiveSizeTV halfType (fun _ => h) := by
    funext n
    rw [← finitePrefixProbability_original_pushforward halfType (n + 1) h (by omega),
      ← halfType_strict_prefix_probability h]
    rfl
  rw [hEq]
  exact halfType_fixed_depth_TV h

/-- The original fixed marked angular cylinder probabilities converge on
the same concrete strict source, including the literal complete side trees
recorded by the prefix. -/
theorem actual_conditioned_halfType_cylinder_probabilities_to_strict (h : ℕ)
    (A : Set (FullPrefixCarrier h)) (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ => ((fixedSizeMarkedTreeMeasure halfType.val (n + 1)).map
      (actualPrefixCode h)).real A) atTop
      (𝓝 (((strictLaw halfType).map
        (fun w => (Sum.inr (takePrefix h w.val) : FullPrefixCarrier h))).real A)) := by
  have hTV := halfType_fixed_depth_TV h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [((Metric.tendsto_nhds.mp hTV) ε hε)] with n hn
  have hN : 0 < n + 1 := by omega
  have hBound := RootTV.abs_event_difference_le_common
    (finitePrefixProbability halfType (n + 1) hN h) (infinitePrefixProbability halfType h)
    (fullPrefixCommon halfType.val (n + 1) h)
    (fullPrefixCommon_le_finite halfType (n + 1) hN h)
    (fullPrefixCommon_le_infinite halfType (n + 1) h) A hA
  have hCommon : 1 - (fullPrefixCommon halfType.val (n + 1) h).real univ =
      prefixTV halfType (n + 1) hN h := by
    rw [measureReal_def,fullPrefixCommon_mass,GrowingPrefixTV.actual_prefix_tv_identity]
  rw [finitePrefixProbability_original_pushforward halfType (n + 1) h hN,
    halfType_strict_prefix_probability h, hCommon] at hBound
  have hSmall : prefixTV halfType (n + 1) hN h < ε := by
    change dist (prefixTV halfType (n + 1) hN h) 0 < ε at hn
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (prefixTV_bounds_common halfType (n + 1) hN h).1] at hn
  rw [Real.dist_eq]
  exact hBound.trans_lt hSmall

end WP.V5.Brownian.BC.MeasurePrefixTV
