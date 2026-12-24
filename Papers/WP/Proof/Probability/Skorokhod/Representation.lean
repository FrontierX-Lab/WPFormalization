import Papers.WP.Proof.Probability.Skorokhod.ContinuityCode
import Papers.WP.Proof.Probability.Skorokhod.Quantile

/-! The exact original product-path Skorokhod law, obtained by transporting
one common real uniform variable through the continuity code. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace WP.Probability.Skorokhod

private theorem null_frontier_preimage_Iic {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂μ, ContinuousAt f x) (x : ℝ) (hNull : μ.map f {x} = 0) :
    μ (frontier (f ⁻¹' Iic x)) = 0 := by
  have hAvoid : ∀ᵐ y ∂μ, f y ≠ x := by
    rw [ae_iff]
    have hp : μ (f ⁻¹' {x}) = 0 := by
      rw [←Measure.map_apply hf (measurableSet_singleton x)]
      exact hNull
    exact measure_mono_null (fun _ hy => not_not.mp hy) hp
  have hFront : ∀ᵐ y ∂μ, y ∉ frontier (f ⁻¹' Iic x) := by
    filter_upwards [hCont,hAvoid] with y hY hy
    intro hb
    rcases lt_or_gt_of_ne hy with h | h
    · apply hb.2
      exact mem_interior_iff_mem_nhds.mpr
        ((hY.eventually (Iio_mem_nhds h)).mono fun _ hz => hz.le)
    · have hI : y ∈ interior (f ⁻¹' Iic x)ᶜ :=
        mem_interior_iff_mem_nhds.mpr
          ((hY.eventually (Ioi_mem_nhds h)).mono fun _ hz => hz.not_ge)
      rw [interior_compl] at hI
      exact hI hb.1
  rw [ae_iff] at hFront
  have hs : frontier (f ⁻¹' Iic x) ⊆ {y | ¬ y ∉ frontier (f ⁻¹' Iic x)} :=
    fun _ hy hn => hn hy
  exact measure_mono_null hs hFront

private theorem ae_quantile_mem_range {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : MeasurableEmbedding f) (μ : Measure E) [IsProbabilityMeasure μ] :
    ∀ᵐ u ∂uniformMeasure, quantile (μ.map f) u ∈ range f := by
  have hRange : ∀ᵐ x ∂μ.map f, x ∈ range f :=
    (ae_map_iff hf.measurable.aemeasurable hf.measurableSet_range).2
      (ae_of_all _ fun x => mem_range_self x)
  rw [←map_uniformMeasure_quantile (μ.map f)] at hRange
  exact (ae_map_iff (measurable_quantile _).aemeasurable hf.measurableSet_range).1 hRange

private theorem map_decoded_quantile {E : Type*} [MeasurableSpace E] [Nonempty E] {f : E → ℝ}
    (hf : MeasurableEmbedding f) (μ : Measure E) [IsProbabilityMeasure μ] :
    uniformMeasure.map (hf.invFun ∘ quantile (μ.map f)) = μ := by
  rw [←Measure.map_map hf.measurable_invFun (measurable_quantile _),map_uniformMeasure_quantile,
    Measure.map_map hf.measurable_invFun hf.measurable,hf.leftInverse_invFun.comp_eq_id,Measure.map_id]

/-- Exact simultaneous copies on the original product path, for the
entire weakly convergent sequence and without changing any marginal. -/
theorem original_skorokhod_representation {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hweak : Tendsto P atTop (𝓝 Q)) :
    ∃ R : ProbabilityMeasure ((ℕ → E) × E),
      (∀ n, R.toMeasure.map (fun x => x.1 n) = (P n).toMeasure) ∧
      R.toMeasure.map Prod.snd = Q.toMeasure ∧
      ∀ᵐ x ∂R.toMeasure, Tendsto x.1 atTop (𝓝 x.2) := by
  let := upgradeIsCompletelyMetrizable E
  let : Nonempty E := nonempty_of_isProbabilityMeasure Q.toMeasure
  obtain ⟨f,hf,hCont,hTrack⟩ := exists_continuity_code Q.toMeasure
  let p (n : ℕ) := (P n).toMeasure.map f
  let q := Q.toMeasure.map f
  let : ∀ n, IsProbabilityMeasure (p n) := fun _ => inferInstance
  let : IsProbabilityMeasure q := inferInstance
  have hAtoms : {x : ℝ | 0 < q {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
      (fun _ _ hne => disjoint_singleton.mpr hne)
  obtain ⟨D,hD,hCount,hDense⟩ := (hAtoms.dense_compl ℝ).exists_countable_dense_subset
  have hCDF (x : ℝ) (hx : x ∈ D) :
      Tendsto (fun n => cdf (p n) x) atTop (𝓝 (cdf q x)) := by
    have hx0 : q {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp (hD hx))
    have hNull := null_frontier_preimage_Iic hf.measurable hCont x hx0
    have hMass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hNull
    have hre := (ENNReal.tendsto_toReal (measure_ne_top Q.toMeasure (f ⁻¹' Iic x))).comp hMass
    simpa only [p,q,cdf_eq_real,measureReal_def,Measure.map_apply hf.measurable measurableSet_Iic,
      Function.comp_def] using hre
  have hQRange := ae_quantile_mem_range hf Q.toMeasure
  have hPRange : ∀ᵐ u ∂uniformMeasure, ∀ n, quantile (p n) u ∈ range f :=
    ae_all_iff.mpr fun n => ae_quantile_mem_range hf (P n).toMeasure
  have hConv := ae_quantile_tendsto_of_cdf p q D hCount hDense hCDF
  let J (u : ℝ) : (ℕ → E) × E :=
    (fun n => hf.invFun (quantile (p n) u),hf.invFun (quantile q u))
  have hJ : Measurable J := (measurable_pi_iff.mpr fun n =>
    hf.measurable_invFun.comp (measurable_quantile (p n))).prodMk
      (hf.measurable_invFun.comp (measurable_quantile q))
  have hInv {y : ℝ} (hy : y ∈ range f) : f (hf.invFun y) = y := by
    obtain ⟨x,rfl⟩ := hy
    rw [hf.leftInverse_invFun x]
  have hLimit : ∀ᵐ u ∂uniformMeasure, Tendsto (J u).1 atTop (𝓝 (J u).2) := by
    filter_upwards [hConv,hQRange,hPRange] with u hu hqU hpU
    apply hTrack
    have hEq : f ∘ (J u).1 = fun n => quantile (p n) u := funext fun n => hInv (hpU n)
    rw [hEq,show f (J u).2 = quantile q u from hInv hqU]
    exact hu
  let R : ProbabilityMeasure ((ℕ → E) × E) := ⟨uniformMeasure.map J,inferInstance⟩
  refine ⟨R,?_,?_,?_⟩
  · intro n
    change (uniformMeasure.map J).map (fun x : (ℕ → E) × E => x.1 n) = (P n).toMeasure
    have hCoord : Measurable (fun x : (ℕ → E) × E => x.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hCoord hJ]
    exact map_decoded_quantile hf (P n).toMeasure
  · change (uniformMeasure.map J).map Prod.snd = Q.toMeasure
    rw [Measure.map_map measurable_snd hJ]
    exact map_decoded_quantile hf Q.toMeasure
  · have hMeas : MeasurableSet {x : (ℕ → E) × E | Tendsto x.1 atTop (𝓝 x.2)} :=
      measurableSet_tendsto_fun (fun n => (measurable_pi_apply n).comp measurable_fst) measurable_snd
    exact (ae_map_iff hJ.aemeasurable hMeas).2 hLimit

end WP.Probability.Skorokhod
