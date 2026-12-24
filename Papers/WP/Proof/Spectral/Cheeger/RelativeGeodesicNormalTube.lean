import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNormalFluxErrorBound
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable

/-! Changes of the indicator across the normal fibers of a tube give a lower
bound on relative relaxed perimeter by its transverse mass. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open scoped ENNReal NNReal _root_.Topology

private theorem scaled_tube_integral_le
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {Ψ : ℝ × ℝ → X} (hΨ : Measurable Ψ) {m : ℝ≥0∞}
    {I J : Set ℝ} (hIJ : J ⊆ I)
    (harea : m • ((volume.restrict I).prod ν).map Ψ ≤ μ)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    m * (∫⁻ t, (∫⁻ s in J, g (Ψ (s, t))) ∂ν) ≤ ∫⁻ x, g x ∂μ := by
  have hmono : ((volume.restrict J).prod ν).map Ψ ≤ ((volume.restrict I).prod ν).map Ψ :=
    Measure.map_mono (Measure.prod_mono (Measure.restrict_mono hIJ le_rfl) le_rfl) hΨ
  rw [← lintegral_prod_symm' (μ := volume.restrict J) (ν := ν)
    (fun p : ℝ × ℝ => g (Ψ p)) (hg.comp hΨ), ← lintegral_map hg hΨ]
  change m • (∫⁻ x, g x ∂((volume.restrict J).prod ν).map Ψ) ≤ ∫⁻ x, g x ∂μ
  rw [← lintegral_smul_measure]
  exact lintegral_mono' ((smul_mono_right m hmono).trans harea) le_rfl

private theorem normal_tube_variation_bound
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {A : Set X} (hA : MeasurableSet A)
    {Ψ : ℝ × ℝ → X} (hΨ : Measurable Ψ) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) {m : ℝ≥0∞}
    (harea : m • ((volume.restrict (Ioc a b)).prod ν).map Ψ ≤ μ)
    (hunit : ∀ᵐ t ∂ν, LipschitzWith 1 (fun s => Ψ (s, t)))
    (hleft : ∀ᵐ t ∂ν, ∀ s ∈ Ioo a c, Ψ (s, t) ∉ A)
    (hright : ∀ᵐ t ∂ν, ∀ s ∈ Ioo c b, Ψ (s, t) ∈ A)
    {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    m * ν univ ≤
      (∫⁻ x, localSlope f x ∂μ) +
      ((ENNReal.ofReal (c - a))⁻¹ + (ENNReal.ofReal (b - c))⁻¹) *
        (∫⁻ x, ENNReal.ofReal |f x - A.indicator (fun _ => 1) x| ∂μ) := by
  let e := fun x => ENNReal.ofReal |f x - A.indicator (fun _ => 1) x|
  let kL := (ENNReal.ofReal (c - a))⁻¹
  let kR := (ENNReal.ofReal (b - c))⁻¹
  let L := fun t => ∫⁻ s in Ioo a c, e (Ψ (s, t))
  let R := fun t => ∫⁻ s in Ioo c b, e (Ψ (s, t))
  let G := fun t => ∫⁻ s in Ioc a b, localSlope f (Ψ (s, t))
  have he : Measurable e := continuous_abs.measurable.comp
    (hf.continuous.measurable.sub (measurable_const.indicator hA)) |>.ennreal_ofReal
  have hG : Measurable (localSlope f) := measurable_localSlope_of_continuous f hf.continuous
  have hLm : Measurable L := (he.comp hΨ).lintegral_prod_left'
  have hRm : Measurable R := (he.comp hΨ).lintegral_prod_left'
  have hmain : ν univ ≤ ∫⁻ t, (G t + kL * L t) + kR * R t ∂ν := by
    rw [← lintegral_one]
    apply lintegral_mono_ae
    filter_upwards [hunit, hleft, hright] with t hγ hL hR
    have ht := one_le_normal_flux_add_average_errors hf zero_lt_one hγ hac hcb
    have hLe : (∫⁻ s in Ioo a c, ENNReal.ofReal |f (Ψ (s, t))|) = L t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo a c))]
        with s hs
      simp [e, hL s hs]
    have hRe : (∫⁻ s in Ioo c b, ENNReal.ofReal |f (Ψ (s, t)) - 1|) = R t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo c b))]
        with s hs
      simp [e, hR s hs]
    simpa only [hLe, hRe, G, kL, kR, ENNReal.coe_one, one_mul] using ht
  have hktopL : kL ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne'
  have hktopR : kR ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne'
  rw [lintegral_add_right _ (hRm.const_mul kR), lintegral_add_right _ (hLm.const_mul kL),
    lintegral_const_mul' kL _ hktopL, lintegral_const_mul' kR _ hktopR] at hmain
  have hLG : (Ioo a c : Set ℝ) ⊆ Ioc a b := fun _ hp => ⟨hp.1, hp.2.le.trans hcb.le⟩
  have hRG : (Ioo c b : Set ℝ) ⊆ Ioc a b := fun _ hp => ⟨hac.trans hp.1, hp.2.le⟩
  have hg₀ : m * (∫⁻ t, G t ∂ν) ≤ ∫⁻ x, localSlope f x ∂μ :=
    scaled_tube_integral_le μ ν hΨ Subset.rfl harea hG
  have heL : m * (∫⁻ t, L t ∂ν) ≤ ∫⁻ x, e x ∂μ :=
    scaled_tube_integral_le μ ν hΨ hLG harea he
  have heR : m * (∫⁻ t, R t ∂ν) ≤ ∫⁻ x, e x ∂μ :=
    scaled_tube_integral_le μ ν hΨ hRG harea he
  have hscaled := mul_le_mul_of_nonneg_left hmain (zero_le : 0 ≤ m)
  rw [mul_add, mul_add, mul_left_comm m kL, mul_left_comm m kR] at hscaled
  exact hscaled.trans (by
    rw [add_mul, ← add_assoc]
    gcongr)

private theorem indicator_approximation_error_tendsto_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (seq : ℕ → CompactLipschitzL1 μ)
    (hconv : Tendsto (fun n => (seq n).toL1) atTop (𝓝 (indicatorConstLp 1 hA hfin (1 : ℝ)))) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |(seq n).val x - A.indicator (fun _ => 1) x| ∂μ)
      atTop (𝓝 0) := by
  let step : X → ℝ := A.indicator (fun _ => 1)
  let err (n : ℕ) := ∫⁻ x, ENNReal.ofReal |(seq n).val x - step x| ∂μ
  change Tendsto err atTop (𝓝 0)
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hconv
  have heq (n : ℕ) :
      eLpNorm (⇑(seq n).toL1 - ⇑(indicatorConstLp 1 hA hfin (1 : ℝ))) 1 μ = err n := by
    have hseqMem := (seq n).property.2.2
    have hstepMeas : AEStronglyMeasurable step μ :=
      (measurable_const.indicator hA).aestronglyMeasurable
    have he : (⇑(seq n).toL1 - ⇑(indicatorConstLp 1 hA hfin (1 : ℝ))) =ᵐ[μ]
        (seq n).val - step := hseqMem.coeFn_toLp.sub indicatorConstLp_coeFn
    rw [eLpNorm_congr_ae he, eLpNorm_one_eq_lintegral_enorm
      (hseqMem.aestronglyMeasurable.sub hstepMeas)]
    simp only [Pi.sub_apply, Real.enorm_eq_ofReal_abs, err]
  simpa only [heq] using h

/-- Area domination on a normal tube and the two trace labels imply a lower
bound on the same relative relaxed perimeter used in coarea. The bound
counts the transverse mass with the lower area density in the tube. -/
theorem normal_tube_transverse_mass_le_perimeter
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {A : Set X} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    {Ψ : ℝ × ℝ → X} (hΨ : Measurable Ψ) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) {m : ℝ≥0∞}
    (harea : m • ((volume.restrict (Ioc a b)).prod ν).map Ψ ≤ μ)
    (hunit : ∀ᵐ t ∂ν, LipschitzWith 1 (fun s => Ψ (s, t)))
    (hleft : ∀ᵐ t ∂ν, ∀ s ∈ Ioo a c, Ψ (s, t) ∉ A)
    (hright : ∀ᵐ t ∂ν, ∀ s ∈ Ioo c b, Ψ (s, t) ∈ A) :
    m * ν univ ≤ perimeter μ A hA hfin := by
  unfold perimeter totalVariation
  refine le_iInf fun seq => le_iInf fun hconv => ?_
  let err (n : ℕ) := ∫⁻ x, ENNReal.ofReal |(seq n).val x - A.indicator (fun _ => 1) x| ∂μ
  have hL1 : Tendsto err atTop (𝓝 0) :=
    indicator_approximation_error_tendsto_zero μ hA hfin seq hconv
  let v := fun n => compactLipschitzVariation μ (seq n)
  let C := (ENNReal.ofReal (c - a))⁻¹ + (ENNReal.ofReal (b - c))⁻¹
  have hC : C ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne',
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne'⟩
  obtain ⟨ns, hlim, hns⟩ := exists_seq_tendsto_liminf (f := atTop) (u := v)
  have herr := (ENNReal.Tendsto.const_mul hL1 (Or.inr hC)).comp hns
  have hlim' : Tendsto (fun n => v (ns n) + C * err (ns n)) atTop (𝓝 (liminf v atTop)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using hlim.add herr
  apply ge_of_tendsto hlim'
  refine Eventually.of_forall fun n => ?_
  obtain ⟨L, hL⟩ := (seq (ns n)).property.2.1
  exact normal_tube_variation_bound μ ν hA hΨ hac hcb harea hunit hleft hright hL

/-- The transverse mass contributions of finitely many tubes may be added
when their transported area lower bounds have sum bounded by the surface
area. This includes tubes with disjoint images. -/
theorem finite_normal_tubes_transverse_mass_le_perimeter
    {X ι : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (I : Finset ι)
    {A : Set X} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (ν : ι → Measure ℝ) (hν : ∀ i ∈ I, IsFiniteMeasure (ν i))
    (Ψ : ι → ℝ × ℝ → X) (hΨ : ∀ i ∈ I, Measurable (Ψ i))
    (a c b : ι → ℝ) (hac : ∀ i ∈ I, a i < c i) (hcb : ∀ i ∈ I, c i < b i)
    (m : ι → ℝ≥0∞)
    (harea : (∑ i ∈ I, m i • ((volume.restrict (Ioc (a i) (b i))).prod (ν i)).map (Ψ i)) ≤ μ)
    (hunit : ∀ i ∈ I, ∀ᵐ t ∂ν i, LipschitzWith 1 (fun s => Ψ i (s, t)))
    (hleft : ∀ i ∈ I, ∀ᵐ t ∂ν i, ∀ s ∈ Ioo (a i) (c i), Ψ i (s, t) ∉ A)
    (hright : ∀ i ∈ I, ∀ᵐ t ∂ν i, ∀ s ∈ Ioo (c i) (b i), Ψ i (s, t) ∈ A) :
    (∑ i ∈ I, m i * (ν i) univ) ≤ perimeter μ A hA hfin := by
  let μi (i : ι) := m i • ((volume.restrict (Ioc (a i) (b i))).prod (ν i)).map (Ψ i)
  let C (i : ι) := (ENNReal.ofReal (c i - a i))⁻¹ + (ENNReal.ofReal (b i - c i))⁻¹
  have hμi (i : ι) (hi : i ∈ I) : μi i ≤ μ :=
    (Finset.single_le_sum (fun _ _ => bot_le) hi).trans harea
  have hC : (∑ i ∈ I, C i) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hac i hi))).ne',
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hcb i hi))).ne'⟩
  unfold perimeter totalVariation
  refine le_iInf fun seq => le_iInf fun hconv => ?_
  let e (n : ℕ) (x : X) := ENNReal.ofReal |(seq n).val x - A.indicator (fun _ => 1) x|
  let err (n : ℕ) := ∫⁻ x, e n x ∂μ
  let v := fun n => compactLipschitzVariation μ (seq n)
  have hL1 : Tendsto err atTop (𝓝 0) :=
    indicator_approximation_error_tendsto_zero μ hA hfin seq hconv
  obtain ⟨ns, hlim, hns⟩ := exists_seq_tendsto_liminf (f := atTop) (u := v)
  have herr := (ENNReal.Tendsto.const_mul hL1 (Or.inr hC)).comp hns
  have hlim' : Tendsto (fun n => v (ns n) + (∑ i ∈ I, C i) * err (ns n))
      atTop (𝓝 (liminf v atTop)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using hlim.add herr
  apply ge_of_tendsto hlim'
  refine Eventually.of_forall fun n => ?_
  obtain ⟨L, hL⟩ := (seq (ns n)).property.2.1
  let sl := localSlope (seq (ns n)).val
  calc
    (∑ i ∈ I, m i * (ν i) univ) ≤
        ∑ i ∈ I, ((∫⁻ x, sl x ∂μi i) + C i * (∫⁻ x, e (ns n) x ∂μi i)) := by
      apply Finset.sum_le_sum
      intro i hi
      let : IsFiniteMeasure (ν i) := hν i hi
      exact normal_tube_variation_bound (μi i) (ν i) hA (hΨ i hi) (hac i hi) (hcb i hi)
        le_rfl (hunit i hi) (hleft i hi) (hright i hi) hL
    _ = (∫⁻ x, sl x ∂(∑ i ∈ I, μi i)) +
        ∑ i ∈ I, C i * (∫⁻ x, e (ns n) x ∂μi i) := by
      rw [Finset.sum_add_distrib, lintegral_finsetSum_measure]
    _ ≤ v (ns n) + (∑ i ∈ I, C i) * err (ns n) := by
      change _ ≤ (∫⁻ x, sl x ∂μ) + (∑ i ∈ I, C i) * err (ns n)
      rw [Finset.sum_mul]
      refine add_le_add (lintegral_mono' harea le_rfl) (Finset.sum_le_sum fun i hi => ?_)
      exact mul_le_mul_of_nonneg_left (lintegral_mono' (hμi i hi) le_rfl) zero_le

end WP.Spectral.RelativeGeodesic
