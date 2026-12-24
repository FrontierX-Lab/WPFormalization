import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningScoreLawTransfer
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap
import Papers.WP.Proof.Probability.PoissonNullWindows
import Papers.WP.Proof.Probability.PoissonVoidProbability
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The first-point survival clause of (17.3) from the original spectral law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter MeasureTheory ProbabilityTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.Stage1.PruningScoreLawTransfer
open scoped NNReal ENNReal _root_.Topology

/-- The original density 2t dt has the indicated mass on a closed prefix. -/
theorem supercriticalIntensity_Iic (t : ℝ≥0) :
    supercriticalIntensity (Iic t) = ENNReal.ofReal ((t : ℝ) ^ 2) := by
  let ν := (volume : Measure ℝ).comap (fun x : ℝ≥0 => (x : ℝ))
  let f := fun x : ℝ => ENNReal.ofReal (2 * x)
  let emb : ℝ≥0 → ℝ := fun x => x
  have he : MeasurableEmbedding emb := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hpre : emb ⁻¹' Iic (t : ℝ) = Iic t := rfl
  have hν : Measure.map emb ν = (volume : Measure ℝ).restrict (Ici 0) := by
    change Measure.map emb (Measure.comap emb (volume : Measure ℝ)) = _
    rw [he.map_comap]
    congr 1
    exact Subtype.range_coe_subtype
  have hf : Measurable f := (measurable_const.mul measurable_id).ennreal_ofReal
  have hset : Iic (t : ℝ) ∩ Ici 0 = Icc 0 (t : ℝ) := by ext x; simp [and_comm]
  rw [supercriticalIntensity,withDensity_apply _ measurableSet_Iic]
  change (∫⁻ x in Iic t, f (emb x) ∂ν) = _
  rw [← hpre,← setLIntegral_map measurableSet_Iic hf he.measurable,hν,
    Measure.restrict_restrict measurableSet_Iic,hset]
  have hi : IntegrableOn (fun x : ℝ => 2 * x) (Icc 0 (t : ℝ)) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 (t : ℝ))] (fun x : ℝ => 2 * x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => mul_nonneg (by norm_num) hx.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,integral_Icc_eq_integral_Ioc]
  congr 1
  calc
    _ = ∫ x in (0 : ℝ)..(t : ℝ), 2 * x := (intervalIntegral.integral_of_le t.property).symm
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Diffuseness of the original same spectral-limit intensity. -/
theorem supercriticalIntensity_singleton (t : ℝ≥0) : supercriticalIntensity {t} = 0 := by
  let emb : ℝ≥0 → ℝ := fun x => x
  have he : MeasurableEmbedding emb := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hzero : (volume : Measure ℝ).comap emb {t} = 0 := by
    rw [Measure.comap_apply _ he.injective he.measurableSet_image' _ (measurableSet_singleton _),
      Set.image_singleton, measure_singleton]
  exact (withDensity_absolutelyContinuous _ _) hzero

/-- In the full two-sequence regime of Theorem 17.1, the original scale
escapes every bounded threshold without needing a density limit. -/
theorem supercritical_scale_tendsto_atTop (P : PsiTheory) (g n : ℕ → ℕ)
    (h : SupercriticalRegime g n) :
    Tendsto (fun i => supercriticalScale P (g i) (n i)) atTop atTop := by
  obtain ⟨hg,hfast,M,hM,hD⟩ := h
  have hn : ∀ᶠ i in atTop, 2 ≤ n i := by
    filter_upwards [hg.eventually_ge_atTop 1, hfast.eventually_ge_atTop 2] with i hi hNi
    have hg₁ : (1 : ℝ) ≤ g i := by exact_mod_cast hi
    have hS : 1 ≤ Real.sqrt (g i : ℝ) := by simpa using Real.sqrt_le_sqrt hg₁
    have hn₁ : (2 : ℝ) ≤ n i := by
      have hh := (le_div_iff₀ (zero_lt_one.trans_le hS)).mp hNi
      linarith
    exact_mod_cast hn₁
  let C := (64 * Real.pi ^ 2 * (1 + M) : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hDiverge : Tendsto (fun i : ℕ => (((n i : ℝ) / Real.sqrt (g i : ℝ)) ^ 2) / C)
      atTop atTop := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hfast).atTop_div_const hC
  have hq : Tendsto (fun i => pantsScale (g i) (n i)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hDiverge
    filter_upwards [hg.eventually_ge_atTop 1,hn,hD] with i hi hni hDi
    have hg₀ : (0 : ℝ) < g i := by exact_mod_cast (show 0 < g i by omega)
    have hDeno : (64 * Real.pi ^ 2 * ((g i : ℝ) + n i)) ≤ C * (g i : ℝ) := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_left hDi (show 0 ≤ 64 * Real.pi ^ 2 by positivity)]
    calc
      _ = (n i : ℝ) ^ 2 / (C * (g i : ℝ)) := by
        rw [div_pow, Real.sq_sqrt hg₀.le]
        field_simp [hC.ne',hg₀.ne']
      _ ≤ (n i : ℝ) ^ 2 / (64 * Real.pi ^ 2 * ((g i : ℝ) + n i)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDeno
      _ ≤ _ := WP.Spectral.pantsScale_lower _ _ hi hni
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hq' := (Real.tendsto_sqrt_atTop.comp hq).const_mul_atTop hP
  apply tendsto_atTop_mono' atTop _ hq'
  filter_upwards [hg.eventually_ge_atTop 1, hn] with i hi hni
  have hx := (dense_parameters_positive P (g i) (n i) hi hni).1
  have hm := areaMoment_two_ge_one P _ ⟨hx.1.le,hx.2⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right
    (pantsScale_positive _ _ hi hni).le hm)) (by unfold physicalP; positivity)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

private theorem source_scaled_gap_iff_void
    (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)) (i : ℕ)
    (X : G.Moduli (g i) (n i) (fun _ => 0))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface (sourceLift W (g i) (n i) (hs i) X).group)))
    (t : ℝ≥0) (ha : 0 < supercriticalScale P (g i) (n i))
    (ht : (t : ℝ) / supercriticalScale P (g i) (n i) < 1 / 4) :
    (t : ℝ) < supercriticalScale P (g i) (n i) * (literalSequence W hGraph g n hs).gap i X ↔
      (sourceScaledPoint B (literalSequence W hGraph g n hs)
        (sequenceScaledCertificates W hGraph R g n hs) i X).count ℝ≥0 (nnrealPrefixWindow t) = 0 := by
  let F := literalFamily W hGraph (g i) (n i) (hs i)
  let ξ := actualLowPoint F (R.lowCounting (g i) (n i) (hs i)) X
  let s := supercriticalScale P (g i) (n i)
  let e := scaleEnergy s (supercriticalScale_nonnegative P (g i) (n i))
  have hActual : firstGap ξ = (literalSequence W hGraph g n hs).gap i X :=
    WP.V5.Stage1.CriticalActualGap.firstGap_actual_measure
      (F.lift X).group (F.graph X) (R.lowCounting (g i) (n i) (hs i) X) hnc
  change (t : ℝ) < s * _ ↔ _
  rw [← hActual, mul_comm s, ← div_lt_iff₀ ha,
    WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void ξ _ ht]
  have he : Measurable e := (measurable_const.mul measurable_subtype_coe).subtype_mk
  have hpre : e ⁻¹' Iic t = {z : ActualOperator.LowEnergy | z.val ≤ (t : ℝ) / s} := by
    ext z
    change (⟨s * z.val, _⟩ : ℝ≥0) ≤ t ↔ _
    rw [← NNReal.coe_le_coe]
    change s * z.val ≤ (t : ℝ) ↔ _
    rw [mul_comm, ← le_div_iff₀ ha]
    rfl
  have hmeas : (sourceScaledPoint B (literalSequence W hGraph g n hs)
        (sequenceScaledCertificates W hGraph R g n hs) i X).toMeasure (Iic t) =
      ξ.toMeasure {z : ActualOperator.LowEnergy | z.val ≤ (t : ℝ) / s} := by
    change ((actualLowVariable F X).map e) (Iic t) = _
    rw [Measure.map_apply he measurableSet_Iic, hpre]
    rfl
  rw [← hmeas, ← show (nnrealPrefixWindow t).carrier = Iic t from rfl,
    PointMeasure.count_spec, Nat.cast_eq_zero]

/-- The actual first-point survival clause of (17.3) follows from (17.2),
with the same WP source and no Cheeger comparison premise. -/
theorem source_supercritical_gap_survival_of_spectrum_law
    (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i))
    (hRegime : SupercriticalRegime g n) (hNC : EventualActualNoncompact W g n hs)
    [IsFiniteMeasureOnCompacts supercriticalIntensity]
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q)
    (hlaw : LawConverges (literalSequence W hGraph g n hs).sourceMeasure
      (sourceScaledPoint B (literalSequence W hGraph g n hs)
        (sequenceScaledCertificates W hGraph R g n hs)) Q id)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun i => (literalSequence W hGraph g n hs).sourceMeasure i
      {X | t < supercriticalScale P (g i) (n i) * (literalSequence W hGraph g n hs).gap i X})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ 2))))) := by
  let S := literalSequence W hGraph g n hs
  let C := sequenceScaledCertificates W hGraph R g n hs
  let μ := S.sourceMeasure
  let Y := sourceScaledPoint B S C
  let u : ℝ≥0 := ⟨t,ht⟩
  let V : Fin 1 → RelCompactBorelWindow ℝ≥0 := fun _ => nnrealPrefixWindow u
  have hY : ∀ i, Measurable (Y i) := C.measurable
  have hprob (i : ℕ) : IsProbabilityMeasure (μ i) :=
    wpProbability_isProbabilityMeasure G (g i) (n i) (hs i) (C.positiveMass i)
  have hQ' := (poissonPointProcessLaw_allFinite_iff_relCompact _ supercriticalIntensity Q).mp hQ
  have hlimit := prefix_vector_law_of_point_law μ Y (Eventually.of_forall hprob)
    (Eventually.of_forall fun i => (hY i).aemeasurable) Q
    (fun s => poisson_pointMeasure_no_atom_at supercriticalIntensity Q hQ' s
      (supercriticalIntensity_singleton s)) hlaw (fun _ : Fin 1 => u)
  have hv := hQ' 1 V (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  let r := windowRates ℝ≥0 supercriticalIntensity V
  let Z := fun i X => windowCountVector ℝ≥0 V (Y i X)
  have hcounts : LawConverges μ Z (productPoissonMeasure r) id := by
    intro f
    have h := hlimit f
    change Tendsto (fun i => ∫ x, f (Z i x) ∂μ i) atTop
      (𝓝 (∫ x, f (windowCountVector ℝ≥0 V x) ∂(Q : Measure _))) at h
    have he := integral_map hv.aemeasurable f.continuous.aestronglyMeasurable
    rw [hv.map_eq] at he
    rw [← he] at h
    exact h
  have hZ : ∀ᶠ i in atTop, Measurable (Z i) := Eventually.of_forall fun i =>
    (Measurable.of_eval fun j => pointMeasure_vague_count_measurable (V j)).comp (hY i)
  have hvoid := poisson_void_probability_tendsto μ Z r hZ hcounts 0
  have hr : (r 0 : ℝ) = t ^ 2 := by
    change (supercriticalIntensity (Iic u)).toReal = t ^ 2
    rw [supercriticalIntensity_Iic, ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  rw [hr] at hvoid
  have hresult := (ENNReal.continuous_ofReal.tendsto _).comp hvoid
  refine hresult.congr' ?_
  filter_upwards [hNC, (supercritical_scale_tendsto_atTop P g n hRegime).eventually_gt_atTop (4*t)]
    with i hnc hA
  have hA₀ : 0 < supercriticalScale P (g i) (n i) := lt_of_le_of_lt (by positivity) hA
  have hth : t / supercriticalScale P (g i) (n i) < 1 / 4 := (div_lt_iff₀ hA₀).mpr (by linarith)
  let _ := hprob i
  change ENNReal.ofReal ((μ i).real {X | Z i X 0 = 0}) = _
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  ext X
  exact (source_scaled_gap_iff_void W hGraph R g n hs i X (hnc X) u hA₀ hth).symm

end WP.V5.Stage1.SupercriticalActualRates
