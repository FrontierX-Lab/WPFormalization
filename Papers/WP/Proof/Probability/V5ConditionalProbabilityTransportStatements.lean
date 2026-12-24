import Papers.WP.Proof.Probability.PointMeasureCountReconstruction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.WP.Proof.Probability.V5ProbabilityTransportStatements
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic

/-!
Task2 supplement for v5:ext:bp-probability-transport, appSa:187--194,221--226.
The conditioning parameter is an arbitrary measurable space. Conditional laws
are actual Markov kernels on the closed unit interval, not unspecified CDFs.
The proofs use the literal inverse CDF and Mathlib conditional kernels,
with joint-law preservation on the underlying measurable spaces.
-/

noncomputable section
namespace WP.V5.Brownian.Classical.ConditionalTransport
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual real-valued probability corresponding to an interval-valued kernel.
The existing Brownian classical uniform law is used as the common limit. -/
def realLaw (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) : ProbabilityMeasure ℝ :=
  (q ω).toProbabilityMeasure.map ((↑) : I → ℝ)

/-- Literal left generalized inverse, now on the complete lattice [0,1].
At u=0 its value is 0. This endpoint is null for the actual uniform measure. -/
def quantile (q : Kernel Ω I) (ω : Ω) (u : I) : I :=
  sInf {t : I | (u : ℝ) ≤ (q ω).real (Iic t)}

/-- Uniform CDF defect on [0,1], defined from actual local probabilities.
All values lie in [0,1] for a Markov kernel. -/
def cdfDefect (q : Kernel Ω I) (ω : Ω) : ℝ :=
  sSup {r : ℝ | ∃ t : I, r = |(q ω).real (Iic t) - (t : ℝ)|}

/-- Conditional mass of quantile displacements of at least epsilon.
This is a number in ENNReal rather than a possibly nonintegrable signed integral. -/
def conditionalBadMass (q : Kernel Ω I) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (volume : Measure I) {u | ε ≤ |(quantile q ω u : ℝ) - (u : ℝ)|}

/-- Convergence of random conditional laws to the actual uniform law IN
PROBABILITY for the existing weak topology on real probability measures.
The conditioning probability spaces may vary with n. -/
def WeakInProbabilityToUniform {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)]
    (P : (n : ℕ) → Measure (Ωs n))
    (q : (n : ℕ) → Kernel (Ωs n) I) [∀ n, IsMarkovKernel (q n)] : Prop :=
  ∀ V ∈ 𝓝 uniformUnitInterval,
    Tendsto (fun n => P n {ω | realLaw (q n) ω ∉ V}) atTop (𝓝 0)

/-- Every real probability obtained here is supported on the same actual [0,1]. -/
theorem realLaw_supported (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) :
    (realLaw q ω).toMeasure (Icc (0 : ℝ) 1) = 1 := by
  rw [realLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtype_coe measurableSet_Icc]
  have he : ((↑) : I → ℝ) ⁻¹' Icc 0 1 = univ := by
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    exact x.property
  rw [he,measure_univ]

/-- Kernel measurability agrees with Borel measurability for the actual weak
probability-measure topology; no Borel instance is postulated by definition. -/
theorem measurable_realLaw (q : Kernel Ω I) [IsMarkovKernel q] :
    Measurable[‹MeasurableSpace Ω›, borel (ProbabilityMeasure ℝ)] (realLaw q) := by
  let _ : MeasurableSpace (ProbabilityMeasure I) := borel _
  let _ : BorelSpace (ProbabilityMeasure I) := ⟨rfl⟩
  let _ : MeasurableSpace (ProbabilityMeasure ℝ) := borel _
  let _ : BorelSpace (ProbabilityMeasure ℝ) := ⟨rfl⟩
  let eval (μ : ProbabilityMeasure I) (f : BoundedContinuousFunction I ℝ) := ∫ u, f u ∂μ.toMeasure
  have hTop : (inferInstance : TopologicalSpace (ProbabilityMeasure I)) =
      TopologicalSpace.induced eval inferInstance := by
    apply le_antisymm <;> apply continuous_id_iff_le.mp
    · apply continuous_induced_rng.mpr
      exact continuous_pi ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    · apply (@ProbabilityMeasure.continuous_iff_forall_continuous_integral I _ _ _
        (ProbabilityMeasure I) (TopologicalSpace.induced eval inferInstance) id).mpr
      intro f
      let _ : TopologicalSpace (ProbabilityMeasure I) := TopologicalSpace.induced eval inferInstance
      exact (continuous_apply f).comp (continuous_induced_dom (f := eval))
  have hProb : Measurable (fun ω => (q ω).toProbabilityMeasure) := by
    apply WP.Probability.CountReconstruction.measurable_of_induced_pi eval hTop
    intro f
    exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := q)).measurable
  exact (ProbabilityMeasure.continuous_map continuous_subtype_val).measurable.comp hProb

private theorem cdf_realLaw (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) (t : I) :
    cdf (realLaw q ω).toMeasure (t : ℝ) = (q ω).real (Iic t) := by
  rw [cdf_eq_real,measureReal_def,realLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  rfl

/-- The interval generalized inverse agrees with the original real inverse
under its actual support identification. -/
theorem quantile_eq_real_quantile (q : Kernel Ω I) [IsMarkovKernel q]
    (ω : Ω) (u : I) :
    (quantile q ω u : ℝ) = unitIntervalQuantile (realLaw q ω) (u : ℝ) := by
  have hSupport := realLaw_supported q ω
  let r := unitIntervalQuantile (realLaw q ω) (u : ℝ)
  obtain ⟨hr,hCDF⟩ := unitIntervalQuantile_spec (realLaw q ω) hSupport (u : ℝ) u.property.2
  let a : I := ⟨r,hr⟩
  have he : quantile q ω u = a := by
    apply le_antisymm
    · unfold quantile
      apply sInf_le
      change (u : ℝ) ≤ (q ω).real (Iic a)
      rw [← cdf_realLaw q ω a]
      exact hCDF
    · unfold quantile
      apply le_sInf
      intro t ht
      change (a : ℝ) ≤ (t : ℝ)
      apply (unitIntervalQuantile_le_iff (realLaw q ω) hSupport u.property.2 t.property).mpr
      rw [cdf_realLaw]
      exact ht
  exact congrArg Subtype.val he

/-- The original quantile sampler is jointly measurable in both variables. -/
theorem measurable_quantile (q : Kernel Ω I) [IsMarkovKernel q] :
    Measurable (fun p : Ω × I => quantile q p.1 p.2) := by
  apply measurable_of_Iic
  intro t
  have hs : (fun p : Ω × I => quantile q p.1 p.2) ⁻¹' Iic t =
      {p | (p.2 : ℝ) ≤ (q p.1).real (Iic t)} := by
    ext p
    change ((quantile q p.1 p.2 : I) : ℝ) ≤ (t : ℝ) ↔ (p.2 : ℝ) ≤ (q p.1).real (Iic t)
    rw [quantile_eq_real_quantile, unitIntervalQuantile_le_iff (realLaw q p.1)
      (realLaw_supported q p.1) p.2.property.2 t.property, cdf_realLaw]
  rw [hs]
  exact measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    ((q.measurable_coe measurableSet_Iic).ennreal_toReal.comp measurable_fst)

/-- Under the actual uniform sample the conditional inverse has the actual
target kernel law on the original interval. -/
theorem quantile_hasLaw (q : Kernel Ω I) [IsMarkovKernel q] (ω : Ω) :
    HasLaw (quantile q ω) (q ω) (volume : Measure I) := by
  let val : I → ℝ := Subtype.val
  let f := unitIntervalQuantile (realLaw q ω)
  have hQ : Measurable (quantile q ω) :=
    (measurable_quantile q).comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableEmbedding val := unitInterval.measurableEmbedding_coe
  have hVol : Measure.map val (volume : Measure I) = uniformUnitInterval.toMeasure :=
    unitInterval.measurePreserving_coe.map_eq
  have hLaw := unitIntervalQuantile_hasLaw (realLaw q ω) (realLaw_supported q ω)
  have hF : AEMeasurable f ((volume : Measure I).map val) := hVol.symm ▸ hLaw.aemeasurable
  refine ⟨hQ.aemeasurable, hm.map_injective ?_⟩
  calc
    _ = (volume : Measure I).map (val ∘ quantile q ω) := Measure.map_map hm.measurable hQ
    _ = (volume : Measure I).map (f ∘ val) := by
      congr 1
      funext x
      exact quantile_eq_real_quantile q ω x
    _ = ((volume : Measure I).map val).map f :=
      (AEMeasurable.map_map_of_aemeasurable hF hm.measurable.aemeasurable).symm
    _ = (q ω).map val := by
      rw [hVol, hLaw.map_eq, realLaw, ProbabilityMeasure.toMeasure_map]
      rfl

/-- The sup-CDF statistic is genuinely measurable, not an arbitrary random norm. -/
theorem measurable_cdfDefect (q : Kernel Ω I) [IsMarkovKernel q] :
    Measurable (cdfDefect q) := by
  classical
  let J := {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1}
  let val (r : J) : I := ⟨(r.val : ℝ), r.property⟩
  let err (ω : Ω) (t : I) := |(q ω).real (Iic t) - (t : ℝ)|
  let j0 : J := ⟨0, by norm_num⟩
  let j1 : J := ⟨1, by norm_num⟩
  have hj0 : val j0 = 0 := Subtype.ext (by norm_num [val, j0])
  have hj1 : val j1 = 1 := Subtype.ext (by norm_num [val, j1])
  have hB (ω : Ω) : BddAbove (range (err ω)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h₀ : 0 ≤ (q ω).real (Iic t) := ENNReal.toReal_nonneg
    have h₁ : (q ω).real (Iic t) ≤ 1 := by
      calc
        _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) prob_le_one
        _ = _ := ENNReal.toReal_one
    exact abs_le.mpr ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
  have hWitness (ω : Ω) (a : ℝ) (t : I) (ht : a < err ω t) :
      ∃ r : J, a < err ω (val r) := by
    by_cases h0 : t = 0
    · exact ⟨j0, by simpa only [hj0, ← h0] using ht⟩
    by_cases h1 : t = 1
    · exact ⟨j1, by simpa only [hj1, ← h1] using ht⟩
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
      (fun h => h0 (Subtype.ext h.symm))
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
      (fun h => h1 (Subtype.ext h))
    rcases lt_abs.mp ht with htP | htN
    · obtain ⟨r, htr, hr⟩ := exists_rat_btwn (lt_min h1'
        (show (t : ℝ) < (q ω).real (Iic t) - a by linarith))
      let j : J := ⟨r, ⟨(h0'.trans htr).le, (hr.trans_le (min_le_left _ _)).le⟩⟩
      have hCmp : (q ω).real (Iic t) ≤ (q ω).real (Iic (val j)) :=
        measureReal_mono (Iic_subset_Iic.mpr htr.le)
      refine ⟨j, lt_abs.mpr (Or.inl ?_)⟩
      have hrt : (val j : ℝ) < (q ω).real (Iic t) - a := hr.trans_le (min_le_right _ _)
      linarith
    · obtain ⟨r, hr, hrt⟩ := exists_rat_btwn (max_lt h0'
        (show (q ω).real (Iic t) + a < (t : ℝ) by linarith))
      let j : J := ⟨r, ⟨((le_max_left _ _).trans hr.le), (hrt.trans h1').le⟩⟩
      have hCmp : (q ω).real (Iic (val j)) ≤ (q ω).real (Iic t) :=
        measureReal_mono (Iic_subset_Iic.mpr hrt.le)
      refine ⟨j, lt_abs.mpr (Or.inr ?_)⟩
      have hrj : (q ω).real (Iic t) + a < (val j : ℝ) := (le_max_right _ _).trans_lt hr
      linarith
  apply measurable_of_Ioi
  intro a
  have hEq : cdfDefect q ⁻¹' Ioi a = ⋃ r : J, {ω | a < err ω (val r)} := by
    ext ω
    change a < sSup {r : ℝ | ∃ t : I, r = err ω t} ↔
      ω ∈ ⋃ r : J, {ω | a < err ω (val r)}
    have hRange : {r : ℝ | ∃ t : I, r = err ω t} = range (err ω) := by
      ext r
      simp only [mem_ofPred_eq, mem_range, eq_comm]
    rw [hRange, mem_iUnion]
    constructor
    · intro h
      obtain ⟨x, ⟨t, rfl⟩, htx⟩ := exists_lt_of_lt_csSup (range_nonempty (err ω)) h
      exact hWitness ω a t htx
    · rintro ⟨r, hr⟩
      exact hr.trans_le (le_csSup (hB ω) ⟨val r, rfl⟩)
  rw [hEq]
  apply MeasurableSet.iUnion
  intro r
  exact measurableSet_lt measurable_const ((continuous_abs.measurable).comp
    ((q.measurable_coe measurableSet_Iic).ennreal_toReal.sub measurable_const))

/-- The conditional bad-pair mass is measurable in the conditioning parameter. -/
theorem measurable_conditionalBadMass (q : Kernel Ω I) [IsMarkovKernel q] (ε : ℝ) :
    Measurable (conditionalBadMass q ε) := by
  let Bad : Set (Ω × I) := {p | ε ≤ |(quantile q p.1 p.2 : ℝ) - (p.2 : ℝ)|}
  have hB : MeasurableSet Bad := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_subtype_coe.comp (measurable_quantile q)).sub
      (measurable_subtype_coe.comp measurable_snd)))
  exact measurable_measure_prodMk_left (ν := (volume : Measure I)) hB

/-- A deterministic bound between the literal inverse-CDF displacement and the
same literal CDF defect. No new probability law or coupling is assumed here. -/
theorem quantile_displacement_le_cdfDefect (q : Kernel Ω I) [IsMarkovKernel q]
    (ω : Ω) (u : I) :
    |(quantile q ω u : ℝ) - (u : ℝ)| ≤ cdfDefect q ω := by
  let D := cdfDefect q ω
  have hD (t : I) : |(q ω).real (Iic t) - (t : ℝ)| ≤ D := by
    change _ ≤ sSup {r : ℝ | ∃ s : I, r = |(q ω).real (Iic s) - (s : ℝ)|}
    refine le_csSup ?_ ⟨t,rfl⟩
    refine ⟨1,?_⟩
    rintro x ⟨s,rfl⟩
    have hq₀ : 0 ≤ (q ω).real (Iic s) := ENNReal.toReal_nonneg
    have hq₁ : (q ω).real (Iic s) ≤ 1 := by
      calc
        _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) prob_le_one
        _ = _ := ENNReal.toReal_one
    exact abs_le.mpr ⟨by linarith [s.property.2],by linarith [s.property.1]⟩
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD u)
  rw [quantile_eq_real_quantile]
  let a := unitIntervalQuantile (realLaw q ω) (u : ℝ)
  have hSupport := realLaw_supported q ω
  obtain ⟨ha,hFa⟩ := unitIntervalQuantile_spec (realLaw q ω) hSupport (u : ℝ) u.property.2
  have hBound : |cdf (realLaw q ω).toMeasure a - a| ≤ D := by
    rw [show cdf (realLaw q ω).toMeasure a = (q ω).real (Iic (⟨a,ha⟩ : I)) from
      cdf_realLaw q ω (⟨a,ha⟩ : I)]
    exact hD ⟨a,ha⟩
  have hL : -D ≤ a - (u : ℝ) := by
    change (u : ℝ) ≤ cdf (realLaw q ω).toMeasure a at hFa
    linarith [(abs_le.mp hBound).2]
  have hU : a - (u : ℝ) ≤ D := by
    by_cases ht : (u : ℝ) + D ≤ 1
    · have hb : (u : ℝ) + D ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg u.property.1 hD₀,ht⟩
      let b : I := ⟨(u : ℝ) + D,hb⟩
      have h := hD b
      rw [← cdf_realLaw q ω b] at h
      change |cdf (realLaw q ω).toMeasure ((u : ℝ) + D) - ((u : ℝ) + D)| ≤ D at h
      have he := (unitIntervalQuantile_le_iff (realLaw q ω) hSupport u.property.2 hb).mpr
        (by linarith [(abs_le.mp h).1])
      change a ≤ (u : ℝ) + D at he
      linarith
    · have ha₁ : a ≤ 1 := ha.2
      linarith [lt_of_not_ge ht]
  exact abs_le.mpr ⟨hL,hU⟩

/-- The random-law convergence hypothesis can equivalently be read using the
actual Levy--Prokhorov distance. This supplies a metric interpretation without
choosing an unrelated metric on the weak probability space. -/
theorem weak_probability_iff_levyProkhorov {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)]
    (P : (n : ℕ) → Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (q : (n : ℕ) → Kernel (Ωs n) I) [∀ n, IsMarkovKernel (q n)] :
    WeakInProbabilityToUniform P q ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P n {ω | ε ≤ levyProkhorovDist
          (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure}) atTop (𝓝 0) := by
  let homeo := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  constructor
  · intro h ε hε
    let V := homeo ⁻¹' Metric.ball (homeo uniformUnitInterval) ε
    have hV : V ∈ 𝓝 uniformUnitInterval :=
      homeo.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    convert h V hV using 1
    funext n
    congr 1
    ext ω
    change ε ≤ levyProkhorovDist (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure ↔
      ¬ levyProkhorovDist (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure < ε
    exact not_lt.symm
  · intro h V hV
    have hB : homeo.symm ⁻¹' V ∈ 𝓝 (homeo uniformUnitInterval) :=
      homeo.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [Homeomorph.symm_apply_apply] using hV)
    obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hB
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    change ε ≤ levyProkhorovDist (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure
    apply le_of_not_gt
    intro hClose
    apply hω
    have hMem := hSub (show homeo (realLaw (q n) ω) ∈
      Metric.ball (homeo uniformUnitInterval) ε from hClose)
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hMem

/-- Random conditional weak convergence IN PROBABILITY gives uniform CDF
convergence in probability. Quantile displacements converge in probability on
the actual product extension. Their conditional bad-pair masses also converge
in probability, as required by the later conditional Prokhorov application. -/
theorem random_conditional_quantile_convergence {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)]
    (P : (n : ℕ) → Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (q : (n : ℕ) → Kernel (Ωs n) I) [∀ n, IsMarkovKernel (q n)]
    (hweak : WeakInProbabilityToUniform P q) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ cdfDefect (q n) ω}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((P n).prod (volume : Measure I))
        {p | ε ≤ |(quantile (q n) p.1 p.2 : ℝ) - (p.2 : ℝ)|}) atTop (𝓝 0)) ∧
    (∀ ε η : ℝ, 0 < ε → 0 < η →
      Tendsto (fun n => P n {ω |
        ENNReal.ofReal η ≤ conditionalBadMass (q n) ε ω}) atTop (𝓝 0)) := by
  have hMetric := (weak_probability_iff_levyProkhorov P q).mp hweak
  have hCDF (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {ω | ε ≤ cdfDefect (q n) ω}) atTop (𝓝 0) := by
    let homeo := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
    have nearUniform : ∃ δ > 0, ∀ n ω,
        levyProkhorovDist (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure < δ →
          cdfDefect (q n) ω < ε := by
      by_contra! hFail
      choose n ω hClose hLarge using fun k : ℕ => hFail (1 / ((k : ℝ) + 1)) (by positivity)
      let μ (k : ℕ) := realLaw (q (n k)) (ω k)
      have hM : Tendsto (fun k => homeo (μ k)) atTop (𝓝 (homeo uniformUnitInterval)) := by
        apply Metric.tendsto_nhds.mpr
        intro r hr
        have hRadius := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr
        filter_upwards [hRadius] with k hk
        exact (hClose k).trans hk
      have hLim : Tendsto μ atTop (𝓝 uniformUnitInterval) := by
        simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
          (homeo.symm.continuous.tendsto (homeo uniformUnitInterval)).comp hM
      have hε' : 0 < ε / 2 := by positivity
      have hConv := (uniform_cdf_quantile_convergence μ
        (fun k => realLaw_supported (q (n k)) (ω k)) hLim).1 (ε / 2) hε'
      obtain ⟨k,hk⟩ := hConv.exists
      have hBound : cdfDefect (q (n k)) (ω k) ≤ ε / 2 := by
        apply csSup_le
        · exact ⟨_, ⟨(0 : I), rfl⟩⟩
        · rintro _ ⟨t,rfl⟩
          rw [← cdf_realLaw]
          exact (hk (t : ℝ) t.property).le
      linarith [hLarge k]
    obtain ⟨δ,hδ,hControl⟩ := nearUniform
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hMetric δ hδ)
      (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    change δ ≤ levyProkhorovDist (realLaw (q n) ω).toMeasure uniformUnitInterval.toMeasure
    exact le_of_not_gt (fun h => (not_lt_of_ge hω) (hControl n ω h))
  refine ⟨hCDF, ?_, ?_⟩
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCDF ε hε)
      (fun _ => bot_le)
    intro n
    let bad : Set (Ωs n) := {ω | ε ≤ cdfDefect (q n) ω}
    have hsub : {p : Ωs n × I | ε ≤ |(quantile (q n) p.1 p.2 : ℝ) - (p.2 : ℝ)|} ⊆
        bad ×ˢ (univ : Set I) := by
      intro p hp
      exact ⟨(show ε ≤ _ from hp).trans (quantile_displacement_le_cdfDefect (q n) p.1 p.2),
        mem_univ _⟩
    simpa only [bad, Measure.prod_prod, measure_univ, mul_one] using
      (measure_mono (μ := (P n).prod (volume : Measure I)) hsub)
  · intro ε η hε hη
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCDF ε hε)
      (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    change ε ≤ cdfDefect (q n) ω
    by_contra! hlt
    have hEmpty : {u : I | ε ≤ |(quantile (q n) ω u : ℝ) - (u : ℝ)|} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact (not_le_of_gt hlt) ((show ε ≤ _ from hu).trans
        (quantile_displacement_le_cdfDefect (q n) ω u))
    have hMass : conditionalBadMass (q n) ε ω = 0 := by
      rw [conditionalBadMass, hEmpty, measure_empty]
    have hPos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
    exact (not_le_of_gt hPos) (hMass ▸ hω)

section ConditionalResampling
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Literal conditional resampling measure on (U,Y): first use the ACTUAL uniform
U, let T be the inverse CDF of the original T marginal, then use Mathlib's actual
parameter-measurable conditional kernel for Y given (omega,T).
Measurability/normalization is a theorem, not a new field of this definition. -/
def resamplingMeasure (ρ : Kernel Ω (I × Y)) [IsMarkovKernel ρ] (ω : Ω) : Measure (I × Y) :=
  (volume : Measure I).bind (fun u =>
    (ρ.condKernel (ω, quantile ρ.fst ω u)).map (fun y => (u, y)))

/-- A measurable Markov kernel for the literal resampling construction.
Its exact conditional rectangle formula, uniform U marginal and original (T,Y)
joint law all hold for the SAME kernel. The conclusion is not an assumed field. -/
theorem conditional_resampling_kernel (ρ : Kernel Ω (I × Y)) [IsMarkovKernel ρ] :
    ∃ R : Kernel Ω (I × Y),
      IsMarkovKernel R ∧
      (∀ ω, R ω = resamplingMeasure ρ ω) ∧
      R.fst = Kernel.const Ω (volume : Measure I) ∧
      (∀ ω (A : Set I) (B : Set Y), MeasurableSet A → MeasurableSet B →
        R ω (A ×ˢ B) = ∫⁻ u in A, ρ.condKernel (ω, quantile ρ.fst ω u) B) ∧
      (∀ ω, (R ω).map (fun p => (quantile ρ.fst ω p.1, p.2)) = ρ ω) ∧
      (∀ P : ProbabilityMeasure Ω,
        (P.toMeasure ⊗ₘ R).map
          (fun p => (p.1, (quantile ρ.fst p.1 p.2.1, p.2.2))) =
            P.toMeasure ⊗ₘ ρ) := by
  let liftQuantile (p : Ω × I) := (p.1, quantile ρ.fst p.1 p.2)
  have hLift : Measurable liftQuantile := measurable_fst.prodMk (measurable_quantile ρ.fst)
  let η := ρ.condKernel.comap liftQuantile hLift
  let κ := Kernel.const Ω (volume : Measure I)
  let R := κ ⊗ₖ η
  have hEta (ω : Ω) (u : I) : η (ω, u) = ρ.condKernel (ω, quantile ρ.fst ω u) := by
    exact Kernel.comap_apply ρ.condKernel hLift (ω, u)
  have hQuantile (ω : Ω) : Measurable (quantile ρ.fst ω) :=
    (measurable_quantile ρ.fst).comp (measurable_const.prodMk measurable_id)
  have hMap (ω : Ω) : Measurable (fun p : I × Y => (quantile ρ.fst ω p.1, p.2)) :=
    ((hQuantile ω).comp measurable_fst).prodMk measurable_snd
  have hPush (ω : Ω) : (R ω).map (fun p => (quantile ρ.fst ω p.1, p.2)) = ρ ω := by
    ext A hA
    have hTest : Measurable fun t : I => ρ.condKernel (ω, t) (Prod.mk t ⁻¹' A) :=
      Kernel.measurable_kernel_prodMk_left' hA ω
    change ((κ ⊗ₖ η) ω).map _ A = ρ ω A
    rw [Measure.map_apply (hMap ω) hA, Kernel.compProd_apply (hMap ω hA) κ η]
    simp only [κ, Kernel.const_apply]
    simp_rw [hEta]
    calc
      _ = ∫⁻ t, ρ.condKernel (ω, t) (Prod.mk t ⁻¹' A) ∂(ρ.fst ω) := by
        rw [← (quantile_hasLaw ρ.fst ω).map_eq, lintegral_map hTest (hQuantile ω)]
        rfl
      _ = _ := by
        rw [← Kernel.compProd_apply hA, ρ.disintegrate ρ.condKernel]
  refine ⟨R, inferInstance, ?_, Kernel.fst_compProd κ η, ?_, hPush, ?_⟩
  · intro ω
    have hFamily : Measurable fun u : I => (η (ω, u)).map (Prod.mk u) := by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      simp_rw [Measure.map_apply measurable_prodMk_left hA]
      exact Kernel.measurable_kernel_prodMk_left' hA ω
    ext A hA
    change (κ ⊗ₖ η) ω A = _
    rw [Kernel.compProd_apply hA κ η, resamplingMeasure]
    simp only [κ, Kernel.const_apply]
    simp_rw [← hEta, Measure.bind_apply hA hFamily.aemeasurable,
      Measure.map_apply measurable_prodMk_left hA]
  · intro ω A B hA hB
    change (κ ⊗ₖ η) ω (A ×ˢ B) = _
    rw [Kernel.compProd_apply_prod hA hB]
    simp only [κ, Kernel.const_apply]
    simp_rw [hEta]
  · intro P
    have hAll : Measurable (fun p : Ω × (I × Y) =>
        (p.1, (quantile ρ.fst p.1 p.2.1, p.2.2))) :=
      measurable_fst.prodMk (((measurable_quantile ρ.fst).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    ext A hA
    rw [Measure.map_apply hAll hA, Measure.compProd_apply (hAll hA),
      Measure.compProd_apply hA]
    congr with ω
    rw [← hPush ω, Measure.map_apply (hMap ω) (measurable_prodMk_left hA)]
    rfl

end ConditionalResampling

/-- Full random-conditional construction used by appSa:187--194. For every n,
R_n is the same measurable resampling kernel in the conditional distribution,
joint-law preservation, uniform marginal and displacement statements. Neither
weak convergence nor joint-law preservation is replaced by an explicit premise
about a hypothetical desired coupling. The later metric/area comparison remains
an application on the actual geometric objects, using finite_measure_transport_prokhorov. -/
theorem conditional_resampling_convergence {Ωs Ys : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MeasurableSpace (Ys n)]
    [∀ n, StandardBorelSpace (Ys n)] [∀ n, Nonempty (Ys n)]
    (P : (n : ℕ) → Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (ρ : (n : ℕ) → Kernel (Ωs n) (I × Ys n)) [∀ n, IsMarkovKernel (ρ n)]
    (hweak : WeakInProbabilityToUniform P (fun n => (ρ n).fst)) :
    ∃ R : (n : ℕ) → Kernel (Ωs n) (I × Ys n),
      (∀ n, IsMarkovKernel (R n)) ∧
      (∀ n ω, R n ω = resamplingMeasure (ρ n) ω) ∧
      (∀ n, (R n).fst = Kernel.const (Ωs n) (volume : Measure I)) ∧
      (∀ n ω (A : Set I) (B : Set (Ys n)), MeasurableSet A → MeasurableSet B →
        R n ω (A ×ˢ B) =
          ∫⁻ u in A, (ρ n).condKernel (ω, quantile (ρ n).fst ω u) B) ∧
      (∀ n ω, (R n ω).map
        (fun p => (quantile (ρ n).fst ω p.1, p.2)) = ρ n ω) ∧
      (∀ n, (P n ⊗ₘ R n).map
        (fun p => (p.1, (quantile (ρ n).fst p.1 p.2.1, p.2.2))) = P n ⊗ₘ ρ n) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P n {ω | ε ≤ cdfDefect (ρ n).fst ω}) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (P n ⊗ₘ R n)
          {p | ε ≤ |(quantile (ρ n).fst p.1 p.2.1 : ℝ) - (p.2.1 : ℝ)|})
          atTop (𝓝 0)) ∧
      (∀ ε η : ℝ, 0 < ε → 0 < η →
        Tendsto (fun n => P n {ω |
          ENNReal.ofReal η ≤ conditionalBadMass (ρ n).fst ε ω}) atTop (𝓝 0)) := by
  choose R hMarkov hLiteral hFst hRect hPush hJoint using
    (fun n => conditional_resampling_kernel (ρ n))
  let _ : ∀ n, IsMarkovKernel (R n) := hMarkov
  obtain ⟨hCDF, _, hBadMass⟩ :=
    random_conditional_quantile_convergence P (fun n => (ρ n).fst) hweak
  refine ⟨R,hMarkov,hLiteral,hFst,hRect,hPush,?_,hCDF,?_,hBadMass⟩
  · intro n
    exact hJoint n (P n).toProbabilityMeasure
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCDF ε hε)
      (fun _ => bot_le)
    intro n
    let bad : Set (Ωs n) := {ω | ε ≤ cdfDefect (ρ n).fst ω}
    have hbad : MeasurableSet bad :=
      measurableSet_le measurable_const (measurable_cdfDefect (ρ n).fst)
    have hsub : {p : Ωs n × (I × Ys n) |
          ε ≤ |(quantile (ρ n).fst p.1 p.2.1 : ℝ) - (p.2.1 : ℝ)|} ⊆
        bad ×ˢ (univ : Set (I × Ys n)) := by
      intro p hp
      exact ⟨(show ε ≤ _ from hp).trans
        (quantile_displacement_le_cdfDefect (ρ n).fst p.1 p.2.1), mem_univ _⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.compProd_apply_prod hbad MeasurableSet.univ]
    simp only [measure_univ, lintegral_const, one_mul]
    exact Measure.restrict_apply_univ _

/-- The final conditional transport step of appSa:221--226. The expected
conditional mass of bad pairs tends to zero in the SAME actual ambient metric
spaces. Markov's inequality and the finite-measure coupling criterion then give
Prokhorov convergence IN PROBABILITY. Total masses need not be normalized to one;
exact marginals provide equal finite masses. The second-countability hypothesis
ensures the ordinary Borel measurability needed for random metric-space laws. -/
theorem conditional_transport_prokhorov_in_probability {Ωs Es : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MetricSpace (Es n)]
    [∀ n, SecondCountableTopology (Es n)]
    [∀ n, MeasurableSpace (Es n)] [∀ n, BorelSpace (Es n)]
    (P : (n : ℕ) → Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (μ ν : (n : ℕ) → Kernel (Ωs n) (Es n))
    (γ : (n : ℕ) → Kernel (Ωs n) (Es n × Es n)) [∀ n, IsFiniteKernel (γ n)]
    (hfst : ∀ n, (γ n).fst = μ n) (hsnd : ∀ n, (γ n).snd = ν n)
    (hbad : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ∫⁻ ω, γ n ω {p | ε < dist p.1 p.2} ∂P n)
        atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω |
        ε ≤ levyProkhorovDist (μ n ω) (ν n ω)}) atTop (𝓝 0) := by
  intro ε hε
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrlt : r < ε := by dsimp [r]; linarith
  let c := ENNReal.ofReal r
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let Bad (n : ℕ) : Set (Es n × Es n) := {p | r < dist p.1 p.2}
  let mass (n : ℕ) (ω : Ωs n) := γ n ω (Bad n)
  have hM (n : ℕ) : Measurable (mass n) :=
    (γ n).measurable_coe (measurableSet_lt measurable_const measurable_dist)
  have hSmall : Tendsto (fun n => (∫⁻ ω, mass n ω ∂P n) / c) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.div_const (hbad r hr) (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
    (Eventually.of_forall fun _ => bot_le) ?_
  apply Eventually.of_forall
  intro n
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (hM n).aemeasurable hc hct)
  intro ω hω
  change c ≤ mass n ω
  by_contra! hMass
  have hF : (γ n ω).map Prod.fst = μ n ω := by rw [← Kernel.fst_apply,hfst]
  have hS : (γ n ω).map Prod.snd = ν n ω := by rw [← Kernel.snd_apply,hsnd]
  let _ : IsFiniteMeasure (μ n ω) := by rw [← hF]; infer_instance
  let _ : IsFiniteMeasure (ν n ω) := by rw [← hS]; infer_instance
  have hLP := finite_measure_transport_prokhorov (μ n ω) (ν n ω) (γ n ω) hF hS r hr hMass.le
  exact (not_lt_of_ge (show ε ≤ levyProkhorovDist (μ n ω) (ν n ω) from hω)) (hLP.trans_lt hrlt)

end WP.V5.Brownian.Classical.ConditionalTransport
