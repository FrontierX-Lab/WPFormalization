import Papers.WP.Proof.Probability.FiniteSampleFirstValue
import Papers.WP.Proof.Probability.PoissonizedMinimumIntegral
import Papers.WP.Proof.Probability.FinitePoissonDiffuseTime

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

@[simp] theorem markedFirstValue_empty (f : MarkedLengthSpace → ℝ≥0∞) :
    markedFirstValue f emptyPointMeasure = 0 := by
  simp only [markedFirstValue, markedFirstSelector,
    markedFirstTime_eq_top_of_zero (emptyPointMeasure : PointMeasure MarkedLengthSpace) rfl, ite_true]

/-- Exact first-arrival integration for a finite Poisson iid sample, including
zero rate. The empty configuration contributes zero. -/
theorem finitePoissonPointMeasureLaw_first_integral
    (r : ℝ≥0) (P : ProbabilityMeasure MarkedLengthSpace)
    (hP : ∀ t : ℝ≥0, (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0)
    (f : MarkedLengthSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, markedFirstValue f ξ
      ∂(finitePoissonPointMeasureLaw r P : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ p, f p * (r : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(r : ℝ) *
          (P {q : MarkedLengthSpace | q.1 ≤ p.1}).toReal)) ∂(P : Measure MarkedLengthSpace) := by
  change (∫⁻ ξ, markedFirstValue f ξ ∂(poissonMeasure r).bind
    (fun n => (finiteSampleLaw P n : Measure (PointMeasure MarkedLengthSpace)))) = _
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    (measurable_markedFirstValue hf).aemeasurable, lintegral_countable']
  have hsamp (n : ℕ) :
      (∫⁻ ξ, markedFirstValue f ξ ∂(finiteSampleLaw P n : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ x, ∑ i : Fin n, sampleMinimumWeight Prod.fst f i x
        ∂Measure.pi (fun _ : Fin n => (P : Measure MarkedLengthSpace)) := by
    cases n with
    | zero =>
      rw [finiteSampleLaw_zero, lintegral_dirac' _ (measurable_markedFirstValue hf)]
      simp
    | succ n =>
      change (∫⁻ ξ, markedFirstValue f ξ
        ∂(Measure.pi (fun _ : Fin (n + 1) => (P : Measure MarkedLengthSpace))).map
          finiteSamplePointMeasure) = _
      rw [lintegral_map (measurable_markedFirstValue hf)
        (finiteSamplePointMeasure_continuous (n + 1)).measurable]
      apply lintegral_congr_ae
      exact (finiteSample_time_pairwise_ae P hP (n + 1)).mono fun x hx =>
        finiteSample_firstValue_eq_sum x hx f
  simp_rw [hsamp]
  conv_lhs => arg 1; ext n; rw [mul_comm]
  exact poissonized_minimum_integral (P : Measure MarkedLengthSpace) measurable_fst hf r

/-- The exact first-arrival density for an arbitrary finite intensity with
diffuse time projection. The zero intensity is included. -/
theorem finiteIntensityPoissonLaw_first_integral
    (ν : Measure MarkedLengthSpace) [IsFiniteMeasure ν]
    (hν : ∀ t : ℝ≥0, ν ({t} ×ˢ univ) = 0)
    (f : MarkedLengthSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, markedFirstValue f ξ
      ∂(finiteIntensityPoissonLaw ν : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ p, f p * ENNReal.ofReal
        (Real.exp (-(ν (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) ∂ν := by
  by_cases hzero : ν univ = 0
  · have hv : ν = 0 := Measure.measure_univ_eq_zero.mp hzero
    rw [finiteIntensityPoissonLaw, dite_eq_left hzero]
    change (∫⁻ ξ, markedFirstValue f ξ ∂Measure.dirac emptyPointMeasure) = _
    rw [lintegral_dirac' _ (measurable_markedFirstValue hf)]
    simp [hv]
  let P := normalizedFiniteIntensity ν hzero
  have hP (t : ℝ≥0) : (P : Measure MarkedLengthSpace) ({t} ×ˢ univ) = 0 := by
    change ((ν univ)⁻¹ • ν) ({t} ×ˢ univ) = 0
    simp [Measure.smul_apply, hν]
  rw [finiteIntensityPoissonLaw, dite_eq_right hzero,
    finitePoissonPointMeasureLaw_first_integral _ _ hP f hf]
  have he (p : MarkedLengthSpace) :
      ((ν univ).toNNReal : ℝ) * (P {q : MarkedLengthSpace | q.1 ≤ p.1}).toReal =
        (ν (Iic p.1 ×ˢ (univ : Set ℕ))).toReal := by
    have hset : {q : MarkedLengthSpace | q.1 ≤ p.1} = Iic p.1 ×ˢ (univ : Set ℕ) := by
      ext q; simp
    rw [hset]
    change ((ν univ).toNNReal : ℝ) * (((ν univ)⁻¹ • ν) _).toReal = _
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.coe_toNNReal_eq_toReal]
    have hn : (ν univ).toReal ≠ 0 := (ENNReal.toReal_pos hzero (measure_ne_top _ _)).ne'
    field_simp
  simp_rw [neg_mul, he]
  change (∫⁻ p, f p * ((ν univ).toNNReal : ℝ≥0∞) *
    ENNReal.ofReal (Real.exp (-(ν (Iic p.1 ×ˢ (univ : Set ℕ))).toReal))
      ∂((ν univ)⁻¹ • ν)) = _
  rw [lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hzero)]
  apply lintegral_congr
  intro p
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
  calc
    _ = f p * ((ν univ)⁻¹ * ν univ) *
      ENNReal.ofReal (Real.exp (-(ν (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hzero (measure_ne_top _ _), mul_one]

end WP.Probability
