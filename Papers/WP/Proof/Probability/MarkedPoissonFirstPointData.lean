import Papers.WP.Proof.Probability.MarkedPoissonFirstIntegral
import Papers.WP.Proof.External.MarkedFirstPoint

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

theorem measurable_markedFirstArrivalDensity
    (ν : Measure ℝ≥0) (η : Measure ℕ) :
    Measurable (fun t : ℝ≥0 => ENNReal.ofReal
      (Real.exp (-((η univ).toReal * (ν (Iic t)).toReal)))) := by
  have hm : Measurable (fun t : ℝ≥0 => ν (Iic t)) :=
    (show Monotone (fun t : ℝ≥0 => ν (Iic t)) from
      fun _ _ h => measure_mono (Iic_subset_Iic.mpr h)).measurable
  exact (Real.continuous_exp.measurable.comp
    ((hm.ennreal_toReal.const_mul (η univ).toReal).neg)).ennreal_ofReal

theorem markedFirstArrivalMeasure_eq_withDensity
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν]
    (η : Measure ℕ) [IsFiniteMeasure η] :
    markedFirstArrivalMeasure ν η = (ν.prod η).withDensity
      (fun p : MarkedLengthSpace => ENNReal.ofReal
        (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal))) := by
  rw [markedFirstArrivalMeasure, prod_withDensity_left
    (measurable_markedFirstArrivalDensity ν η)]
  congr 1
  funext p
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  congr 2
  ring

theorem markedPoisson_firstArrival_hasLaw
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    HasLaw markedFirstSelector (markedFirstArrivalStateMeasure ν η) Q := by
  refine ⟨measurable_markedFirstSelector.aemeasurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_markedFirstSelector, markedFirstArrivalStateMeasure,
    lintegral_map hf markedFirstEmbed_measurable]
  have hfcomp : Measurable (fun p => f (markedFirstEmbed p)) :=
    hf.comp markedFirstEmbed_measurable
  calc
    _ = ∫⁻ ξ, markedFirstValue (fun p => f (markedFirstEmbed p)) ξ
        ∂(Q : Measure (PointMeasure MarkedLengthSpace)) := by
      apply lintegral_congr_ae
      filter_upwards [(markedPoisson_firstSelector_ae ν η hν hη Q hQ).2] with ξ hξ
      simp only [markedFirstValue, hξ.2.1, ite_false, markedFirstEmbed,
        ENNReal.coe_toNNReal hξ.2.1, Prod.mk.eta]
    _ = ∫⁻ p, f (markedFirstEmbed p) * ENNReal.ofReal
        (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) ∂ν.prod η :=
      markedPoisson_firstValue_integral ν η hν hη Q hQ _ hfcomp
    _ = _ := by
      rw [markedFirstArrivalMeasure_eq_withDensity]
      have hd : Measurable (fun p : MarkedLengthSpace => ENNReal.ofReal
          (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal))) := by
        have hm := (measurable_markedFirstArrivalDensity ν η).comp
          (show Measurable (Prod.fst : MarkedLengthSpace → ℝ≥0) from measurable_fst)
        simpa only [Function.comp_def, Measure.prod_prod, ENNReal.toReal_mul, mul_comm] using hm
      rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hd hfcomp]
      apply lintegral_congr
      intro p
      exact mul_comm _ _

/-- Complete implementation of the original first-arrival interface on the
actual vague-Borel marked point-measure space. -/
theorem markedPoissonFirstPointData : WP.External.MarkedPoissonFirstPointData := by
  constructor
  intro ν _ _ _ η _ hν hη Q hQ
  have hLaw := markedPoisson_firstArrival_hasLaw ν η hν hη Q hQ
  refine ⟨?_, markedFirstSelector, measurable_markedFirstSelector.aemeasurable,
    (markedPoisson_uniqueFirstSelector_ae ν η hν hη Q hQ).2, hLaw⟩
  rw [← hLaw.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_markedFirstSelector.aemeasurable).mpr inferInstance

end WP.Probability
