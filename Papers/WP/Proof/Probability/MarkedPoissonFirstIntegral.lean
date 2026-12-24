import Papers.WP.Proof.Probability.MarkedPoissonUniqueFirst
import Papers.WP.Proof.Probability.MarkedFirstRestriction
import Papers.WP.Proof.Probability.FinitePoissonFirstIntegral

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

theorem markedPoisson_firstValue_prefix_integral
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q)
    (T : ℝ≥0) (f : MarkedLengthSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, markedFirstValue ((Iic T ×ˢ (univ : Set ℕ)).indicator f) ξ
      ∂(Q : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ p in Iic T ×ˢ (univ : Set ℕ), f p * ENNReal.ofReal
        (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) ∂ν.prod η := by
  let A : Set MarkedLengthSpace := Iic T ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  let νA := (ν.prod η).restrict A
  let : IsFiniteMeasure νA := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (window_measure_lt_top ℝ≥0 ν (nnrealPrefixWindow T)) (measure_lt_top η univ)
  have hd (t : ℝ≥0) : νA ({t} ×ˢ univ) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ (ν.prod η) ({t} ×ˢ (univ : Set ℕ)) := Measure.restrict_le_self _
      _ = 0 := by rw [Measure.prod_prod, measure_singleton, zero_mul]
  have he := poissonPointProcessLaw_eq_finiteIntensityPoissonLaw νA
    (pointMeasureRestrictionLaw A hA Q)
    (pointMeasureRestrictionLaw_isPoisson (ν.prod η) Q hQ A hA)
  have hv : (∫⁻ ξ, markedFirstValue f (pointMeasureRestrict A hA ξ)
      ∂(Q : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ p, f p * ENNReal.ofReal
        (Real.exp (-(νA (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) ∂νA := by
    rw [← lintegral_map (measurable_markedFirstValue hf) (measurable_pointMeasureRestrict A hA)]
    change (∫⁻ ξ, markedFirstValue f ξ
      ∂(pointMeasureRestrictionLaw A hA Q : Measure (PointMeasure MarkedLengthSpace))) = _
    rw [he]
    exact finiteIntensityPoissonLaw_first_integral νA hd f hf
  calc
    _ = ∫⁻ ξ, markedFirstValue f (pointMeasureRestrict A hA ξ)
        ∂(Q : Measure (PointMeasure MarkedLengthSpace)) := by
      apply lintegral_congr_ae
      exact (markedPoisson_uniqueFirstSelector_ae ν η hν hη Q hQ).2.mono fun ξ hξ =>
        (markedFirstValue_restrict_prefix_eq ξ hξ.1 hξ.2 T f).symm
    _ = _ := hv.trans (by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with p hp
      have hsub : Iic p.1 ×ˢ (univ : Set ℕ) ⊆ A :=
        Set.prod_mono (Iic_subset_Iic.mpr hp.1) (Subset.refl _)
      change f p * ENNReal.ofReal (Real.exp
        (-(((ν.prod η).restrict A) (Iic p.1 ×ˢ univ)).toReal)) = _
      rw [Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ),
        inter_eq_left.mpr hsub])

theorem iSup_natPrefix_indicator (f : MarkedLengthSpace → ℝ≥0∞) (p : MarkedLengthSpace) :
    (⨆ n : ℕ, (Iic (n : ℝ≥0) ×ˢ (univ : Set ℕ)).indicator f p) = f p := by
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hp : p.1 ≤ (n : ℝ≥0) <;> simp [hp]
  · obtain ⟨n, hn⟩ := exists_nat_ge p.1
    apply le_iSup_of_le n
    simp [hn]

theorem monotone_natPrefix_indicator (f : MarkedLengthSpace → ℝ≥0∞) :
    Monotone (fun n : ℕ => (Iic (n : ℝ≥0) ×ˢ (univ : Set ℕ)).indicator f) := by
  intro i j hij p
  by_cases hp : p.1 ≤ (i : ℝ≥0)
  · have hj : p.1 ≤ (j : ℝ≥0) := hp.trans (Nat.cast_le.mpr hij)
    simp [hp, hj]
  · simp [Set.indicator_apply, hp]

/-- Exact first-arrival integration for the original infinite-time marked PPP.
No absolute continuity of the time intensity with Lebesgue measure is used. -/
theorem markedPoisson_firstValue_integral
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q)
    (f : MarkedLengthSpace → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, markedFirstValue f ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace))) =
      ∫⁻ p, f p * ENNReal.ofReal
        (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal)) ∂ν.prod η := by
  let g (n : ℕ) := (Iic (n : ℝ≥0) ×ˢ (univ : Set ℕ)).indicator f
  have hg (n : ℕ) : Measurable (g n) := hf.indicator (measurableSet_Iic.prod MeasurableSet.univ)
  have hsup (ξ : PointMeasure MarkedLengthSpace) :
      (⨆ n, markedFirstValue (g n) ξ) = markedFirstValue f ξ := by
    by_cases ht : (markedFirstSelector ξ).1 = ∞
    · simp [markedFirstValue, ht]
    · simpa only [markedFirstValue, ht, ite_false, g] using
        iSup_natPrefix_indicator f ((markedFirstSelector ξ).1.toNNReal, (markedFirstSelector ξ).2)
  have hmono : Monotone (fun n => markedFirstValue (g n)) := by
    intro i j hij ξ
    by_cases ht : (markedFirstSelector ξ).1 = ∞
    · simp [markedFirstValue, ht]
    · simpa only [markedFirstValue, ht, ite_false] using
        monotone_natPrefix_indicator f hij
          ((markedFirstSelector ξ).1.toNNReal, (markedFirstSelector ξ).2)
  simp_rw [← hsup]
  rw [lintegral_iSup (fun n => measurable_markedFirstValue (hg n)) hmono]
  simp_rw [g, markedPoisson_firstValue_prefix_integral ν η hν hη Q hQ _ f hf]
  let w (p : MarkedLengthSpace) := f p * ENNReal.ofReal
    (Real.exp (-((ν.prod η) (Iic p.1 ×ˢ (univ : Set ℕ))).toReal))
  have hw : Measurable w := by
    apply hf.mul
    apply Measurable.ennreal_ofReal
    apply Real.continuous_exp.measurable.comp
    apply Measurable.neg
    apply Measurable.ennreal_toReal
    have hset (p : MarkedLengthSpace) :
        Prod.mk p ⁻¹' {z : MarkedLengthSpace × MarkedLengthSpace | z.2.1 ≤ z.1.1} =
          Iic p.1 ×ˢ (univ : Set ℕ) := by ext q; simp
    simpa only [Function.comp_def, hset] using measurable_measure_prodMk_left (ν := ν.prod η)
      (measurableSet_le (show Measurable (fun z : MarkedLengthSpace × MarkedLengthSpace => z.2.1)
        from measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  have hwi (n : ℕ) : Measurable ((Iic (n : ℝ≥0) ×ˢ (univ : Set ℕ)).indicator w) :=
    hw.indicator (measurableSet_Iic.prod MeasurableSet.univ)
  simp_rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  rw [← lintegral_iSup hwi (monotone_natPrefix_indicator w)]
  simp only [iSup_natPrefix_indicator]
  rfl

end WP.Probability
