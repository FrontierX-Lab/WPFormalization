import Papers.WP.Proof.Probability.MarkedPoissonFirstSelector
import Papers.WP.Proof.Probability.MarkedFirstUniqueness
import Papers.WP.Proof.Probability.PointMeasureRestriction
import Papers.WP.Proof.Probability.PoissonLawUniqueness
import Papers.WP.Proof.Probability.FinitePoissonDiffuseTime

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

/-- Diffuse time intensity makes every actual time fibre simple, even though
the mark set is infinite and the total intensity may be infinite. -/
theorem markedPoisson_time_fiber_le_one_ae
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
      ∀ t : ℝ≥0, ξ.toMeasure ({t} ×ˢ univ) ≤ 1 := by
  let A (n : ℕ) : Set MarkedLengthSpace := Iic (n : ℝ≥0) ×ˢ univ
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Iic.prod MeasurableSet.univ
  have hfin (n : ℕ) : IsFiniteMeasure ((ν.prod η).restrict (A n)) := by
    apply isFiniteMeasure_restrict.mpr
    apply ne_of_lt
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (window_measure_lt_top ℝ≥0 ν (nnrealPrefixWindow (n : ℝ≥0))) (measure_lt_top η univ)
  have hnat (n : ℕ) : ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
      ∀ t : ℝ≥0, (pointMeasureRestrict (A n) (hA n) ξ).toMeasure ({t} ×ˢ univ) ≤ 1 := by
    let := hfin n
    have he := poissonPointProcessLaw_eq_finiteIntensityPoissonLaw
      ((ν.prod η).restrict (A n)) (pointMeasureRestrictionLaw (A n) (hA n) Q)
      (pointMeasureRestrictionLaw_isPoisson (ν.prod η) Q hQ (A n) (hA n))
    have hd : ∀ t : ℝ≥0, ((ν.prod η).restrict (A n)) ({t} ×ˢ univ) = 0 := by
      intro t
      apply le_antisymm _ bot_le
      calc
        _ ≤ (ν.prod η) ({t} ×ˢ (univ : Set ℕ)) := Measure.restrict_le_self _
        _ = 0 := by rw [Measure.prod_prod, measure_singleton, zero_mul]
    have hh := finiteIntensityPoissonLaw_time_fiber_le_one_ae ((ν.prod η).restrict (A n)) hd
    rw [← he] at hh
    exact ae_of_ae_map (measurable_pointMeasureRestrict (A n) (hA n)).aemeasurable hh
  filter_upwards [ae_all_iff.mpr hnat] with ξ hξ
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub : {t} ×ˢ (univ : Set ℕ) ⊆ A n := by
    intro p hp
    exact ⟨(mem_singleton_iff.mp hp.1) ▸ hn, mem_univ _⟩
  have he : (pointMeasureRestrict (A n) (hA n) ξ).toMeasure ({t} ×ˢ univ) =
      ξ.toMeasure ({t} ×ˢ univ) := by
    change (ξ.toMeasure.restrict (A n)) _ = _
    rw [Measure.restrict_apply ((measurableSet_singleton _).prod MeasurableSet.univ),
      inter_eq_left.mpr hsub]
  rw [← he]
  exact hξ n t

/-- The actual measurable selector has the original almost-sure unique-first
specification. The first-arrival law and its normalization are separate. -/
theorem markedPoisson_uniqueFirstSelector_ae
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    Measurable markedFirstSelector ∧
      ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
        MarkedTimePrefixFinite ξ ∧ IsUniqueFirstMarkedPoint ξ (markedFirstSelector ξ) := by
  refine ⟨measurable_markedFirstSelector, ?_⟩
  filter_upwards [(markedPoisson_firstSelector_ae ν η hν hη Q hQ).2,
    markedPoisson_time_fiber_le_one_ae ν η Q hQ] with ξ hξ hsimple
  refine ⟨hξ.1, hξ.2.1, hξ.2.2, le_antisymm (hsimple _) ?_⟩
  have ha := hξ.2.2
  simp only [IsFirstMarkedPoint, hξ.2.1, ite_false] at ha
  exact (pointMeasure_one_le_singleton ξ ha.1).trans (measure_mono (by simp))

end WP.Probability
