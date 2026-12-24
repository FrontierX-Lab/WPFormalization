import Papers.WP.Proof.Local.FiniteFactorial.FactorialTV
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology
namespace WP.V5.Local.ParameterLaw
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.Factorial.TVProof
open WP.V5.Local.TupleIntegral
variable {alpha : Type u} [MeasurableSpace alpha] [StandardBorelSpace alpha]

/-- The actual ordered-factorial kernel evaluated at an event, clipped only
outside the genuine common cap. It equals the real kernel on every actual sample. -/
def cappedFactorialEvent (M j : ℕ) (s : Set (Fin j→alpha)) (q : Configuration alpha) : ℝ :=
  if q.atoms.card≤M then (orderedFactorialMeasure q j s).toReal else 0

theorem measurable_cappedFactorialEvent (M j : ℕ) (s : Set (Fin j→alpha)) (hs : MeasurableSet s) :
    Measurable (cappedFactorialEvent M j s) := by
  exact (((Measure.measurable_coe hs).comp (ExpectedProof.measurable_orderedFactorialMeasure j)).ennreal_toReal).ite
    (measurableSet_configuration_cap M) measurable_const

omit [StandardBorelSpace alpha] in
theorem cappedFactorialEvent_bound (M j : ℕ) (s : Set (Fin j→alpha)) (q : Configuration alpha) :
    |cappedFactorialEvent M j s q|≤(M.descFactorial j:ℝ) := by
  unfold cappedFactorialEvent
  split_ifs with hq
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hm:=ENNReal.toReal_mono (measure_ne_top (orderedFactorialMeasure q j) univ)
      (measure_mono (subset_univ s))
    rw [orderedFactorialMeasure_univ,ENNReal.toReal_natCast] at hm
    exact hm.trans (by exact_mod_cast Nat.descFactorial_le j hq)
  · simp only [abs_zero]
    positivity

/-- Literal expected-factorial event measure as an integral of a bounded
measurable function of the original finite configuration. -/
theorem expectedFactorial_event_eq_capped_integral
    (mu : Measure (Configuration alpha)) [IsProbabilityMeasure mu]
    (M : ℕ) (hM : ∀ᵐq∂mu,q.atoms.card≤M) (j : ℕ)
    (s : Set (Fin j→alpha)) (hs : MeasurableSet s) :
    (expectedFactorialMeasure mu j s).toReal=∫q,cappedFactorialEvent M j s q∂mu := by
  let _:=expectedFactorialMeasure_finite mu M hM j
  have hI : Integrable (s.indicator (fun _ : Fin j→alpha=>(1:ℝ)))
      (expectedFactorialMeasure mu j):=(integrable_const (1:ℝ)).indicator hs
  have he : (∫a,s.indicator (fun _ : Fin j→alpha=>(1:ℝ)) a∂expectedFactorialMeasure mu j)=
      (expectedFactorialMeasure mu j s).toReal := by
    simpa only [smul_eq_mul,mul_one,measureReal_def] using
      integral_indicator_const (μ:=expectedFactorialMeasure mu j) (1:ℝ) hs
  rw [←he,expectedFactorialMeasure,integral_bind mu (fun q=>orderedFactorialMeasure q j)
    (ExpectedProof.measurable_orderedFactorialMeasure j) _ hI]
  apply integral_congr_ae
  filter_upwards [hM] with q hq
  have hqI : (∫a,s.indicator (fun _ : Fin j→alpha=>(1:ℝ)) a∂orderedFactorialMeasure q j)=
      (orderedFactorialMeasure q j s).toReal := by
    simpa only [smul_eq_mul,mul_one,measureReal_def] using
      integral_indicator_const (μ:=orderedFactorialMeasure q j) (1:ℝ) hs
  simpa only [cappedFactorialEvent,ite_eq_left hq] using hqI

/-- Reverse finite-kernel TV control, with the literal ordered-factorial
normalization and no additional source moment or s-finiteness assumption. -/
theorem expectedFactorial_tv_le_law_tv
    (mu nu : Measure (Configuration alpha)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (M : ℕ) (hMmu : ∀ᵐq∂mu,q.atoms.card≤M) (hMnu : ∀ᵐq∂nu,q.atoms.card≤M) (j : ℕ) :
    totalVariationDistance (expectedFactorialMeasure mu j) (expectedFactorialMeasure nu j)≤
      (2*(M.descFactorial j:ℝ))*totalVariationDistance mu nu := by
  apply totalVariationDistance_le
  intro s hs
  rw [expectedFactorial_event_eq_capped_integral mu M hMmu j s hs,
    expectedFactorial_event_eq_capped_integral nu M hMnu j s hs]
  exact abs_integral_sub_le_two_mul_tv mu nu (cappedFactorialEvent M j s)
    (measurable_cappedFactorialEvent M j s hs) (M.descFactorial j:ℝ) (by positivity)
    (cappedFactorialEvent_bound M j s)

end WP.V5.Local.ParameterLaw
