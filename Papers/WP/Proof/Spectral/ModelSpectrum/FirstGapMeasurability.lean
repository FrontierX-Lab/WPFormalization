import Papers.WP.Proof.Spectral.Targets.CriticalTargets
import Papers.WP.Proof.Probability.PointMeasureAtoms
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalActualGap
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal Topology

/-- Exact open sublevel sets for the original capped first-gap observable.
Zero atoms are allowed here; the actual source measure separately deletes zero. -/
theorem firstGap_lt_iff (ξ : WP.Probability.PointMeasure ActualOperator.LowEnergy) (t : ℝ) :
    firstGap ξ < t ↔ (1/4 : ℝ) < t ∨
      0 < ξ.toMeasure {e : ActualOperator.LowEnergy | e.val < t} := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  have hne : ({(1/4 : ℝ)} ∪ {x : ℝ | ∃ e : ActualOperator.LowEnergy,
      x=e.val ∧ 0 < ξ.toMeasure {e}}).Nonempty := ⟨1/4,Or.inl rfl⟩
  have hb : BddBelow ({(1/4 : ℝ)} ∪ {x : ℝ | ∃ e : ActualOperator.LowEnergy,
      x=e.val ∧ 0 < ξ.toMeasure {e}}) := by
    refine ⟨0,?_⟩
    rintro x (hx|⟨e,rfl,_⟩)
    · rw [mem_singleton_iff.mp hx]
      norm_num
    · exact e.property.1
  rw [firstGap,csInf_lt_iff hb hne]
  constructor
  · rintro ⟨x,hx,hxt⟩
    rcases hx with hq|⟨e,rfl,he⟩
    · exact Or.inl (by simpa only [mem_singleton_iff.mp hq] using hxt)
    · exact Or.inr (he.trans_le (measure_mono (singleton_subset_iff.mpr hxt)))
  · rintro (hq|hμ)
    · exact ⟨1/4,Or.inl rfl,hq⟩
    · obtain ⟨e,he,hatom⟩ := WP.Probability.pointMeasure_exists_atom_of_measure_ne_zero ξ hμ.ne'
      exact ⟨e.val,Or.inr ⟨e,rfl,pos_iff_ne_zero.mpr hatom⟩,he⟩

/-- The exact Measurable-firstGap clause of JoinedCriticalConclusion, on its
genuine compact-test vague Borel structure. No law or count matching is assumed. -/
theorem firstGap_measurable : Measurable firstGap := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  apply measurable_of_Iio
  intro t
  have he : firstGap ⁻¹' Iio t =
      {ξ | (1/4 : ℝ) < t ∨ 0 < ξ.toMeasure {e : ActualOperator.LowEnergy | e.val < t}} := by
    ext ξ
    exact firstGap_lt_iff ξ t
  rw [he]
  by_cases ht : (1/4 : ℝ) < t
  · simp only [ht,true_or,ofPred_true]
    exact MeasurableSet.univ
  · simp only [ht,false_or]
    exact measurableSet_lt measurable_const
      (WP.Probability.pointMeasure_borel_eval_measurable
        (measurableSet_lt measurable_subtype_coe measurable_const))

end WP.V5.Stage1.CriticalActualGap
