import Papers.WP.Proof.Spectral.ModelSpectrum.FirstGapContinuity
import Papers.WP.Proof.Probability.MarkedPoissonPrefix

/-! Exact closed-prefix voids for the ORIGINAL firstGap observable.
The fixed finite-window PPP count law supplies the void probability. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ModelGap
open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalActualGap
open scoped _root_.Topology ENNReal
local instance lowEnergy_locallyCompact : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

theorem firstGap_gt_iff_prefix_void (ξ : PointMeasure ActualOperator.LowEnergy)
    (t : ℝ) (ht : t<1/4) :
    t<firstGap ξ ↔ ξ.toMeasure {e : ActualOperator.LowEnergy | e.val≤t}=0 := by
  classical
  constructor
  · intro hgap
    by_contra hn
    obtain ⟨e,he,hatom⟩ := pointMeasure_exists_atom_of_measure_ne_zero ξ hn
    exact (not_le_of_gt hgap)
      ((firstGap_le_atom ξ e (pos_iff_ne_zero.mpr hatom)).trans he)
  · intro hzero
    let b : ℝ := (t+1/4)/2
    have htb : t<b := by dsimp only [b];linarith
    have hb : b<1/4 := by dsimp only [b];linarith
    let K : Set ActualOperator.LowEnergy := {e | e.val≤b}
    have hf : (K ∩ ξ.toMeasure.support).Finite :=
      pointMeasure_finite_atoms_of_measure_lt_top ξ
        (lowEnergy_prefix_compact b hb).measure_lt_top
    let S : Finset ℝ := insert b (hf.toFinset.image (fun e => e.val))
    have hS : S.Nonempty := ⟨b,Finset.mem_insert_self _ _⟩
    have htm : t<S.min' hS := by
      apply (Finset.lt_min'_iff S hS).mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with hx|hx
      · exact hx ▸ htb
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
        have heS := hf.mem_toFinset.mp he
        have hne := (pointMeasure_mem_support_iff ξ e).mp heS.2
        by_contra h
        apply hne
        exact measure_mono_null (show ({e} : Set ActualOperator.LowEnergy) ⊆
          {q : ActualOperator.LowEnergy | q.val≤t} from
            singleton_subset_iff.mpr (show e.val≤t from le_of_not_gt h)) hzero
    have hmb : S.min' hS≤b := S.min'_le b (Finset.mem_insert_self _ _)
    apply htm.trans_le
    apply le_csInf (show ({(1/4:ℝ)} ∪ {x : ℝ | ∃e : ActualOperator.LowEnergy,
      x=e.val ∧ 0<ξ.toMeasure {e}}).Nonempty from ⟨1/4,Or.inl rfl⟩)
    rintro x (hx|⟨e,rfl,he⟩)
    · exact (mem_singleton_iff.mp hx) ▸ hmb.trans hb.le
    · by_cases heK : e.val≤b
      · exact S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨e,hf.mem_toFinset.mpr ⟨heK,(pointMeasure_mem_support_iff ξ e).mpr he.ne'⟩,rfl⟩))
      · exact hmb.trans (le_of_not_ge heK)

def lowPrefixWindow (t : ℝ) (ht : t<1/4) : RelCompactBorelWindow ActualOperator.LowEnergy where
  carrier := {e | e.val≤t}
  measurableSet := measurableSet_le measurable_subtype_coe measurable_const
  compactClosure := by
    rw [(isClosed_le continuous_subtype_val continuous_const).closure_eq]
    exact lowEnergy_prefix_compact t ht

theorem poisson_window_void_probability
    (ν : Measure ActualOperator.LowEnergy) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hQ : IsPoissonPointProcessLaw ActualOperator.LowEnergy ν Q)
    (W : RelCompactBorelWindow ActualOperator.LowEnergy) :
    (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | ξ.toMeasure W.carrier=0}=
      ENNReal.ofReal (Real.exp (-(ν W.carrier).toReal)) := by
  have hl := poisson_pointMeasure_window_count_hasLaw ActualOperator.LowEnergy ν Q hQ W
  have he := congrArg (fun μ : Measure ℕ => μ {0}) hl.map_eq
  rw [Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton 0)] at he
  have hs : {ξ : PointMeasure ActualOperator.LowEnergy | ξ.toMeasure W.carrier=0}=
      {ξ | ξ.count _ W=0} := by
    ext ξ
    change ξ.toMeasure W.carrier=0 ↔ ξ.count ActualOperator.LowEnergy W=0
    rw [PointMeasure.count_spec]
    exact Nat.cast_eq_zero
  rw [hs]
  change (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | ξ.count ActualOperator.LowEnergy W=0}=_ at he
  rw [he,poissonMeasure_singleton]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rfl

theorem genuine_PPP_firstGap_void
    (ν : Measure ActualOperator.LowEnergy) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
    (hQ : IsPoissonPointProcessLaw ActualOperator.LowEnergy ν Q)
    (t : ℝ) (ht : t<1/4) :
    (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | t<firstGap ξ}=
      ENNReal.ofReal (Real.exp (-(ν {e : ActualOperator.LowEnergy | e.val≤t}).toReal)) := by
  have hs : {ξ : PointMeasure ActualOperator.LowEnergy | t<firstGap ξ}=
      {ξ | ξ.toMeasure {e : ActualOperator.LowEnergy | e.val≤t}=0} :=
    Set.ext (fun ξ => firstGap_gt_iff_prefix_void ξ t ht)
  rw [hs]
  exact poisson_window_void_probability ν Q hQ (lowPrefixWindow t ht)

end WP.V5.Stage1.ModelGap
