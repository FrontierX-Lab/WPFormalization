import Papers.WP.Proof.Spectral.ModelSpectrum.CriticalActualGap
import Papers.WP.Proof.Spectral.ModelSpectrum.FirstGapMeasurability
import Papers.WP.Proof.Probability.PointMeasureOpenEvaluation
import Papers.WP.Proof.Probability.FinitePoissonSums

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalActualGap
open Set MeasureTheory Filter
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal _root_.Topology

theorem firstGap_support_nonnegative (ξ : WP.Probability.PointMeasure ActualOperator.LowEnergy) :
    ∀ x ∈ ({(1/4 : ℝ)} ∪ {x : ℝ | ∃ e : ActualOperator.LowEnergy,
      x=e.val ∧ 0 < ξ.toMeasure {e}}), 0 ≤ x := by
  rintro x (hx|⟨e,rfl,_⟩)
  · rw [mem_singleton_iff.mp hx]
    norm_num
  · exact e.property.1

theorem firstGap_bounds (ξ : WP.Probability.PointMeasure ActualOperator.LowEnergy) :
    0 ≤ firstGap ξ ∧ firstGap ξ ≤ 1/4 := by
  have hne : ({(1/4 : ℝ)} ∪ {x : ℝ | ∃ e : ActualOperator.LowEnergy,
      x=e.val ∧ 0 < ξ.toMeasure {e}}).Nonempty := ⟨1/4,Or.inl rfl⟩
  change 0 ≤ sInf _ ∧ sInf _ ≤ (1/4 : ℝ)
  exact ⟨le_csInf hne (firstGap_support_nonnegative ξ),
    csInf_le ⟨0,firstGap_support_nonnegative ξ⟩ (Or.inl rfl)⟩

theorem firstGap_le_atom (ξ : WP.Probability.PointMeasure ActualOperator.LowEnergy)
    (e : ActualOperator.LowEnergy) (he : 0 < ξ.toMeasure {e}) : firstGap ξ ≤ e.val :=
  csInf_le ⟨0,firstGap_support_nonnegative ξ⟩ (Or.inr ⟨e,rfl,he⟩)

theorem lowEnergy_prefix_compact (a : ℝ) (ha : a < 1/4) :
    IsCompact {e : ActualOperator.LowEnergy | e.val ≤ a} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (fun e : ActualOperator.LowEnergy => e.val) '' {e | e.val ≤ a} = Icc 0 a := by
    ext x
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨e.property.1,he⟩
    · rintro ⟨hx,hxa⟩
      exact ⟨⟨x,hx,hxa.trans_lt ha⟩,hxa,rfl⟩
  rw [he]
  exact isCompact_Icc

theorem firstGap_upperSemicontinuous : UpperSemicontinuous firstGap := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro t
  have he : firstGap ⁻¹' Iio t =
      {ξ | (1/4 : ℝ) < t ∨ 0 < ξ.toMeasure {e : ActualOperator.LowEnergy | e.val < t}} := by
    ext ξ
    exact firstGap_lt_iff ξ t
  rw [he]
  by_cases ht : (1/4 : ℝ) < t
  · simp only [ht,true_or,ofPred_true]
    exact isOpen_univ
  · simp only [ht,false_or]
    exact (WP.Probability.pointMeasure_open_eval_lowerSemicontinuous
      (isOpen_lt continuous_subtype_val continuous_const)).isOpen_preimage 0

theorem firstGap_lowerSemicontinuous : LowerSemicontinuous firstGap := by
  let : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  intro ξ b hb
  by_cases hb0 : b < 0
  · exact Eventually.of_forall fun η => hb0.trans_le (firstGap_bounds η).1
  obtain ⟨a,hba,hag⟩ := exists_between hb
  have haquarter : a < 1/4 := hag.trans_le (firstGap_bounds ξ).2
  let K : Set ActualOperator.LowEnergy := {e | e.val ≤ a}
  have hK : IsCompact K := lowEnergy_prefix_compact a haquarter
  have hzero : ξ.toMeasure K=0 := by
    by_contra hn
    obtain ⟨e,he,hatom⟩ := WP.Probability.pointMeasure_exists_atom_of_measure_ne_zero ξ hn
    have hmin := firstGap_le_atom ξ e (pos_iff_ne_zero.mpr hatom)
    change e.val ≤ a at he
    linarith
  have hnear : ∀ᶠ η in 𝓝 ξ, η.toMeasure K < (1 : ℝ≥0∞) :=
    (WP.Probability.pointMeasure_compact_eval_upperSemicontinuous hK) ξ 1
      (by change ξ.toMeasure K < 1; rw [hzero]; exact zero_lt_one)
  filter_upwards [hnear] with η hη
  have halow : a ≤ firstGap η := by
    by_contra hn
    have hlt : firstGap η < a := lt_of_not_ge hn
    have hpos : 0 < η.toMeasure {e : ActualOperator.LowEnergy | e.val < a} := by
      rcases (firstGap_lt_iff η a).mp hlt with hbad|hpos
      · exact False.elim (not_lt_of_gt haquarter hbad)
      · exact hpos
    obtain ⟨e,he,hatom⟩ := WP.Probability.pointMeasure_exists_atom_of_measure_ne_zero η hpos.ne'
    change e.val < a at he
    have hone : 1 ≤ η.toMeasure K :=
      (WP.Probability.pointMeasure_one_le_singleton η hatom).trans
        (measure_mono (singleton_subset_iff.mpr (show e ∈ K from he.le)))
    exact not_le_of_gt hη hone
  exact hba.trans_le halow

/-- At an atom at zero this exact observable has value zero. Therefore the
continuity holds on the whole original point-measure space, including limits
δ_(1/n)→δ_0; no no-zero-atom subspace or altered topology is introduced. -/
theorem firstGap_continuous : Continuous firstGap :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨firstGap_lowerSemicontinuous,firstGap_upperSemicontinuous⟩

section SourceSequence
universe u v w
variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A}

/-- Transparent deduction of the SAME-Q gap law from the actual total point
law. This consumes the upstream point-law conclusion, never asserts that PPP
has been proved and never puts a spectral matching conclusion in source data. -/
theorem source_gap_law_of_point_law
    (B : WP.V5.Local.Joint.SourceBundle A hc) (S : SourceSequence B)
    (C : ProcessCertificates B S) (hnoncompact : ActualNoncompactSequence B S)
    (Q : ProbabilityMeasure (WP.Probability.PointMeasure ActualOperator.LowEnergy))
    (hLaw : WP.Probability.LawConverges S.sourceMeasure (sourcePoint B S C) Q id) :
    WP.Probability.LawConverges S.sourceMeasure S.gap Q firstGap := by
  have h := WP.Probability.lawConverges_continuous_map S.sourceMeasure (sourcePoint B S C)
    (Q : Measure _) id hLaw firstGap firstGap_continuous
  have he := sourcePoint_firstGap_eq_gap_eventually B S C hnoncompact
  intro f
  apply (h f).congr'
  filter_upwards [he] with i hi
  apply integral_congr_ae
  exact Eventually.of_forall fun X => congrArg f (hi X)

end SourceSequence
end WP.V5.Stage1.CriticalActualGap
