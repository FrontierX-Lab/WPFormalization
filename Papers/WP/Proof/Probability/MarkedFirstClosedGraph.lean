import Papers.WP.Proof.Probability.PointMeasureOpenEvaluation
import Papers.WP.Proof.Probability.PointMeasureAtoms
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter
open scoped _root_.Topology ENNReal NNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [LocallyCompactSpace E]

/-- Atoms of integer-valued Radon measures cannot disappear at a finite
location under genuine vague convergence. -/
theorem isClosed_pointMeasure_atomRelation :
    IsClosed {z : PointMeasure E × E | z.1.toMeasure {z.2} ≠ 0} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨ξ, p⟩ hp
  have hz : ξ.toMeasure {p} = 0 := by simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using hp
  obtain ⟨U, hpU, hU, hμU⟩ := Set.exists_isOpen_lt_of_lt (μ := ξ.toMeasure)
    {p} 1 (by rw [hz]; exact zero_lt_one)
  obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hU (hpU (mem_singleton p))
  have hV : IsOpen {ζ : PointMeasure E | ζ.toMeasure K < 1} :=
    (pointMeasure_compact_eval_upperSemicontinuous hK).isOpen_preimage 1
  have hξK : ξ.toMeasure K < 1 := (measure_mono hKU).trans_lt hμU
  apply mem_of_superset ((hV.prod isOpen_interior).mem_nhds
    (show (ξ, p) ∈ {ζ : PointMeasure E | ζ.toMeasure K < 1} ×ˢ interior K from ⟨hξK, hpK⟩))
  rintro ⟨ζ, q⟩ ⟨hζ, hq⟩ hAtom
  have hle : (1 : ℝ≥0∞) ≤ ζ.toMeasure K :=
    (pointMeasure_one_le_singleton ζ hAtom).trans
      (measure_mono (singleton_subset_iff.mpr (interior_subset hq)))
  exact (not_lt_of_ge hle) hζ

theorem isClosed_pointMeasure_open_void {U : Set E} (hU : IsOpen U) :
    IsClosed {ξ : PointMeasure E | ξ.toMeasure U = 0} := by
  convert (pointMeasure_open_eval_lowerSemicontinuous hU).isClosed_preimage 0 using 1
  ext ξ
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, le_zero_iff]

theorem markedEarlierVoid_iff (ξ : PointMeasure MarkedLengthSpace) (p : MarkedLengthSpace) :
    ξ.toMeasure (Iio p.1 ×ˢ (univ : Set ℕ)) = 0 ↔
      ∀ t : ℝ≥0, ξ.toMeasure (Iio t ×ˢ (univ : Set ℕ)) = 0 ∨ p.1 ≤ t := by
  constructor
  · intro hz t
    by_cases ht : p.1 ≤ t
    · exact Or.inr ht
    · left
      exact measure_mono_null (Set.prod_mono (Iio_subset_Iio (lt_of_not_ge ht).le)
        (Subset.refl _)) hz
  · intro hall
    by_contra hn
    obtain ⟨q, hq, ha⟩ := pointMeasure_exists_atom_of_measure_ne_zero ξ hn
    obtain ⟨t, hqt, htp⟩ := exists_between (show q.1 < p.1 from hq.1)
    have htzero := (hall t).resolve_right (not_le_of_gt htp)
    apply ha
    have hsub : {q} ⊆ Iio t ×ˢ (univ : Set ℕ) := singleton_subset_iff.mpr ⟨hqt, mem_univ _⟩
    exact measure_mono_null hsub htzero

theorem isClosed_markedEarlierVoid :
    IsClosed {z : PointMeasure MarkedLengthSpace × MarkedLengthSpace |
      z.1.toMeasure (Iio z.2.1 ×ˢ (univ : Set ℕ)) = 0} := by
  simp only [markedEarlierVoid_iff, ofPred_forall]
  apply isClosed_iInter
  intro t
  have hc := (isClosed_pointMeasure_open_void
    (U := Iio t ×ˢ (univ : Set ℕ)) (isOpen_Iio.prod isOpen_univ)).preimage
      (show Continuous (Prod.fst : PointMeasure MarkedLengthSpace × MarkedLengthSpace →
        PointMeasure MarkedLengthSpace) from continuous_fst)
  have ht : IsClosed {z : PointMeasure MarkedLengthSpace × MarkedLengthSpace | z.2.1 ≤ t} :=
    isClosed_le (continuous_fst.comp continuous_snd) continuous_const
  exact hc.union ht

/-- The original finite-first relation has a closed graph on actual vague
point measures and actual marked lengths. No uniqueness is needed here. -/
theorem isClosed_finiteFirstMarkedRelation :
    IsClosed {z : PointMeasure MarkedLengthSpace × MarkedLengthSpace |
      IsFirstMarkedPoint z.1 (markedFirstEmbed z.2)} := by
  simp only [isFirstMarkedPoint_embed]
  exact isClosed_pointMeasure_atomRelation.inter isClosed_markedEarlierVoid

end WP.Probability
