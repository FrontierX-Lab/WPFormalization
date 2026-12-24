import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryConditionalWord
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteMarkedWordAtoms

/-! The original length and leaf count are the two exact finite constraints
on the actual joint offspring increment and red mark word. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- The unchanged original marked word has total probability one. -/
theorem originalOrdinaryMarkedWordLaw_probability :
    IsProbabilityMeasure originalOrdinaryMarkedWordLaw := by
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  constructor
  unfold originalOrdinaryMarkedWordLaw
  rw [Measure.map_apply measurable_ordinaryMarkedWordReadout MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- The marked version reads a complete physical tree almost surely on the
original critical half-type angular law. -/
theorem originalOrdinaryMarkedWordLaw_ae_reads :
    ∀ᵐ w ∂originalOrdinaryMarkedWordLaw, ReadsProjectedOffspringWord Prod.fst 1 w 0 := by
  apply (ae_map_iff measurable_ordinaryMarkedWordReadout.aemeasurable
    (Set.to_countable _).measurableSet).mpr
  filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
    criticalOrdinaryHalf_ae_noRightCubicAngles] with t hs hr
  let original : OrdinaryExplorationTree := ⟨⟨t, hs⟩, hr⟩
  unfold ReadsProjectedOffspringWord
  rw [ordinaryMarkedWordReadout_map_fst, ordinaryDegreeWordReadout_eq_actual original]
  exact actualOrdinaryLexicographicDegreeWord_read original

/-- A complete marked word has the product of the original joint angular
root weights of its actual vertices. -/
theorem originalOrdinaryMarkedWordLaw_atom (w : List (ℕ × ℕ))
    (hW : ReadsProjectedOffspringWord Prod.fst 1 w 0) :
    originalOrdinaryMarkedWordLaw {w} = (w.map ordinaryMarkedOffspringWeight).prod := by
  let : IsProbabilityMeasure originalOrdinaryMarkedWordLaw :=
    originalOrdinaryMarkedWordLaw_probability
  exact recursiveProjectedWordLaw_atom originalOrdinaryMarkedWordLaw Prod.fst
    ordinaryMarkedOffspringWeight originalOrdinaryMarkedWordLaw_ae_reads
    originalOrdinaryMarkedWordLaw_eq_marked_mixture w hW

private theorem originalOrdinaryMarkedWordLaw_atom_zero_of_not_reads (w : List (ℕ × ℕ))
    (h : ¬ ReadsProjectedOffspringWord Prod.fst 1 w 0) : originalOrdinaryMarkedWordLaw {w} = 0 := by
  have hAe : ({w} : Set (List (ℕ × ℕ))) =ᵐ[originalOrdinaryMarkedWordLaw]
      (∅ : Set (List (ℕ × ℕ))) := by
    filter_upwards [originalOrdinaryMarkedWordLaw_ae_reads] with y hy
    apply propext
    change y = w ↔ False
    exact ⟨fun hEq => h (hEq ▸ hy), False.elim⟩
  rw [measure_congr hAe, measure_empty]

/-- The true joint event of first passage of the original offspring walk
and a specified total number of physical red leaf marks. -/
def ordinaryMarkedFirstPassage (n : ℕ) [NeZero n] (leaves : ℕ) : Set (Fin n → ℕ × ℕ) :=
  {x | (fun i => ((x i).1 : ℤ) - 1) ∈ firstPassageWord n ∧ ∑ i, (x i).2 = leaves}

private theorem mem_ordinaryMarkedFirstPassage_iff {n : ℕ} [NeZero n] (leaves : ℕ)
    (x : Fin n → ℕ × ℕ) : x ∈ ordinaryMarkedFirstPassage n leaves ↔
      ReadsProjectedOffspringWord Prod.fst 1 (List.ofFn x) 0 ∧
        ((List.ofFn x).map Prod.snd).sum = leaves := by
  unfold ordinaryMarkedFirstPassage ReadsProjectedOffspringWord
  simp only [mem_ofPred_eq, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    ordinaryDegree_ofFn_reads_iff_firstPassage]

/-- The actual original marked word law restricted to both its length and
its original physical leaf count is the exact independent marked offspring
law restricted to first passage and the original red total. -/
theorem originalOrdinaryMarkedWordLaw_restrict_length_leaves {n : ℕ} [NeZero n] (leaves : ℕ) :
    originalOrdinaryMarkedWordLaw.restrict {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} =
      ((Measure.pi fun _ : Fin n => actualBCMarkedOffspring).restrict
        (ordinaryMarkedFirstPassage n leaves)).map List.ofFn := by
  let ν := Measure.pi fun _ : Fin n => actualBCMarkedOffspring
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  apply Measure.ext_of_singleton
  intro w
  have hSingleton := measurableSet_singleton w
  change (originalOrdinaryMarkedWordLaw.restrict {w | w.length = n ∧ (w.map Prod.snd).sum = leaves})
      {w} = ((ν.restrict (ordinaryMarkedFirstPassage n leaves)).map List.ofFn) {w}
  rw [Measure.restrict_apply hSingleton,
    Measure.map_apply (measurable_of_countable _) hSingleton,
    Measure.restrict_apply (measurable_of_countable _ hSingleton)]
  by_cases hLen : w.length = n
  · let x (i : Fin n) := w[i.val]'(by simpa only [hLen] using i.isLt)
    have hOfFn : List.ofFn x = w := by
      subst n
      exact List.ofFn_getElem
    have hPre : List.ofFn ⁻¹' {w} = ({x} : Set (Fin n → ℕ × ℕ)) := by
      ext y
      change List.ofFn y = w ↔ y = x
      rw [← hOfFn]
      exact List.ofFn_injective.eq_iff
    rw [hPre]
    have hIff : x ∈ ordinaryMarkedFirstPassage n leaves ↔
        ReadsProjectedOffspringWord Prod.fst 1 w 0 ∧ (w.map Prod.snd).sum = leaves := by
      rw [mem_ordinaryMarkedFirstPassage_iff, hOfFn]
    by_cases hBoth : ReadsProjectedOffspringWord Prod.fst 1 w 0 ∧
        (w.map Prod.snd).sum = leaves
    · have hL : ({w} : Set (List (ℕ × ℕ))) ∩
          {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} = {w} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr ⟨hLen, hBoth.2⟩)
      rw [hL, inter_eq_left.mpr (singleton_subset_iff.mpr (hIff.mpr hBoth)),
        originalOrdinaryMarkedWordLaw_atom w hBoth.1, Measure.pi_singleton]
      simp only [← hOfFn, List.map_ofFn, List.prod_ofFn, Function.comp_def,
        actualBCMarkedOffspring_atom]
    · have hR : ({x} : Set (Fin n → ℕ × ℕ)) ∩ ordinaryMarkedFirstPassage n leaves = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hyx, hyF⟩ := hy
        have hyEq : y = x := hyx
        exact hBoth (hIff.mp (hyEq ▸ hyF))
      rw [hR, measure_empty]
      by_cases hRed : (w.map Prod.snd).sum = leaves
      · have hL : ({w} : Set (List (ℕ × ℕ))) ∩
            {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} = {w} :=
          inter_eq_left.mpr (singleton_subset_iff.mpr ⟨hLen, hRed⟩)
        rw [hL, originalOrdinaryMarkedWordLaw_atom_zero_of_not_reads w
          (fun h => hBoth ⟨h, hRed⟩)]
      · have hL : ({w} : Set (List (ℕ × ℕ))) ∩
            {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} = ∅ := by
          ext y
          simp [hRed]
        rw [hL, measure_empty]
  · have hL : ({w} : Set (List (ℕ × ℕ))) ∩
        {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} = ∅ := by
      ext y
      simp [hLen]
    have hR : (List.ofFn : (Fin n → ℕ × ℕ) → List (ℕ × ℕ)) ⁻¹' {w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h : List.ofFn x = w := hx
      exact hLen (by rw [← h]; exact List.length_ofFn)
    rw [hL, hR, empty_inter, measure_empty, measure_empty]

end WP.V5.Brownian.BC.OrdinaryOffspring
