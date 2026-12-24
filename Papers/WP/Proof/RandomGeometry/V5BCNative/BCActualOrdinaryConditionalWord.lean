import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryWordAtoms

/-! The original ordinary tree's degree word at a given length is precisely
the original integer-offspring product law on first-passage words. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

/-- A skip-free integer offspring word, read as its ordered list of arities. -/
def ordinaryWordOfIncrements {n : ℕ} (x : Fin n → ℤ) : List ℕ :=
  List.ofFn fun i => (x i + 1).toNat

private theorem bridgeWordWalk_of_degree_ofFn {n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (m : ℕ) (hm : m ≤ n) :
    bridgeWordWalk (fun i => (a i : ℤ) - 1) m =
      offspringIncrementSum ((List.ofFn a).take m) := by
  induction m with
  | zero => simp [bridgeWordWalk, offspringIncrementSum]
  | succ m ih =>
    have hLt : m < n := hm
    have hIndex : Fin.ofNat n m = ⟨m, hLt⟩ := Fin.ext (Nat.mod_eq_of_lt hLt)
    have hListLt : m < (List.ofFn a).length := by simpa using hLt
    rw [bridgeWordWalk, Finset.sum_range_succ, hIndex,
      List.take_succ_eq_append_getElem hListLt]
    change bridgeWordWalk (fun i => (a i : ℤ) - 1) m + ((a ⟨m, hLt⟩ : ℤ) - 1) = _
    rw [ih hLt.le]
    simp only [offspringIncrementSum, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.getElem_ofFn]

/-- The completed ordered exploration condition agrees with first passage
of the actual arity-minus-one increments at the same length. -/
theorem ordinaryDegree_ofFn_reads_iff_firstPassage {n : ℕ} [NeZero n] (a : Fin n → ℕ) :
    ReadsOffspringWord 1 (List.ofFn a) 0 ↔
      (fun i => (a i : ℤ) - 1) ∈ firstPassageWord n := by
  rw [readsOffspringWord_iff_balance]
  change _ ↔ bridgeWordWalk (fun i => (a i : ℤ) - 1) n = -1 ∧
    ∀ m : Fin n, 0 ≤ bridgeWordWalk (fun i => (a i : ℤ) - 1) m.val
  rw [bridgeWordWalk_of_degree_ofFn a n le_rfl]
  have hTake : (List.ofFn a).take n = List.ofFn a := List.take_of_length_le (by simp)
  rw [hTake]
  simp only [Nat.cast_one, Nat.cast_zero]
  constructor
  · rintro ⟨hEnd, hBefore⟩
    refine ⟨by omega, fun m => ?_⟩
    rw [bridgeWordWalk_of_degree_ofFn a _ m.isLt.le]
    have h := hBefore m.val (by simp)
    omega
  · rintro ⟨hEnd, hBefore⟩
    refine ⟨by omega, fun m hm => ?_⟩
    have hLt : m < n := by simpa using hm
    have h := hBefore ⟨m, hLt⟩
    rw [bridgeWordWalk_of_degree_ofFn a m hLt.le] at h
    omega

private theorem originalOrdinaryDegreeWordLaw_atom_zero_of_not_reads (w : List ℕ)
    (h : ¬ ReadsOffspringWord 1 w 0) : originalOrdinaryDegreeWordLaw {w} = 0 := by
  have hAe : ({w} : Set (List ℕ)) =ᵐ[originalOrdinaryDegreeWordLaw] (∅ : Set (List ℕ)) := by
    filter_upwards [originalOrdinaryDegreeWordLaw_ae_reads] with y hy
    apply propext
    change y = w ↔ False
    exact ⟨fun hEq => h (hEq ▸ hy), False.elim⟩
  rw [measure_congr hAe, measure_empty]

/-- The exact finite-length pushforward of the unchanged ordinary tree
measure is the actual independent increment measure restricted to its
first-passage event, decoded as ordered arities. -/
theorem originalOrdinaryDegreeWordLaw_restrict_length {n : ℕ} [NeZero n] :
    originalOrdinaryDegreeWordLaw.restrict {w | w.length = n} =
      ((Measure.pi fun _ : Fin n => actualBCOffspringIncrement).restrict
        (firstPassageWord n)).map ordinaryWordOfIncrements := by
  let ν := Measure.pi fun _ : Fin n => actualBCOffspringIncrement
  let : IsProbabilityMeasure actualBCOffspringIncrement := actualBCOffspringIncrement_probability
  have hSkip : ∀ᵐ x ∂ν, ∀ i, -1 ≤ x i := by
    apply Filter.eventually_all.mpr
    intro i
    have hEval : Filter.Tendsto (fun x : Fin n → ℤ => x i) (ae ν)
        (ae actualBCOffspringIncrement) :=
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => actualBCOffspringIncrement) (i := i)
    exact hEval.eventually actualBCOffspringIncrement_ae_ge_negOne
  apply Measure.ext_of_singleton
  intro w
  have hSingleton := measurableSet_singleton w
  change (originalOrdinaryDegreeWordLaw.restrict {w | w.length = n}) {w} =
    ((ν.restrict (firstPassageWord n)).map ordinaryWordOfIncrements) {w}
  rw [Measure.restrict_apply hSingleton,
    Measure.map_apply (measurable_of_countable _) hSingleton,
    Measure.restrict_apply (measurable_of_countable _ hSingleton)]
  by_cases hLen : w.length = n
  · let a (i : Fin n) := w[i.val]'(by simpa only [hLen] using i.isLt)
    let z (i : Fin n) := (a i : ℤ) - 1
    have hOfFn : List.ofFn a = w := by
      subst n
      exact List.ofFn_getElem
    have hDecoded : ordinaryWordOfIncrements z = w := by
      simpa only [ordinaryWordOfIncrements, z, sub_add_cancel, Int.toNat_natCast] using hOfFn
    have hPre : ordinaryWordOfIncrements ⁻¹' {w} =ᵐ[ν] {z} := by
      filter_upwards [hSkip] with x hx
      apply propext
      change ordinaryWordOfIncrements x = w ↔ x = z
      refine ⟨fun h => ?_, fun h => h ▸ hDecoded⟩
      funext i
      have hAt := congrFun (List.ofFn_injective (h.trans hOfFn.symm)) i
      change (x i + 1).toNat = a i at hAt
      change x i = (a i : ℤ) - 1
      have hBound := hx i
      omega
    have hSame : ordinaryWordOfIncrements ⁻¹' {w} ∩ firstPassageWord n =ᵐ[ν]
        {z} ∩ firstPassageWord n := by
      filter_upwards [hPre] with x hx
      apply propext
      exact and_congr (iff_of_eq hx) Iff.rfl
    have hSize : ({w} : Set (List ℕ)) ∩ {w | w.length = n} = {w} := by
      apply inter_eq_left.mpr
      exact singleton_subset_iff.mpr hLen
    rw [hSize, measure_congr hSame]
    have hIff : ReadsOffspringWord 1 w 0 ↔ z ∈ firstPassageWord n := by
      conv_lhs => rw [← hOfFn]
      exact ordinaryDegree_ofFn_reads_iff_firstPassage a
    by_cases hF : z ∈ firstPassageWord n
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hF),
        originalOrdinaryDegreeWordLaw_atom w (hIff.mpr hF), Measure.pi_singleton]
      simp only [z, actualBCOffspringIncrement_atom, ← hOfFn, List.map_ofFn, List.prod_ofFn,
        Function.comp_def]
    · have hEmpty : ({z} : Set (Fin n → ℤ)) ∩ firstPassageWord n = ∅ := by
        ext y
        simp [hF]
      rw [hEmpty, measure_empty, originalOrdinaryDegreeWordLaw_atom_zero_of_not_reads w
        (fun h => hF (hIff.mp h))]
  · have hLeft : ({w} : Set (List ℕ)) ∩ {w | w.length = n} = ∅ := by
      ext y
      simp [hLen]
    have hRight : ordinaryWordOfIncrements (n := n) ⁻¹' ({w} : Set (List ℕ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h : ordinaryWordOfIncrements x = w := hx
      exact hLen (by rw [← h]; exact List.length_ofFn)
    rw [hLeft, hRight, empty_inter]
    rw [measure_empty, measure_empty]

/-- The finite first-passage measure is the law of the actual tree
exploration under the original angular measure restricted by word length. -/
theorem originalOrdinaryCriticalTree_map_word_restrict_length {n : ℕ} [NeZero n] :
    ((criticalTreeMeasure (Real.pi / 2)).restrict
        {t | (ordinaryDegreeWordReadout t).length = n}).map ordinaryDegreeWordReadout =
      ((Measure.pi fun _ : Fin n => actualBCOffspringIncrement).restrict
        (firstPassageWord n)).map ordinaryWordOfIncrements := by
  rw [← originalOrdinaryDegreeWordLaw_restrict_length, originalOrdinaryDegreeWordLaw,
    Measure.restrict_map measurable_ordinaryDegreeWordReadout (Set.to_countable _).measurableSet]
  rfl

/-- The mass of the original tree's length event equals the exact first
passage mass of its actual offspring increments. -/
theorem originalOrdinaryDegreeWordLaw_length_mass {n : ℕ} [NeZero n] :
    originalOrdinaryDegreeWordLaw {w | w.length = n} =
      (Measure.pi fun _ : Fin n => actualBCOffspringIncrement) (firstPassageWord n) := by
  have hEq := congrArg (fun μ : Measure (List ℕ) => μ univ)
    (originalOrdinaryDegreeWordLaw_restrict_length (n := n))
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ] using hEq

/-- Conditioning on the original tree's length gives the normalized
first-passage law of the original integer offspring word. -/
theorem originalOrdinaryDegreeWordLaw_condition_length {n : ℕ} [NeZero n] :
    (originalOrdinaryDegreeWordLaw {w | w.length = n})⁻¹ •
        originalOrdinaryDegreeWordLaw.restrict {w | w.length = n} =
      (let ν := Measure.pi fun _ : Fin n => actualBCOffspringIncrement
       (ν (firstPassageWord n))⁻¹ • ν.restrict (firstPassageWord n)).map
        ordinaryWordOfIncrements := by
  dsimp only
  rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    ← originalOrdinaryDegreeWordLaw_restrict_length,
    originalOrdinaryDegreeWordLaw_length_mass]

end WP.V5.Brownian.BC.OrdinaryOffspring
