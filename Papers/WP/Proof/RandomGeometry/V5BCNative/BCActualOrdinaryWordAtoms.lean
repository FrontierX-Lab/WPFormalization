import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryWordLaw
import Mathlib.Algebra.BigOperators.Fin

/-! Exact atom weights of the original ordinary exploration. Uniqueness of
completed forest words lets the original root mixture factor on singleton sets. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- Almost every word of the original measure completely explores its tree. -/
theorem originalOrdinaryDegreeWordLaw_ae_reads :
    ∀ᵐ w ∂originalOrdinaryDegreeWordLaw, ReadsOffspringWord 1 w 0 := by
  change ∀ᵐ w ∂(criticalTreeMeasure (Real.pi / 2)).map ordinaryDegreeWordReadout,
    ReadsOffspringWord 1 w 0
  apply (ae_map_iff measurable_ordinaryDegreeWordReadout.aemeasurable
    (Set.to_countable _).measurableSet).mpr
  filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
    criticalOrdinaryHalf_ae_noRightCubicAngles] with t hStrict hAngles
  let t' : OrdinaryExplorationTree := ⟨⟨t, hStrict⟩, hAngles⟩
  rw [ordinaryDegreeWordReadout_eq_actual t']
  exact actualOrdinaryLexicographicDegreeWord_read t'

private theorem originalOrdinaryDegreeWordLaw_probability :
    IsProbabilityMeasure originalOrdinaryDegreeWordLaw := by
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  constructor
  unfold originalOrdinaryDegreeWordLaw
  rw [Measure.map_apply measurable_ordinaryDegreeWordReadout MeasurableSet.univ,
    preimage_univ, measure_univ]

private theorem ordinaryJoinDegreeWord_eq_iff {k : ℕ} {x y : Fin k → List ℕ}
    (hX : ∀ i, ReadsOffspringWord 1 (x i) 0)
    (hY : ∀ i, ReadsOffspringWord 1 (y i) 0) :
    ordinaryJoinDegreeWord k x = ordinaryJoinDegreeWord k y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg (ordinaryJoinDegreeWord k) h⟩
  have hFlat : (List.ofFn x).flatten = (List.ofFn y).flatten := (List.cons.inj h).2
  have hOfFn := ordinaryCompletedForest_eq_of_flatten_eq (by simp) hFlat ?_ ?_
  · exact List.ofFn_injective hOfFn
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hX i
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hY i

private theorem ordinaryIndependentWordAtDegree_atom_join {k : ℕ} (x : Fin k → List ℕ)
    (hX : ∀ i, ReadsOffspringWord 1 (x i) 0) :
    ordinaryIndependentWordAtDegree k {ordinaryJoinDegreeWord k x} =
      ∏ i, originalOrdinaryDegreeWordLaw {x i} := by
  let ν := Measure.pi fun _ : Fin k => originalOrdinaryDegreeWordLaw
  let : IsProbabilityMeasure originalOrdinaryDegreeWordLaw :=
    originalOrdinaryDegreeWordLaw_probability
  have hAe : ∀ᵐ y ∂ν, ∀ i, ReadsOffspringWord 1 (y i) 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have hEval : Filter.Tendsto (fun y : Fin k → List ℕ => y i) (ae ν)
        (ae originalOrdinaryDegreeWordLaw) :=
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => originalOrdinaryDegreeWordLaw) (i := i)
    exact hEval.eventually originalOrdinaryDegreeWordLaw_ae_reads
  have hPre : ordinaryJoinDegreeWord k ⁻¹' {ordinaryJoinDegreeWord k x} =ᵐ[ν] {x} := by
    filter_upwards [hAe] with y hY
    apply propext
    exact ordinaryJoinDegreeWord_eq_iff hY hX
  change ν.map (ordinaryJoinDegreeWord k) {ordinaryJoinDegreeWord k x} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    measure_congr hPre, Measure.pi_singleton]

private theorem ordinaryIndependentWordAtDegree_atom_cons_of_ne {k j : ℕ} (h : j ≠ k)
    (w : List ℕ) : ordinaryIndependentWordAtDegree j {k :: w} = 0 := by
  unfold ordinaryIndependentWordAtDegree
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hPre : ordinaryJoinDegreeWord j ⁻¹' {k :: w} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h (List.cons.inj (Set.mem_singleton_iff.mp hx)).1
  rw [hPre, measure_empty]

/-- The original word mass at a vertex factors into its exact arity weight
and the masses of its complete ordered children. -/
theorem originalOrdinaryDegreeWordLaw_atom_join {k : ℕ} (x : Fin k → List ℕ)
    (hX : ∀ i, ReadsOffspringWord 1 (x i) 0) :
    originalOrdinaryDegreeWordLaw {ordinaryJoinDegreeWord k x} =
      rawOffspringWeight k * ∏ i, originalOrdinaryDegreeWordLaw {x i} := by
  conv_lhs => rw [originalOrdinaryDegreeWordLaw_eq_offspring_mixture]
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single k]
  · rw [Measure.smul_apply, smul_eq_mul, ordinaryIndependentWordAtDegree_atom_join x hX]
  · intro j hj
    rw [Measure.smul_apply, smul_eq_mul]
    change rawOffspringWeight j *
      ordinaryIndependentWordAtDegree j {k :: (List.ofFn x).flatten} = 0
    rw [ordinaryIndependentWordAtDegree_atom_cons_of_ne hj, mul_zero]

/-- The exact unconditioned mass of each completed word is the product
of the original offspring weights of all its vertices. -/
theorem originalOrdinaryDegreeWordLaw_atom (w : List ℕ) (hW : ReadsOffspringWord 1 w 0) :
    originalOrdinaryDegreeWordLaw {w} = (w.map rawOffspringWeight).prod := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => have h := ReadsOffspringWord.nil_iff.mp hW; omega
    | cons k tail =>
      obtain ⟨a, ha, hTail⟩ := ReadsOffspringWord.cons_iff.mp hW
      have ha0 : a = 0 := by omega
      subst a
      rw [Nat.zero_add] at hTail
      obtain ⟨forest, hLen, hFlat, hFor⟩ := hTail.exists_forest
      let x (i : Fin k) := forest[i.val]'(by rw [hLen]; exact i.isLt)
      have hOfFn : List.ofFn x = forest := by
        subst k
        exact List.ofFn_getElem
      have hChildren (i : Fin k) : ReadsOffspringWord 1 (x i) 0 :=
        hFor _ (List.getElem_mem _)
      have hJoin : ordinaryJoinDegreeWord k x = k :: tail := by
        simp only [ordinaryJoinDegreeWord, hOfFn, hFlat]
      have hSmall (i : Fin k) : (x i).length < (k :: tail).length := by
        have hLe : (x i).length ≤ tail.length := by
          rw [← hFlat, List.length_flatten]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem (List.getElem_mem _))
        simp only [List.length_cons]
        omega
      conv_lhs => rw [← hJoin, originalOrdinaryDegreeWordLaw_atom_join x hChildren]
      simp only [List.map_cons, List.prod_cons]
      congr 1
      have hWeights (i : Fin k) := ih (x i) (hSmall i) (hChildren i)
      simp_rw [hWeights]
      rw [← hFlat, List.map_flatten, List.prod_flatten, ← hOfFn]
      rw [← List.prod_ofFn]
      simp only [List.map_ofFn, Function.comp_def]

end WP.V5.Brownian.BC.OrdinaryOffspring
