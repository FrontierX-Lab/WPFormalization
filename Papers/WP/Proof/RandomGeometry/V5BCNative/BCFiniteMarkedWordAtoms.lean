import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteMarkedWordParsing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! A recursive law on complete ordered words has atom weights given by
the product of its root mark weights, also when the marks carry data in
addition to the arity. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

variable {A : Type*}

/-- Join the given complete child words below a vertex of the given mark. -/
def joinProjectedOffspringWord (arity : A → ℕ) (root : A)
    (f : Fin (arity root) → List A) : List A :=
  root :: (List.ofFn f).flatten

private theorem joinProjectedOffspringWord_eq_iff {arity : A → ℕ} {root : A}
    {x y : Fin (arity root) → List A}
    (hX : ∀ i, ReadsProjectedOffspringWord arity 1 (x i) 0)
    (hY : ∀ i, ReadsProjectedOffspringWord arity 1 (y i) 0) :
    joinProjectedOffspringWord arity root x = joinProjectedOffspringWord arity root y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => congrArg (joinProjectedOffspringWord arity root) h⟩
  have hFlat : (List.ofFn x).flatten = (List.ofFn y).flatten := (List.cons.inj h).2
  have hOfFn := ordinaryCompletedProjectedForest_eq_of_flatten_eq (arity := arity)
    (by simp) hFlat ?_ ?_
  · exact List.ofFn_injective hOfFn
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hX i
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hY i

variable [Countable A] [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]

private theorem independentProjectedWord_atom_join (μ : Measure (List A)) [IsProbabilityMeasure μ]
    {arity : A → ℕ} {root : A} (x : Fin (arity root) → List A)
    (hAe : ∀ᵐ w ∂μ, ReadsProjectedOffspringWord arity 1 w 0)
    (hX : ∀ i, ReadsProjectedOffspringWord arity 1 (x i) 0) :
    ((Measure.pi fun _ : Fin (arity root) => μ).map (joinProjectedOffspringWord arity root))
        {joinProjectedOffspringWord arity root x} = ∏ i, μ {x i} := by
  let ν := Measure.pi fun _ : Fin (arity root) => μ
  have hAll : ∀ᵐ y ∂ν, ∀ i, ReadsProjectedOffspringWord arity 1 (y i) 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have hEval : Filter.Tendsto (fun y : Fin (arity root) → List A => y i) (ae ν) (ae μ) :=
      Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (arity root) => μ) (i := i)
    exact hEval.eventually hAe
  have hPre : joinProjectedOffspringWord arity root ⁻¹'
      {joinProjectedOffspringWord arity root x} =ᵐ[ν] {x} := by
    filter_upwards [hAll] with y hY
    apply propext
    exact joinProjectedOffspringWord_eq_iff hY hX
  change ν.map (joinProjectedOffspringWord arity root) {joinProjectedOffspringWord arity root x} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    measure_congr hPre, Measure.pi_singleton]

private theorem recursiveProjectedWordLaw_atom_join (μ : Measure (List A)) [IsProbabilityMeasure μ]
    (arity : A → ℕ) (weight : A → ℝ≥0∞)
    (hAe : ∀ᵐ w ∂μ, ReadsProjectedOffspringWord arity 1 w 0)
    (hRec : μ = Measure.sum fun a : A =>
      weight a • (Measure.pi fun _ : Fin (arity a) => μ).map (joinProjectedOffspringWord arity a))
    {root : A} (x : Fin (arity root) → List A)
    (hX : ∀ i, ReadsProjectedOffspringWord arity 1 (x i) 0) :
    μ {joinProjectedOffspringWord arity root x} = weight root * ∏ i, μ {x i} := by
  classical
  conv_lhs => rw [hRec]
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single root]
  · rw [Measure.smul_apply, smul_eq_mul, independentProjectedWord_atom_join μ x hAe hX]
  · intro a ha
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hEmpty : joinProjectedOffspringWord arity a ⁻¹'
        {joinProjectedOffspringWord arity root x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ha (List.cons.inj (Set.mem_singleton_iff.mp hy)).1
    rw [hEmpty, measure_empty, mul_zero]

/-- The atom of a complete ordered marked word has the product of all
its vertex weights under its recursive independent-child law. -/
theorem recursiveProjectedWordLaw_atom (μ : Measure (List A)) [IsProbabilityMeasure μ]
    (arity : A → ℕ) (weight : A → ℝ≥0∞)
    (hAe : ∀ᵐ w ∂μ, ReadsProjectedOffspringWord arity 1 w 0)
    (hRec : μ = Measure.sum fun a : A =>
      weight a • (Measure.pi fun _ : Fin (arity a) => μ).map (joinProjectedOffspringWord arity a))
    (w : List A) (hW : ReadsProjectedOffspringWord arity 1 w 0) :
    μ {w} = (w.map weight).prod := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil =>
      have h : ReadsOffspringWord 1 [] 0 := hW
      have hh := ReadsOffspringWord.nil_iff.mp h
      omega
    | cons root tail =>
      have hRead : ReadsOffspringWord 1 (arity root :: tail.map arity) 0 := hW
      obtain ⟨a, ha, hTail⟩ := ReadsOffspringWord.cons_iff.mp hRead
      have ha0 : a = 0 := by omega
      subst a
      rw [Nat.zero_add] at hTail
      have hReadTail : ReadsProjectedOffspringWord arity (arity root) tail 0 := hTail
      obtain ⟨forest, hLen, hFlat, hFor⟩ := hReadTail.exists_forest
      let x (i : Fin (arity root)) := forest[i.val]'(by rw [hLen]; exact i.isLt)
      have hOfFn : List.ofFn x = forest := by
        apply List.ext_getElem
        · exact List.length_ofFn.trans hLen.symm
        · intro i hi hj
          rw [List.getElem_ofFn]
      have hChildren (i : Fin (arity root)) : ReadsProjectedOffspringWord arity 1 (x i) 0 :=
        hFor _ (List.getElem_mem _)
      have hJoin : joinProjectedOffspringWord arity root x = root :: tail := by
        simp only [joinProjectedOffspringWord, hOfFn, hFlat]
      have hSmall (i : Fin (arity root)) : (x i).length < (root :: tail).length := by
        have hLe : (x i).length ≤ tail.length := by
          rw [← hFlat, List.length_flatten]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem (List.getElem_mem _))
        simp only [List.length_cons]
        omega
      conv_lhs => rw [← hJoin, recursiveProjectedWordLaw_atom_join μ arity weight hAe hRec
        x hChildren]
      simp only [List.map_cons, List.prod_cons]
      congr 1
      have hWeights (i : Fin (arity root)) := ih (x i) (hSmall i) (hChildren i)
      simp_rw [hWeights]
      rw [← hFlat, List.map_flatten, List.prod_flatten, ← hOfFn, ← List.prod_ofFn]
      simp only [List.map_ofFn, Function.comp_def]

end WP.V5.Brownian.BC.OrdinaryOffspring
