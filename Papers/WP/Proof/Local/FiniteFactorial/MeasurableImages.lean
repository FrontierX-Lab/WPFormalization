import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions

/-! Finite-image configurations are measurable for the canonical counting-
measure evaluation sigma algebra, including tuples with collisions. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
universe u v
namespace WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial
variable {α : Type u} [MeasurableSpace α] [StandardBorelSpace α] [DecidableEq α]
  {ι : Type v} [DecidableEq ι]

theorem measurable_countingMeasure_image (s : Finset ι) :
    Measurable (fun a : ι → α => Configuration.countingMeasure ⟨s.image a⟩) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Configuration.countingMeasure]
  | @insert i s hi ih =>
    have hp : MeasurableSet {a : ι → α | a i ∈ s.image a} := by
      have he : {a : ι → α | a i ∈ s.image a} =
          ⋃ k ∈ s, {a : ι → α | a k = a i} := by
        ext a
        simp only [Finset.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rw [he]
      exact s.measurableSet_biUnion fun k _ =>
        measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply i)
    have hm : Measurable (fun a : ι → α => if a i ∈ s.image a then
        Configuration.countingMeasure ⟨s.image a⟩ else
        Measure.dirac (a i) + Configuration.countingMeasure ⟨s.image a⟩) :=
      ih.ite hp ((Measure.measurable_dirac.comp (measurable_pi_apply i)).add ih)
    convert hm using 1
    funext a
    simp only [Finset.image_insert]
    split_ifs with h
    · rw [Finset.insert_eq_of_mem h]
    · simp only [Configuration.countingMeasure, Finset.sum_insert h]

theorem measurable_image_configuration (s : Finset ι) :
    Measurable (fun a : ι → α => (⟨s.image a⟩ : Configuration α)) := by
  classical
  exact measurable_comap_iff.mpr (measurable_countingMeasure_image s)

omit [DecidableEq α] in
theorem measurable_forwardDifference (F : BoundedBorelObservable (α := α))
    (j : ℕ) : Measurable (fun a : Fin j → α => forwardDifference F j a) := by
  classical
  unfold forwardDifference
  apply Finset.measurable_fun_sum
  intro s _
  exact (F.measurable.comp (measurable_image_configuration s)).const_mul _

end WP.V5.Local.Factorial.InversionProof
