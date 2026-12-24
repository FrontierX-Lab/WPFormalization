import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic

/-! Countable standard-Borel extension on the original product sigma-algebra.
Disintegrate the consecutive marginals and apply the Ionescu–Tulcea construction.
Biskup Math275D (2025), Theorem2.4; Chin (2019), Theorem1 and its proof,
with the explicitly reviewed standard-Borel coding reduction.
Root exact approval ff193fc0b9999ce073ffe44df4edb3cc6630b4989ee5e08a2385879cd3e726fd.
-/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Local.WindowProbability.Classical
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
theorem countable_probability_extension (E : Type u) [MeasurableSpace E] [StandardBorelSpace E]
    (P : (I : Finset ℕ) → Measure (I → E))
    (hP : ∀ I, IsProbabilityMeasure (P I))
    (hproj : IsProjectiveMeasureFamily (α := fun _ : ℕ => E) P) :
    ∃ μ : Measure (ℕ → E), IsProbabilityMeasure μ ∧
      IsProjectiveLimit (α := fun _ : ℕ => E) μ P := by
  classical
  let History (n : ℕ) := (i : Iic n) → E
  let _ : ∀ n, IsProbabilityMeasure (P (Iic n)) := fun n => hP (Iic n)
  have hNonempty : Nonempty E := by
    by_contra! h
    let _ : IsEmpty E := h
    let _ : IsEmpty (History 0) := ⟨fun x => isEmptyElim (x ⟨0, mem_Iic.mpr le_rfl⟩)⟩
    have hEq : (Set.univ : Set (History 0)) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero (calc
      (1 : ℝ≥0∞) = P (Iic 0) Set.univ := measure_univ.symm
      _ = 0 := by rw [hEq, measure_empty])
  let splitHistory (n : ℕ) (x : History (n+1)) :=
    (frestrictLe₂ (π := fun _ => E) (Nat.le_succ n) x, x ⟨n+1, mem_Iic.mpr le_rfl⟩)
  have hSplit (n : ℕ) : Measurable (splitHistory n) :=
    (measurable_frestrictLe₂ (X := fun _ => E) (Nat.le_succ n)).prodMk (measurable_pi_apply _)
  let joinHistory (n : ℕ) (x : History n × E) (i : Iic (n+1)) : E :=
    if h : (i : ℕ) ≤ n then x.1 ⟨i, mem_Iic.mpr h⟩ else x.2
  have hJoin (n : ℕ) : Measurable (joinHistory n) := by
    apply Measurable.of_eval
    intro i
    by_cases h : (i : ℕ) ≤ n
    · simpa [joinHistory, h, Function.comp_def] using
        (measurable_pi_apply (⟨i, mem_Iic.mpr h⟩ : Iic n)).comp
          (measurable_fst : Measurable (Prod.fst : History n × E → History n))
    · simpa [joinHistory, h] using
        (measurable_snd : Measurable (Prod.snd : History n × E → E))
  have hInverse (n : ℕ) : joinHistory n ∘ splitHistory n = id := by
    funext x i
    by_cases h : (i : ℕ) ≤ n
    · simp only [Function.comp_apply, joinHistory, dite_eq_left h, splitHistory, frestrictLe₂_apply,
        id_eq]
    · have hi : (i : ℕ) ≤ n + 1 := mem_Iic.mp i.property
      have he : (⟨n+1, mem_Iic.mpr le_rfl⟩ : Iic (n+1)) = i := Subtype.ext (by change n+1 = (i : ℕ); omega)
      simp only [Function.comp_apply, joinHistory, dite_eq_right h, splitHistory, he, id_eq]
  let Q (n : ℕ) : Measure (History n × E) := (P (Iic (n+1))).map (splitHistory n)
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure ((P (Iic (n+1))).map (splitHistory n)))
  let K (n : ℕ) := (Q n).condKernel
  let _ : ∀ n, IsMarkovKernel (K n) := fun n => inferInstanceAs (IsMarkovKernel (Q n).condKernel)
  have hQfst (n : ℕ) : (Q n).fst = P (Iic n) := by
    change ((P (Iic (n+1))).map (splitHistory n)).fst = P (Iic n)
    exact (Measure.fst_map_prodMk (measurable_frestrictLe₂ (X := fun _ => E) (Nat.le_succ n))
      (measurable_pi_apply _)).trans
      (hproj (Iic (n+1)) (Iic n) (Iic_subset_Iic.mpr (Nat.le_succ n))).symm
  have hDis (n : ℕ) : (P (Iic n)) ⊗ₘ K n = Q n := by
    rw [← hQfst n]
    exact (Q n).disintegrate (K n)
  let e₀ : History 0 ≃ᵐ E := MeasurableEquiv.piUnique (fun _ : Iic 0 => E)
  let p₀ : Measure E := (P (Iic 0)).map e₀
  let _ : IsProbabilityMeasure p₀ := inferInstanceAs (IsProbabilityMeasure ((P (Iic 0)).map e₀))
  let ν := Kernel.trajMeasure (X := fun _ => E) p₀ K
  have hWindow (n : ℕ) : ν.map (frestrictLe (π := fun _ => E) n) = P (Iic n) := by
    induction n with
    | zero =>
        simp only [ν, Kernel.trajMeasure]
        rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp]
        change (p₀.map e₀.symm) = _
        change ((P (Iic 0)).map e₀).map e₀.symm = _
        rw [Measure.map_map e₀.symm.measurable e₀.measurable,
          e₀.symm_comp_self, Measure.map_id]
    | succ n ih =>
        have hProj : splitHistory n ∘ frestrictLe (π := fun _ => E) (n+1) =
            fun x : ℕ → E => (frestrictLe (π := fun _ => E) n x, x (n+1)) := rfl
        have hRec := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ => E) (κ := K) (μ₀ := p₀) (a := n)
        change ν.map (frestrictLe (π := fun _ => E) n) ⊗ₘ K n = _ at hRec
        rw [ih, hDis n, ← hProj, ← Measure.map_map (hSplit n) (measurable_frestrictLe (X := fun _ => E) (n+1))] at hRec
        have hMap := congrArg (Measure.map (joinHistory n)) hRec.symm
        rw [show Q n = (P (Iic (n+1))).map (splitHistory n) from rfl,
          Measure.map_map (hJoin n) (hSplit n), Measure.map_map (hJoin n) (hSplit n),
          hInverse n, Measure.map_id, Measure.map_id] at hMap
        exact hMap
  refine ⟨ν, inferInstance, fun I => ?_⟩
  let J := insert 0 I
  have hJ : J.Nonempty := ⟨0, by simp [J]⟩
  let n := J.max' hJ
  have hSub : I ⊆ Iic n := fun i hi => mem_Iic.mpr (J.le_max' i (mem_insert_of_mem hi))
  calc
    ν.map (I.restrict (π := fun _ => E)) =
        (ν.map (frestrictLe (π := fun _ => E) n)).map (restrict₂ (π := fun _ => E) hSub) :=
      (Measure.map_map (μ := ν) (measurable_restrict₂ (X := fun _ => E) hSub)
        (measurable_frestrictLe (X := fun _ => E) n)).symm
    _ = P I := by rw [hWindow n, ← hproj]
end WP.V5.Local.WindowProbability.Classical
