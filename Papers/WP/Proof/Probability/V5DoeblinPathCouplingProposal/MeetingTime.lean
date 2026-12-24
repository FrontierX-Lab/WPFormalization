module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Measurable first agreement time as a function of the two actual paths. -/

public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.Probability.DoeblinPathCouplingProposal

variable {E : Type} [MeasurableSpace E] [MeasurableEq E]

abbrev PathPair (E : Type) := (ℕ → E) × (ℕ → E)

private def agreement (m i : ℕ) (ω : PathPair E) : Prop := ω.1 (m * i) = ω.2 (m * i)

private theorem measurableSet_agreement (m i : ℕ) :
    MeasurableSet {ω : PathPair E | agreement m i ω} :=
  measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_snd)

private def firstAgreement (m : ℕ) (ω : PathPair E) : ℕ := by
  classical
  exact if h : ∃ i, agreement m i ω then Nat.find h else 0

private theorem measurable_firstAgreement (m : ℕ) : Measurable (firstAgreement (E := E) m) := by
  classical
  have hNever : MeasurableSet {ω : PathPair E | ¬ ∃ i, agreement m i ω} := by
    have h : {ω : PathPair E | ¬ ∃ i, agreement m i ω} = (⋃ i : ℕ, {ω | agreement m i ω})ᶜ := by
      ext ω
      simp
    rw [h]
    exact (MeasurableSet.iUnion fun i => measurableSet_agreement m i).compl
  have hLe (j : ℕ) : MeasurableSet {ω : PathPair E | firstAgreement m ω ≤ j} := by
    have h : {ω : PathPair E | firstAgreement m ω ≤ j} =
        {ω | ¬ ∃ i, agreement m i ω} ∪ ⋃ i : Finset.Iic j, {ω | agreement m i.val ω} := by
      ext ω
      simp only [mem_union, mem_iUnion, Set.mem_ofPred_eq]
      by_cases hω : ∃ i, agreement m i ω
      · have hFind : firstAgreement m ω = Nat.find hω := by
          unfold firstAgreement
          rw [dite_eq_left hω]
        rw [hFind, Nat.find_le_iff]
        constructor
        · rintro ⟨i, hij, hi⟩
          exact Or.inr ⟨⟨i, Finset.mem_Iic.2 hij⟩, hi⟩
        · rintro (hne | ⟨i, hi⟩)
          · exact (hne hω).elim
          · exact ⟨i.val, Finset.mem_Iic.1 i.property, hi⟩
      · have hZero : firstAgreement m ω = 0 := by
          unfold firstAgreement
          rw [dite_eq_right hω]
        rw [hZero]
        exact ⟨fun _ => Or.inl hω, fun _ => Nat.zero_le j⟩
    rw [h]
    exact hNever.union (MeasurableSet.iUnion fun i => measurableSet_agreement m i.val)
  apply measurable_to_countable'
  intro j
  cases j with
  | zero =>
    convert hLe 0 using 1
    ext ω
    simp
  | succ j =>
    convert (hLe (j + 1)).inter (hLe j).compl using 1
    ext ω
    change firstAgreement m ω = j + 1 ↔ firstAgreement m ω ≤ j + 1 ∧ ¬ firstAgreement m ω ≤ j
    omega

/-- Agreement on the sampling grid, with geometric failure and absorption,
produces the exact measurable full-path time and real-valued tail. -/
theorem exists_measurable_meeting_from_grid (Q : Measure (PathPair E)) [IsProbabilityMeasure Q]
    (m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hGrid : ∀ i : ℕ, Q.real {ω | ω.1 (m * i) ≠ ω.2 (m * i)} ≤ (1 - ε) ^ i)
    (hAbsorb : ∀ᵐ ω ∂Q, ∀ i n : ℕ, m * i ≤ n → ω.1 (m * i) = ω.2 (m * i) → ω.1 n = ω.2 n) :
    ∃ T : PathPair E → ℕ, Measurable T ∧
      (∀ᵐ ω ∂Q, ∀ n, T ω ≤ n → ω.1 n = ω.2 n) ∧
      (∀ i : ℕ, Q.real {ω | m * i < T ω} ≤ (1 - ε) ^ i) := by
  classical
  have hHit : ∀ᵐ ω ∂Q, ∃ i, agreement m i ω := by
    rw [ae_iff]
    by_contra hNonzero
    let bad := {ω : PathPair E | ¬ ∃ i, agreement m i ω}
    have hBad : 0 < Q.real bad := ENNReal.toReal_pos hNonzero (measure_ne_top Q bad)
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hBad (sub_lt_self (1 : ℝ) hε)
    have hSubset : bad ⊆ {ω : PathPair E | ω.1 (m * i) ≠ ω.2 (m * i)} :=
      fun _ hω he => hω ⟨i, he⟩
    exact (not_lt_of_ge ((measureReal_mono hSubset).trans (hGrid i))) hi
  let T : PathPair E → ℕ := fun ω => m * firstAgreement m ω
  refine ⟨T, (measurable_of_countable fun i : ℕ => m * i).comp
    (measurable_firstAgreement m), ?_, ?_⟩
  · filter_upwards [hHit, hAbsorb] with ω hω ha
    intro n hn
    have ht : T ω = m * Nat.find hω := by simp [T, firstAgreement, hω]
    exact ha (Nat.find hω) n (ht ▸ hn) (Nat.find_spec hω)
  · intro i
    have hSubset : {ω : PathPair E | m * i < T ω} ⊆
        {ω : PathPair E | ω.1 (m * i) ≠ ω.2 (m * i)} := by
      intro ω hω he
      have hExists : ∃ j, agreement m j ω := ⟨i, he⟩
      have hIndex : Nat.find hExists ≤ i := Nat.find_min' hExists he
      have ht : T ω = m * Nat.find hExists := by simp [T, firstAgreement, hExists]
      exact (not_lt_of_ge (ht.symm ▸ Nat.mul_le_mul_left m hIndex)) hω
    exact (measureReal_mono hSubset).trans (hGrid i)

end WP.Probability.DoeblinPathCouplingProposal
