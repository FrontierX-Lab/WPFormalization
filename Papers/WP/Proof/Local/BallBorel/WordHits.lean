import Papers.WP.Proof.Local.BallBorel.Words

/-! Existence of a generated word in a Borel set is detected by the actual
finite counting-power kernel. No atom enumeration or selected decoder occurs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.BallBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof
variable {G : Type u} [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

theorem wordHit_iff_nonzero {m : ℕ} (q : Configuration G) (s : Fin m → Bool)
    (B : Set G) (hB : MeasurableSet B) :
    (∃ a : Fin m → G, (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B) ↔
      countingPower q m (evalWord s ⁻¹' B) ≠ 0 := by
  have he : (∃ a : Fin m → G, (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B) ↔
      ∃ t : Fin m → q.atoms, evalWord s (fun i => (t i).val) ∈ B := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨fun i => ⟨a i, ha i⟩, h⟩
    · rintro ⟨t, ht⟩
      exact ⟨fun i => (t i).val, fun i => (t i).property, ht⟩
  rw [he, countingPower_eq_sum, Measure.finsetSum_apply]
  have hS := (measurable_evalWord s) hB
  simp [Measure.dirac_apply' _ hS, Set.indicator]

theorem measurableSet_wordHit {m : ℕ} (s : Fin m → Bool)
    (B : Set G) (hB : MeasurableSet B) :
    MeasurableSet {q : Configuration G |
      ∃ a : Fin m → G, (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B} := by
  have he : {q : Configuration G |
      ∃ a : Fin m → G, (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B} =
      {q | countingPower q m (evalWord s ⁻¹' B) ≠ 0} := by
    ext q
    exact wordHit_iff_nonzero q s B hB
  rw [he]
  exact (measurableSet_eq_fun
    ((Measure.measurable_coe ((measurable_evalWord s) hB)).comp
      (measurable_countingPower m)) measurable_const).compl

def generatedHits (q : Configuration G) (B : Set G) : Prop :=
  ∃ g ∈ generatedGroup q, g ∈ B

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem generatedHits_iff_words (q : Configuration G) (B : Set G) :
    generatedHits q B ↔ ∃ (m : ℕ) (s : Fin m → Bool) (a : Fin m → G),
      (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B := by
  constructor
  · rintro ⟨g, hg, hB⟩
    obtain ⟨m, s, a, ha, he⟩ := (mem_generated_iff_words q g).mp hg
    exact ⟨m, s, a, ha, he ▸ hB⟩
  · rintro ⟨m, s, a, ha, hB⟩
    exact ⟨evalWord s a, (mem_generated_iff_words q _).mpr ⟨m, s, a, ha, rfl⟩, hB⟩

theorem measurableSet_generatedHits (B : Set G) (hB : MeasurableSet B) :
    MeasurableSet {q : Configuration G | generatedHits q B} := by
  have he : {q : Configuration G | generatedHits q B} =
      ⋃ m : ℕ, ⋃ s : Fin m → Bool,
        {q | ∃ a : Fin m → G, (∀ i, a i ∈ q.atoms) ∧ evalWord s a ∈ B} := by
    ext q
    simp only [Set.mem_ofPred_eq, generatedHits_iff_words, Set.mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun s =>
    measurableSet_wordHit s B hB

end WP.V5.Local.BallBorel
