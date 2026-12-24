import Papers.WP.Proof.Local.BallBorel.WordHits

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.BallBorel
open WP.V5.Local.Factorial
variable {G : Type u} [Group G]

def GeneratedTorsionFree (q : Configuration G) : Prop :=
  ∀ g ∈ generatedGroup q, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1

def torsionBad (m : ℕ) : Set G := {g | g ^ m = 1 ∧ g ≠ 1}

theorem generatedTorsionFree_iff (q : Configuration G) :
    GeneratedTorsionFree q ↔ ∀ m : ℕ, 0 < m → ¬generatedHits q (torsionBad m) := by
  constructor
  · intro h m hm
    rintro ⟨g, hg, hp, hn⟩
    exact hn (h g hg m hm hp)
  · intro h g hg m hm hp
    by_contra hn
    exact h m hm ⟨g, hg, hp, hn⟩

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSingletonClass G]

omit [MeasurableInv G] in
theorem measurableSet_torsionBad (m : ℕ) : MeasurableSet (torsionBad (G := G) m) := by
  exact ((measurable_id.pow_const m) (measurableSet_singleton 1)).inter
    (measurableSet_singleton 1).compl

theorem measurableSet_generatedTorsionFree :
    MeasurableSet {q : Configuration G | GeneratedTorsionFree q} := by
  have he : {q : Configuration G | GeneratedTorsionFree q} =
      ⋂ m : ℕ, {q | 0 < m → ¬generatedHits q (torsionBad m)} := by
    ext q
    simp only [Set.mem_ofPred_eq, generatedTorsionFree_iff, Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro m
  by_cases hm : 0 < m
  · simp only [hm, true_implies]
    exact (measurableSet_generatedHits _ (measurableSet_torsionBad m)).compl
  · simp [hm]

end WP.V5.Local.BallBorel
