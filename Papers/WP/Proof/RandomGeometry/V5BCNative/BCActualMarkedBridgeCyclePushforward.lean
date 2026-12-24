import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeCyclicInterpolation

/-! The genuine rotation pushes the entire marked product bridge onto first-passage words. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ

/-- First-passage words at the original joint lattice endpoint. -/
def actualMarkedBridgeFirstPassage {n : ℕ} (z : ℤ × ℤ) : Set (Word n) :=
  {x | actualMarkedWordSum x = z ∧
    ∀ j : Fin n, 0 ≤ actualMarkedBridgeIntegerArityPartialSum x j.val}

/-- Select the original good rotation using the marked steps themselves. -/
def actualMarkedBridgeSelectGoodWord {n : ℕ} (hn : 0 < n) (x : Word n) : Word n :=
  actualMarkedBridgeRotateWord (actualMarkedBridgeGoodRotation hn x) x

private theorem rotated_firstPassage_iff {n : ℕ} (i : Fin n) (x : Word n)
    (z : ℤ × ℤ) (hz : z.1 = -1) :
    actualMarkedBridgeRotateWord i x ∈ actualMarkedBridgeFirstPassage z ↔
      actualMarkedWordSum x = z ∧
        ∀ j, 0 ≤ bridgeCyclicPrefix
          (fun m => actualMarkedBridgeIntegerArityPartialSum x m.val) i j := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  change (actualMarkedWordSum (actualMarkedBridgeRotateWord i x) = z ∧
    ∀ j : Fin n, 0 ≤ actualMarkedBridgeIntegerArityPartialSum (actualMarkedBridgeRotateWord i x)
      j.val) ↔ _
  rw [actualMarkedBridgeRotateWord_sum]
  apply and_congr_right
  intro hx
  have hEnd : (actualMarkedWordSum x).1 = -1 := (congrArg Prod.fst hx).trans hz
  constructor
  · intro h j
    obtain ⟨m, rfl⟩ := (Equiv.addLeft i).surjective j
    exact (actualMarkedBridgeRotateWord_prefix i m x hEnd) ▸ h m
  · intro h m
    rw [actualMarkedBridgeRotateWord_prefix i m x hEnd]
    exact h _

private theorem rotated_firstPassage_iff_selected {n : ℕ} (hn : 0 < n) (i : Fin n)
    (x : Word n) (z : ℤ × ℤ) (hz : z.1 = -1) :
    actualMarkedBridgeRotateWord i x ∈ actualMarkedBridgeFirstPassage z ↔
      actualMarkedWordSum x = z ∧ i = actualMarkedBridgeGoodRotation hn x := by
  rw [rotated_firstPassage_iff i x z hz]
  apply and_congr_right
  intro _
  exact ⟨(bridge_existsUnique_nonnegative_rotation hn _).choose_spec.2 i,
    fun hi => hi.symm ▸ actualMarkedBridgeGoodRotation_spec hn x⟩

/-- The original joint endpoint restriction, pushed forward by the selected rotation, equals
the original marked first-passage restriction times the exact cyclic multiplicity. -/
theorem actualMarkedBridgeSelectGoodWord_restrict_map {n : ℕ} (hn : 0 < n)
    (z : ℤ × ℤ) (hz : z.1 = -1) :
    ((actualMarkedWordProbability n).restrict {x | actualMarkedWordSum x = z}).map
      (actualMarkedBridgeSelectGoodWord hn) =
      (n : ℝ≥0∞) • (actualMarkedWordProbability n).restrict (actualMarkedBridgeFirstPassage z) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let μ := actualMarkedWordProbability n
  let A := {x : Word n | actualMarkedWordSum x = z}
  let G := actualMarkedBridgeFirstPassage (n := n) z
  let F := actualMarkedBridgeSelectGoodWord hn
  ext B hB
  change ((μ.restrict A).map F) B = ((n : ℝ≥0∞) • μ.restrict G) B
  rw [Measure.map_apply (measurable_of_countable _) hB,
    Measure.restrict_apply (F ⁻¹' B).to_countable.measurableSet,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
  let E (i : Fin n) := actualMarkedBridgeRotateWord i ⁻¹' (B ∩ G)
  have hE (i : Fin n) (x : Word n) : x ∈ E i ↔
      F x ∈ B ∧ x ∈ A ∧ i = actualMarkedBridgeGoodRotation hn x := by
    change actualMarkedBridgeRotateWord i x ∈ B ∩ G ↔ _
    rw [mem_inter_iff, rotated_firstPassage_iff_selected hn i x z hz]
    constructor
    · rintro ⟨hx, hSum, rfl⟩
      exact ⟨hx, hSum, rfl⟩
    · rintro ⟨hx, hSum, rfl⟩
      exact ⟨hx, hSum, rfl⟩
  have hUnion : (⋃ i, E i) = F ⁻¹' B ∩ A := by
    ext x
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨((hE i x).1 hi).1, ((hE i x).1 hi).2.1⟩
    · rintro ⟨hx, hA⟩
      exact mem_iUnion.mpr ⟨actualMarkedBridgeGoodRotation hn x, (hE _ x).2 ⟨hx, hA, rfl⟩⟩
  have hDisj : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (((hE i x).1 hi).2.2.trans (((hE j x).1 hj).2.2).symm)
  have hMass (i : Fin n) : μ (E i) = μ (B ∩ G) := by
    have hPres : MeasurePreserving (actualMarkedBridgeRotateWord i) μ μ :=
      (measurePreserving_piCongrLeft (fun _ : Fin n => actualBCMarkedOffspring)
        (Equiv.addLeft i)).symm
    exact hPres.measure_preimage (B ∩ G).to_countable.measurableSet.nullMeasurableSet
  rw [← hUnion, measure_iUnion hDisj (fun i => (E i).to_countable.measurableSet)]
  simp only [hMass, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The exact conditioned marked-word law is pushed to the actual first-passage restriction
with the corresponding cyclic normalization. -/
theorem actualMarkedBridgeConditioned_map_goodWord {n : ℕ} (hn : 0 < n)
    (z : ℤ × ℤ) (hz : z.1 = -1) :
    (actualMarkedBridgeConditioned n z).map (actualMarkedBridgeSelectGoodWord hn) =
      (((actualMarkedWordProbability n) {x | actualMarkedWordSum x = z})⁻¹ * n) •
        (actualMarkedWordProbability n).restrict (actualMarkedBridgeFirstPassage z) := by
  unfold actualMarkedBridgeConditioned
  dsimp only
  rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    actualMarkedBridgeSelectGoodWord_restrict_map hn z hz, smul_smul]

end WP.V5.Brownian.BC.OrdinaryOffspring
