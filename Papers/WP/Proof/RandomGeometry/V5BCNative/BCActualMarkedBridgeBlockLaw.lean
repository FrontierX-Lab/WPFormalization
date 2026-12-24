import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUniformLocalLimit

/-! Exact block laws for the original marked angular bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The product law of the original marked vertices before the bridge endpoint is fixed. -/
abbrev actualMarkedWordProbability (n : ℕ) : Measure (Fin n → ℕ × ℕ) :=
  Measure.pi fun _ : Fin n => actualBCMarkedOffspring

/-- Both actual lattice displacements of a finite word of marked vertices. -/
abbrev actualMarkedWordSum {n : ℕ} (x : Fin n → ℕ × ℕ) : ℤ × ℤ :=
  ∑ i, actualBCMarkedOffspringStep (x i)

/-- Split the original vertex list into its first and last consecutive blocks. -/
def actualMarkedWordPartition (m k : ℕ) :
    (Fin (m + k) → ℕ × ℕ) ≃ᵐ ((Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + k) => ℕ × ℕ)
    finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℕ × ℕ))

/-- Both blocks retain the original independent step law. -/
theorem measurePreserving_actualMarkedWordPartition (m k : ℕ) :
    MeasurePreserving (actualMarkedWordPartition m k) (actualMarkedWordProbability (m + k))
      ((actualMarkedWordProbability m).prod (actualMarkedWordProbability k)) := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  exact (measurePreserving_sumPiEquivProdPi
    (X := fun _ : Fin m ⊕ Fin k => ℕ × ℕ) (fun _ => actualBCMarkedOffspring)).comp
      (measurePreserving_piCongrLeft
        (α := fun _ : Fin (m + k) => ℕ × ℕ) (fun _ => actualBCMarkedOffspring)
        finSumFinEquiv).symm

/-- Splitting the word preserves the exact two-coordinate endpoint. -/
theorem actualMarkedWordSum_partition (m k : ℕ) (x : Fin (m + k) → ℕ × ℕ) :
    actualMarkedWordSum x = actualMarkedWordSum (actualMarkedWordPartition m k x).1 +
      actualMarkedWordSum (actualMarkedWordPartition m k x).2 := by
  unfold actualMarkedWordSum
  rw [Fin.sum_univ_add]
  rfl

/-- The first block of the original marked bridge has the exact terminal
weight of its remaining independent block, at the residual endpoint. -/
theorem actualMarkedBridge_firstBlock (m k : ℕ) (B : Set (Fin m → ℕ × ℕ)) (z : ℤ × ℤ) :
    actualMarkedWordProbability (m + k)
        {x | (actualMarkedWordPartition m k x).1 ∈ B ∧ actualMarkedWordSum x = z} =
      ∫⁻ a in B, actualMarkedWordProbability k
        {b | actualMarkedWordSum b = z - actualMarkedWordSum a} ∂actualMarkedWordProbability m := by
  let μ := actualMarkedWordProbability m
  let ν := actualMarkedWordProbability k
  let p := actualMarkedWordPartition m k
  let S : Set ((Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
    {y | y.1 ∈ B ∧ actualMarkedWordSum y.1 + actualMarkedWordSum y.2 = z}
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hS : MeasurableSet S := S.to_countable.measurableSet
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hp : MeasurePreserving p (actualMarkedWordProbability (m + k)) (μ.prod ν) :=
    measurePreserving_actualMarkedWordPartition m k
  have hPre : p ⁻¹' S =
      {x | (actualMarkedWordPartition m k x).1 ∈ B ∧ actualMarkedWordSum x = z} := by
    ext x
    change (_ ∧ actualMarkedWordSum (p x).1 + actualMarkedWordSum (p x).2 = z) ↔
      (_ ∧ actualMarkedWordSum x = z)
    rw [← actualMarkedWordSum_partition]
  rw [← hPre, ← Measure.map_apply hp.measurable hS, hp.map_eq, Measure.prod_apply hS]
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ B
  · rw [indicator_of_mem ha]
    congr 1
    ext b
    change (a ∈ B ∧ actualMarkedWordSum a + actualMarkedWordSum b = z) ↔ _
    rw [and_iff_right ha, add_comm, ← eq_sub_iff_add_eq]
    rfl
  · rw [indicator_of_notMem ha]
    have hEmpty : {b | (a, b) ∈ S} = ∅ := by
      ext b
      change (a ∈ B ∧ _) ↔ b ∈ (∅ : Set (Fin k → ℕ × ℕ))
      simp [ha]
    change ν {b | (a, b) ∈ S} = 0
    rw [hEmpty, measure_empty]

/-- The last block of the original marked bridge has the exact terminal
weight of the first independent block at the residual endpoint. -/
theorem actualMarkedBridge_lastBlock (m k : ℕ) (B : Set (Fin k → ℕ × ℕ)) (z : ℤ × ℤ) :
    actualMarkedWordProbability (m + k)
        {x | (actualMarkedWordPartition m k x).2 ∈ B ∧ actualMarkedWordSum x = z} =
      ∫⁻ b in B, actualMarkedWordProbability m
        {a | actualMarkedWordSum a = z - actualMarkedWordSum b} ∂actualMarkedWordProbability k := by
  let μ := actualMarkedWordProbability m
  let ν := actualMarkedWordProbability k
  let p := actualMarkedWordPartition m k
  let S : Set ((Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
    {y | y.2 ∈ B ∧ actualMarkedWordSum y.1 + actualMarkedWordSum y.2 = z}
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hS : MeasurableSet S := S.to_countable.measurableSet
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hp : MeasurePreserving p (actualMarkedWordProbability (m + k)) (μ.prod ν) :=
    measurePreserving_actualMarkedWordPartition m k
  have hPre : p ⁻¹' S =
      {x | (actualMarkedWordPartition m k x).2 ∈ B ∧ actualMarkedWordSum x = z} := by
    ext x
    change (_ ∧ actualMarkedWordSum (p x).1 + actualMarkedWordSum (p x).2 = z) ↔
      (_ ∧ actualMarkedWordSum x = z)
    rw [← actualMarkedWordSum_partition]
  rw [← hPre, ← Measure.map_apply hp.measurable hS, hp.map_eq, Measure.prod_apply_symm hS]
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro b
  by_cases hb : b ∈ B
  · rw [indicator_of_mem hb]
    congr 1
    ext a
    change (b ∈ B ∧ actualMarkedWordSum a + actualMarkedWordSum b = z) ↔ _
    rw [and_iff_right hb, ← eq_sub_iff_add_eq]
    rfl
  · rw [indicator_of_notMem hb]
    have hEmpty : {a | (a, b) ∈ S} = ∅ := by
      ext a
      change (b ∈ B ∧ _) ↔ a ∈ (∅ : Set (Fin m → ℕ × ℕ))
      simp [hb]
    change μ {a | (a, b) ∈ S} = 0
    rw [hEmpty, measure_empty]

end WP.V5.Brownian.BC.OrdinaryOffspring
