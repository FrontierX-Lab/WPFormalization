import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteBridgeCycleProbability
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedCutRootNormalization

/-! The actual ordinary black-cut-root law on the integer increments in
the conditioned finite Budd–Curien walk. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.CutRootComparison

/-- The original root has one incoming black port. For `K` total black
ports the exploration increment is the number of children minus one. -/
def actualBCOffspringIncrement : Measure ℤ :=
  cutRootDegreeMeasure.map fun K : ℕ => (K : ℤ) - 2

/-- The degree normalization transfers to the distribution of increments. -/
theorem actualBCOffspringIncrement_probability : IsProbabilityMeasure actualBCOffspringIncrement :=
  ⟨by
    rw [actualBCOffspringIncrement,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ]
    exact cutRootDegreeMeasure_total_eq_one⟩

/-- Increment `k-1` has the original weight of an ordinary vertex with
`k` children, including the leaf atom at `-1`. -/
theorem actualBCOffspringIncrement_atom (k : ℕ) :
    actualBCOffspringIncrement {(k : ℤ) - 1} = rawOffspringWeight k := by
  have hPre : (fun K : ℕ => (K : ℤ) - 2) ⁻¹' ({(k : ℤ) - 1} : Set ℤ) = {k + 1} := by
    ext K
    simp only [mem_preimage, mem_singleton_iff]
    omega
  rw [actualBCOffspringIncrement, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), hPre, cutRootDegreeMeasure_succ_atom]

/-- The actual increment law is downward skip-free, as the root always
has at least its incoming black port. -/
theorem actualBCOffspringIncrement_ae_ge_negOne :
    ∀ᵐ v ∂actualBCOffspringIncrement, -1 ≤ v := by
  rw [ae_iff]
  have hPre : (fun K : ℕ => (K : ℤ) - 2) ⁻¹' {v : ℤ | ¬ -1 ≤ v} = {0} := by
    ext K
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    omega
  have hMeas : MeasurableSet ({v | ¬ -1 ≤ v} : Set ℤ) :=
    (countable_univ.mono (subset_univ _)).measurableSet
  rw [actualBCOffspringIncrement, Measure.map_apply (measurable_of_countable _) hMeas,
    hPre, cutRootDegreeMeasure_zero_atom]

/-- The exact finite first-passage identity for the actual normalized
Budd–Curien ordinary offspring distribution. -/
theorem actualBCOffspring_firstPassageWord_probability_mul {n : ℕ} [NeZero n] :
    let ν := Measure.pi (fun _ : Fin n => actualBCOffspringIncrement)
    (n : ℝ≥0∞) * ν (firstPassageWord n) = ν {x | bridgeWordWalk x n = -1} := by
  let : IsProbabilityMeasure actualBCOffspringIncrement := actualBCOffspringIncrement_probability
  exact firstPassageWord_probability_mul actualBCOffspringIncrement

end WP.V5.Brownian.BC.OrdinaryOffspring
