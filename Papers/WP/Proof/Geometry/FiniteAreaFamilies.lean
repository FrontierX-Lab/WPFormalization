import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Basic.ENNReal.Real

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace WP.Geometry.MeasurePacking

/-- A uniformly positive measurable, pairwise-disjoint family in a finite
measure space has finitely many indices. No enumeration is assumed. -/
theorem finite_family_of_measure_lower_bound {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (hfinite : μ univ ≠ ⊤) (s : Set ι) (pieces : ι → Set X)
    (hm : ∀ i ∈ s, MeasurableSet (pieces i))
    (hd : Set.PairwiseDisjoint s pieces)
    (a : ℝ) (ha : 0 < a) (harea : ∀ i ∈ s, ENNReal.ofReal a ≤ μ (pieces i)) :
    s.Finite := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion μ (ENNReal.ofReal_pos.mpr ha)
    (As := fun i : s => pieces i.val) (fun i => hm i.val i.property)
    (fun i j hij => hd i.property j.property (fun he => hij (Subtype.ext he)))
    (ne_top_of_le_ne_top hfinite (measure_mono (subset_univ _)))
  have he : {i : s | ENNReal.ofReal a ≤ μ (pieces i.val)} = univ := by
    ext i
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact harea i.val i.property
  rw [he] at h
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp h)

/-- Finite additivity gives the quantitative area bound for any finite
subfamily, retaining its actual measure and actual measurable pieces. -/
theorem finset_card_mul_le_measure {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (hfinite : μ univ ≠ ⊤) (s : Finset ι) (pieces : ι → Set X)
    (hm : ∀ i ∈ s, MeasurableSet (pieces i))
    (hd : Set.PairwiseDisjoint (s : Set ι) pieces)
    (a : ℝ) (ha : 0 ≤ a) (harea : ∀ i ∈ s, ENNReal.ofReal a ≤ μ (pieces i)) :
    (s.card : ℝ) * a ≤ (μ univ).toReal := by
  have hsum : (s.card : ℝ≥0∞) * ENNReal.ofReal a ≤ μ univ := by
    calc
      _ = ∑ i ∈ s, ENNReal.ofReal a := by simp
      _ ≤ ∑ i ∈ s, μ (pieces i) := Finset.sum_le_sum harea
      _ = μ (⋃ i ∈ s, pieces i) := (measure_biUnion_finset hd hm).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hr := ENNReal.toReal_mono hfinite hsum
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal ha] using hr

end WP.Geometry.MeasurePacking
