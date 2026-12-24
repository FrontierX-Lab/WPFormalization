import Mathlib.MeasureTheory.Measure.Restrict

/-! A measure on an increasing measurable exhaustion, assembled by its
successive disjoint layers and agreeing with each original restriction. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.MeasuredGeometry.PolishConstruction

variable {Z : Type*} [MeasurableSpace Z]

/-- Glue measures supported on increasing stages when the next measure
restricts to the previous measure exactly. -/
theorem exists_measure_of_increasing_restrictions
    (B : ℕ → Set Z) (hB : ∀ n, MeasurableSet (B n)) (hMono : Monotone B)
    (ν : ℕ → Measure Z) (hν : ∀ n, (ν n).restrict (B n) = ν n)
    (hCompat : ∀ n, (ν (n + 1)).restrict (B n) = ν n) :
    ∃ μ : Measure Z, ∀ n, μ.restrict (B n) = ν n := by
  let layer : ℕ → Measure Z
    | 0 => ν 0
    | n + 1 => (ν (n + 1)).restrict (B n)ᶜ
  have hLayerPrefix (n : ℕ) : ∑ j ∈ Finset.range (n + 1), layer j = ν n := by
    induction n with
    | zero => simp [layer]
    | succ n =>
      rw [Finset.sum_range_succ, ‹∑ j ∈ Finset.range (n + 1), layer j = ν n›]
      change ν n + (ν (n + 1)).restrict (B n)ᶜ = ν (n + 1)
      rw [← hCompat n, Measure.restrict_add_restrict_compl (hB n)]
  refine ⟨Measure.sum layer, fun n => Measure.ext fun S hS => ?_⟩
  rw [Measure.restrict_apply hS, Measure.sum_apply layer (hS.inter (hB n))]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj => ?_)]
  · rw [← Measure.finsetSum_apply, hLayerPrefix,
      ← Measure.restrict_apply hS, hν]
  · have hj' : n < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    cases j with
    | zero => omega
    | succ j =>
      have hSub : B n ⊆ B j := hMono (Nat.le_of_lt_succ hj')
      change (ν (j + 1)).restrict (B j)ᶜ (S ∩ B n) = 0
      rw [Measure.restrict_apply (hS.inter (hB n))]
      apply measure_mono_null (t := ∅) _ measure_empty
      intro z hz
      exact (hz.2 (hSub hz.1.2)).elim

end WP.V5.MeasuredGeometry.PolishConstruction
