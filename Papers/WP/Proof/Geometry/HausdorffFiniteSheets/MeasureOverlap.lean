import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Order.Disjointed
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory
namespace WP.V5.Stage1.FiniteSheetMeasure

/-- A countable measurable cover with no point in three distinct members
has total measured multiplicity at most two. This is a real measure bound;
no geometric or desired-area conclusion is assumed. -/
theorem tsum_measure_le_twice_union_of_no_triple
    {X : Type u} [MeasurableSpace X] (μ : Measure X) (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n))
    (hthree : ∀ i j k : ℕ, i < j → j < k → ∀ x, x ∈ A i → x ∈ A j → x ∈ A k → False) :
    (∑' n, μ (A n)) ≤ 2 * μ (⋃ n, A n) := by
  classical
  let C : ℕ → Set X := fun n => A n \ disjointed A n
  have hBm (n : ℕ) : MeasurableSet (disjointed A n) := MeasurableSet.disjointed hA n
  have hCm (n : ℕ) : MeasurableSet (C n) := (hA n).diff (hBm n)
  have hCd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have dup (n : ℕ) (hxn : x ∈ C n) : ∃ k < n, x ∈ A k := by
      have hnB := hxn.2
      rw [disjointed_eq_inter_compl] at hnB
      by_contra hn
      apply hnB
      refine ⟨hxn.1,mem_iInter₂.mpr ?_⟩
      intro k hk hxk
      exact hn ⟨k,hk,hxk⟩
    rcases lt_or_gt_of_ne hij with hi | hj
    · obtain ⟨k,hk,hxk⟩ := dup i hxi
      exact hthree k i j hk hi x hxk hxi.1 hxj.1
    · obtain ⟨k,hk,hxk⟩ := dup j hxj
      exact hthree k j i hk hj x hxk hxj.1 hxi.1
  have hBsum : (∑' n, μ (disjointed A n)) = μ (⋃ n, A n) := by
    rw [←measure_iUnion (disjoint_disjointed A) hBm,iUnion_disjointed]
  have hCsum : (∑' n, μ (C n)) ≤ μ (⋃ n, A n) := by
    rw [←measure_iUnion hCd hCm]
    apply measure_mono
    exact iUnion_mono (fun n => sdiff_subset)
  have heq (n : ℕ) : μ (A n) = μ (disjointed A n) + μ (C n) := by
    have h := measure_inter_add_sdiff (μ := μ) (A n) (hBm n)
    have hAB : A n ∩ disjointed A n = disjointed A n :=
      inter_eq_right.mpr (disjointed_subset A n)
    simpa only [hAB,C] using h.symm
  simp_rw [heq]
  rw [ENNReal.tsum_add,hBsum,two_mul]
  exact add_le_add le_rfl hCsum

end WP.V5.Stage1.FiniteSheetMeasure
