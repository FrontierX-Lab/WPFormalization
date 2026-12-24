import Papers.WP.Proof.Marked.CuspSelectedLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Reindex the separating recurrence by the fixed labels and the anonymous
cusp labels. -/

noncomputable section
namespace WP.HigherOrder
open Finset

lemma mem_cuspLabel_prefix (m : ℕ) (I J : Finset ℕ) (i : ℕ) (hi : i < m) :
    i ∈ I ∪ J.map (cuspIndexShift m) ↔ i ∈ I := by
  rw [mem_union]
  constructor
  · rintro (h|h)
    · exact h
    · obtain ⟨j,_,h⟩ := mem_map.mp h
      change m+j=i at h
      omega
  · exact Or.inl

lemma mem_cuspLabel_suffix (m : ℕ) (I J : Finset ℕ) (hI : I ⊆ range m) (j : ℕ) :
    m+j ∈ I ∪ J.map (cuspIndexShift m) ↔ j ∈ J := by
  rw [mem_union]
  constructor
  · rintro (h|h)
    · have h' := mem_range.mp (hI h)
      omega
    · obtain ⟨i,hi,he⟩ := mem_map.mp h
      change m+i=m+j at he
      rwa [show j=i by omega]
  · exact fun h => Or.inr (mem_map.mpr ⟨j,h,rfl⟩)

theorem cuspLabel_partition_card (m : ℕ) (I J : Finset ℕ) (hI : I ⊆ range m) :
    (I ∪ J.map (cuspIndexShift m)).card = I.card+J.card := by
  have hDisj : Disjoint I (J.map (cuspIndexShift m)) := by
    rw [disjoint_left]
    intro x hx hJ
    have hlt := mem_range.mp (hI hx)
    obtain ⟨j,_,he⟩ := mem_map.mp hJ
    change m+j=x at he
    omega
  rw [card_union_of_disjoint hDisj,card_map]

theorem cuspLabel_complement_partition (m n : ℕ) (I J : Finset ℕ) (hI : I ⊆ range m) :
    range (m+n) \ (I ∪ J.map (cuspIndexShift m)) =
      (range m \ I) ∪ (range n \ J).map (cuspIndexShift m) := by
  ext x
  by_cases hx : x < m
  · rw [mem_sdiff,mem_range,mem_cuspLabel_prefix m I J x hx,
      mem_cuspLabel_prefix m (range m \ I) (range n \ J) x hx,mem_sdiff,mem_range]
    simp only [show x < m+n by omega,hx,true_and]
  · let j := x-m
    have hEq : x=m+j := by unfold j; omega
    rw [hEq,mem_sdiff,mem_range,mem_cuspLabel_suffix m I J hI j,
      mem_cuspLabel_suffix m (range m \ I) (range n \ J) sdiff_subset j,mem_sdiff,mem_range,
      Nat.add_lt_add_iff_left]

theorem sum_cuspLabel_subsets {R : Type*} [AddCommMonoid R] (m n : ℕ) (f : Finset ℕ → R) :
    (∑ U ∈ (range (m+n)).powerset, f U) =
      ∑ I ∈ (range m).powerset, ∑ J ∈ (range n).powerset, f (I ∪ J.map (cuspIndexShift m)) := by
  classical
  rw [← sum_product']
  symm
  refine sum_bij (fun u _ => u.1 ∪ u.2.map (cuspIndexShift m)) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hI,hJ⟩ := mem_product.mp hu
    rw [mem_powerset] at hI hJ ⊢
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp (hI hi)) (Nat.le_add_right m n))
    · obtain ⟨j,hj,he⟩ := mem_map.mp hi
      change m+j=i at he
      have hj' := mem_range.mp (hJ hj)
      exact mem_range.mpr (by omega)
  · intro u hu v hv h
    obtain ⟨huI,huJ⟩ := mem_product.mp hu
    obtain ⟨hvI,hvJ⟩ := mem_product.mp hv
    rw [mem_powerset] at huI huJ hvI hvJ
    apply Prod.ext
    · ext i
      by_cases hi : i < m
      · rw [← mem_cuspLabel_prefix m u.1 u.2 i hi,h,mem_cuspLabel_prefix m v.1 v.2 i hi]
      · exact ⟨fun h' => False.elim (hi (mem_range.mp (huI h'))),
          fun h' => False.elim (hi (mem_range.mp (hvI h')))⟩
    · ext j
      rw [← mem_cuspLabel_suffix m u.1 u.2 huI j,h,mem_cuspLabel_suffix m v.1 v.2 hvI j]
  · intro U hU
    have hU' := mem_powerset.mp hU
    let I := U ∩ range m
    let J := (range n).filter (fun j => m+j ∈ U)
    have hI : I ⊆ range m := inter_subset_right
    have hJ : J ⊆ range n := filter_subset _ _
    refine ⟨(I,J),mem_product.mpr ⟨mem_powerset.mpr hI,mem_powerset.mpr hJ⟩,?_⟩
    ext i
    by_cases hi : i < m
    · rw [mem_cuspLabel_prefix m I J i hi]
      simp only [I,mem_inter,mem_range,hi,and_true]
    · let j := i-m
      have h := (Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm
      change i=m+j at h
      rw [h,mem_cuspLabel_suffix m I J hI j]
      simp only [J,mem_filter,mem_range]
      exact and_iff_right_of_imp fun hu => by
        have hh := mem_range.mp (hU' hu)
        omega
  · intro _ _
    rfl

end WP.HigherOrder
