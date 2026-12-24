import Papers.WP.Proof.HigherOrder.ComplexSeparatingKernelMajorant

/-! Split actual selected marking degrees into a fixed prefix and the
selected anonymous cusp labels. -/

noncomputable section
namespace WP.HigherOrder
open Finset

def cuspIndexShift (m : ℕ) : ℕ ↪ ℕ := ⟨fun j => m+j, by
  intro x y h
  change m + x = m + y at h
  exact Nat.add_left_cancel h⟩

theorem selectedNat_append_zero_cusps (d : List ℕ) (n : ℕ) (I J : Finset ℕ)
    (hI : I ⊆ range d.length) (hJ : J ⊆ range n) :
    selectedNat (d ++ List.replicate n 0) (I ∪ J.map (cuspIndexShift d.length)) =
      selectedNat d I ++ List.replicate J.card 0 := by
  classical
  let m := d.length
  let W := I ∪ J.map (cuspIndexShift m)
  have hBelow (i : ℕ) (hi : i < m) : i ∈ W ↔ i ∈ I := by
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact h
      · obtain ⟨j,_,hj⟩ := mem_map.mp h
        change m + j = i at hj
        omega
    · exact mem_union_left _
  have hAbove (j : ℕ) : m+j ∈ W ↔ j ∈ J := by
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · have hl := mem_range.mp (hI h)
        change m + j < m at hl
        omega
      · obtain ⟨x,hx,hj⟩ := mem_map.mp h
        change m + x = m + j at hj
        rwa [show j=x by omega]
    · exact fun hj => mem_union_right _ (mem_map.mpr ⟨j,hj,rfl⟩)
  have hPrefix : ((List.range m).filter (fun i => i ∈ W)) =
      (List.range m).filter (fun i => i ∈ I) := by
    apply List.filter_congr
    intro i hi
    simp only [hBelow i (List.mem_range.mp hi)]
  have hTail : (((List.range n).map (m+·)).filter (fun i => i ∈ W)) =
      ((List.range n).filter (fun i => i ∈ J)).map (m+·) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply,hAbove]
  have hLen : ((List.range n).filter (fun i => i ∈ J)).length = J.card := by
    simpa only [selectedNat,List.length_map,List.length_replicate] using
      ComplexCanonical.selectedNat_length_eq_card (List.replicate n 0) J
        (by simpa only [List.length_replicate] using hJ)
  change (((List.range (d++List.replicate n 0).length).filter (fun i => i ∈ W)).map
    (fun i => (d++List.replicate n 0)[i]!)) = _
  rw [List.length_append,List.length_replicate,List.range_add,List.filter_append,hPrefix,hTail,
    List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : i < d.length := List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hi']
  · rw [← hLen,← List.map_const]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,Function.const_apply,List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (show d.length ≤ m+j by unfold m; omega)]
    have he : m+j-d.length=j := by unfold m; omega
    rw [he]
    have hj' : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
    simp only [List.getElem?_replicate,hj',ite_true,Option.getD_some]

end WP.HigherOrder
