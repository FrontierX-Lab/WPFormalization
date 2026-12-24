import Papers.WP.Proof.HigherOrder.CanonicalLastStep

/-! Anonymous zero markings leave the nonzero coordinate path unchanged. -/

noncomputable section
namespace WP.HigherOrder
open Finset

theorem beforeCoordinate_append_zero_cusps (d : List ℕ) (n i t : ℕ) (hi : i < d.length) :
    beforeCoordinate (d ++ List.replicate n 0) i t =
      beforeCoordinate d i t ++ List.replicate n 0 := by
  unfold beforeCoordinate
  simp only [List.length_append,List.length_replicate,List.ofFn_add]
  congr 1
  · congr 1
    funext k
    simp only [Fin.coe_cast,Fin.val_castLE]
    by_cases hk : k.val < i
    · simp only [hk,ite_true,List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (hk.trans hi)]
    · simp only [hk,ite_false]
  · conv_rhs => rw [← List.ofFn_const]
    congr 1
    funext k
    have hlt : ¬d.length+k.val < i := by omega
    have hne : d.length+k.val ≠ i := by omega
    simp only [Fin.coe_cast,Fin.val_natAdd,hlt,hne,ite_false,Function.const_apply]

/-- The exact recurrence only increments coordinates in the fixed degree
profile; zeros contribute only to its merger and separating sources. -/
theorem profileAtOrder_append_zero_cusps (P : PsiTheory) (Y : ℝ) (F : HierarchyJet)
    (K : ℕ) (d : List ℕ) (n : ℕ) :
    profileAtOrder P Y F K (d ++ List.replicate n 0) =
      ∑ i ∈ range d.length, ∑ t ∈ range d[i]!,
        adjacentCoefficient P Y F K i (beforeCoordinate d i t ++ List.replicate n 0) := by
  unfold profileAtOrder
  simp only [List.length_append,List.length_replicate,sum_range_add]
  have hTail : (∑ j ∈ range n, ∑ t ∈ range (d ++ List.replicate n 0)[d.length+j]!,
      adjacentCoefficient P Y F K (d.length+j) (beforeCoordinate (d++List.replicate n 0) (d.length+j) t)) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hz : (d ++ List.replicate n 0)[d.length+j]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left,List.getElem?_replicate_of_lt (mem_range.mp hj),Option.getD_some]
    rw [hz,range_zero,sum_empty]
  rw [hTail,add_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hi']
  apply sum_congr rfl
  intro t _
  rw [beforeCoordinate_append_zero_cusps d n i t hi']

end WP.HigherOrder
