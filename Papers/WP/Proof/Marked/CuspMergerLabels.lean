import Papers.WP.Proof.HigherOrder.Triangular

/-! Separate fixed marking labels from the zero-marking multiplicity of the
actual formal merger row. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

theorem mergerSeries_append_zero_cusps (Y : ℝ) (F : HierarchyJet)
    (t : ℕ) (d : List ℕ) (n : ℕ) :
    let kernel (a : ℕ) (tail : List ℕ) := coefficientSum (fun l =>
      if 1 ≤ t+a+l then PowerSeries.C (weight Y l) *
        complexityShift 1 (F.profile ((t+a+l-1)::tail)) else 0)
    mergerSeries Y F t (d++List.replicate n 0) =
      PowerSeries.C (A Y)*shiftVariable 1*complexityShift 1 (F.cusp (d.length+n))*
        ((∑ i ∈ range d.length, PowerSeries.C (2*(d[i]!:ℝ)+1)*
          kernel d[i]! (d.eraseIdx i++List.replicate n 0))+
          n • kernel 0 (d++List.replicate (n-1) 0)) := by
  dsimp only
  unfold mergerSeries
  simp only [List.length_append,List.length_replicate,sum_range_add]
  congr 1
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [List.eraseIdx_append_of_lt_length hi']
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hi']
  · calc
      _ = ∑ _i ∈ range n, coefficientSum (fun l =>
          if 1 ≤ t+0+l then PowerSeries.C (weight Y l) *
            complexityShift 1 (F.profile ((t+0+l-1)::(d++List.replicate (n-1) 0))) else 0) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have hz : (d++List.replicate n 0)[d.length+i]! = 0 := by
          rw [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left,List.getElem?_replicate_of_lt hi',Option.getD_some]
        rw [hz,List.eraseIdx_append_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
        simp only [List.eraseIdx_replicate,hi',ite_true,Nat.cast_zero,mul_zero,zero_add,
          map_one,one_mul]
      _ = _ := by rw [sum_const,card_range]

end WP.HigherOrder
