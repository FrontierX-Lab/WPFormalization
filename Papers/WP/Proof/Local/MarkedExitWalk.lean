import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSubtreeExit

/-! In a complete subtree the walk returns to its initial value before the last step. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

theorem read_pending {a : ℕ} {x : List ℕ} (h : ReadsOffspringWord a x 0)
    (i : ℕ) (hi : i < x.length) :
    0 < (a:ℤ) + offspringIncrementSum (x.take i) ∧
    (i + 1 = x.length → (a:ℤ) + offspringIncrementSum (x.take i) = 1) := by
  induction i generalizing x a with
  | zero =>
    cases h with
    | empty => simp at hi
    | step h =>
      simp only [List.take_zero, offspringIncrementSum, List.map_nil, List.sum_nil, add_zero,
        List.length_cons]
      refine ⟨by omega,?_⟩
      intro he
      have hnil := List.length_eq_zero_iff.mp (Nat.succ.inj he.symm)
      rw [hnil] at h
      have := ReadsOffspringWord.nil_iff.mp h
      omega
  | succ i ih =>
    cases h with
    | empty => simp at hi
    | step h =>
      rw [List.length_cons] at hi ⊢
      have hx := ih h (Nat.lt_of_succ_lt_succ hi)
      simp only [offspringIncrementSum,List.take_succ_cons,List.map_cons,List.sum_cons] at hx ⊢
      constructor
      · omega
      · intro he
        have := hx.2 (Nat.succ.inj he)
        omega

theorem read_block {x b c : List ℕ} (h : ReadsOffspringWord 1 x 0)
    (i : ℕ) (hi : i < x.length) :
    ordinaryArityWalkAt (b ++ x ++ c) b.length ≤
      ordinaryArityWalkAt (b ++ x ++ c) (b.length + i) ∧
    (i + 1 = x.length → ordinaryArityWalkAt (b ++ x ++ c) (b.length + i) =
      ordinaryArityWalkAt (b ++ x ++ c) b.length) := by
  have he := read_pending h i hi
  rw [ordinaryArityWalkAt,ordinaryArityWalkAt,List.append_assoc,List.take_left,
    List.take_length_add_append,List.take_append_of_le_length hi.le]
  rw [show offspringIncrementSum (b ++ x.take i) =
    offspringIncrementSum b + offspringIncrementSum (x.take i) by
      simp [offspringIncrementSum]]
  exact ⟨by omega,fun ht => by have := he.2 ht; omega⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
