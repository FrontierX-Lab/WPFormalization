import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberOddConnected

/-! Interleaving numerical coefficients for separating cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting.Numerical

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem pair_blocks (g h : ℕ) (x : ℝ) (A B : List ℝ) {m : ℕ}
    (ha : A.length = n) (hb : B.length = m) :
    pairSum g h x A B = ∑ d ∈ WP.degreeTuples g (n+1), ∑ e ∈ WP.degreeTuples h (m+1),
      (coeff g d * block (rest d) A * (coeff h e * block (rest e) B)) *
        Moments.both (d 0) (e 0) x := by
  subst n m
  simp only [pairSum, one_block]

theorem odd_pair (g h n : ℕ) (p : ℕ → Bool) :
    OddPolynomial (n+1) (fun L => L.head! * pairSum g h L.head!
      (choose p L.tail) (choose (fun i => !p i) L.tail)) := by
  let q := fun i => !p i
  let a := selectedCount p n
  let b := selectedCount q n
  let F (d : Fin (a+1) → ℕ) (e : Fin (b+1) → ℕ) (L : List ℝ) :=
    (coeff g d * coeff h e) * (L.head! * (block (rest d) (choose p L.tail) *
      block (rest e) (choose q L.tail) * Moments.both (d 0) (e 0) L.head!))
  have he (d : Fin (a+1) → ℕ) (e : Fin (b+1) → ℕ) : OddPolynomial (n+1) (F d e) :=
    ((odd_partition p (rest_length d) (rest_length e)).both (d 0) (e 0)).scale _
  refine (odd_sum (WP.degreeTuples g (a+1))
    (fun d L => ∑ e ∈ WP.degreeTuples h (b+1), F d e L)
    (fun d _ => odd_sum _ (F d) (fun e _ => he d e))).congr ?_
  intro L hl
  have ht : L.tail.length = n := by rw [List.length_tail, hl, Nat.add_sub_cancel]
  have hp : (choose p L.tail).length = a := by rw [choose_count, ht]
  have hq : (choose q L.tail).length = b := by rw [choose_count, ht]
  rw [pair_blocks g h _ _ _ hp hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by unfold F; ring

end Cutting.Numerical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
