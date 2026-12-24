import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberFiniteLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOddConnected

/-! Odd expansions for connected terms of the numerical model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting.Numerical

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem odd_lifted (g n : ℕ) : OddPolynomial n (lifted g) := by
  refine (odd_sum (WP.degreeTuples g n) (fun d L => coeff g d * block (List.ofFn d) L)
    (fun d _ => (odd_block List.length_ofFn).scale _)).congr ?_
  intro L hl
  rw [lifted_blocks, hl]

theorem one_block (g : ℕ) (L : List ℝ) (d : Fin (L.length + 1) → ℕ) :
    oneCoeff g L d = coeff g d * block (rest d) L := by
  rw [oneCoeff, oddProduct_block, List.ofFn_get]
  rfl

theorem two_block (g : ℕ) (L : List ℝ) (d : Fin (L.length + 2) → ℕ) :
    twoCoeff g L d = coeff g d * block (rest fun i => d i.succ) L := by
  rw [twoCoeff, oddProduct_block, List.ofFn_get]
  rfl

theorem handle_blocks (g : ℕ) (x : ℝ) (L : List ℝ) (hl : L.length = n) :
    handleSum g x L = ∑ d ∈ WP.degreeTuples g (n+2),
      coeff g d * block (rest fun i => d i.succ) L * Moments.both (d 0) (d 1) x := by
  subst n
  simp only [handleSum, two_block]

theorem edge_blocks (g : ℕ) (x y : ℝ) (L : List ℝ) (hl : L.length = n) :
    edgeSum g x y L = ∑ d ∈ WP.degreeTuples g (n+1),
      coeff g d * block (rest d) L * Moments.single (d 0) x y := by
  subst n
  simp only [edgeSum, one_block]

theorem odd_handle (g n : ℕ) :
    OddPolynomial (n+1) (fun L => L.head! * handleSum g L.head! L.tail) := by
  let F (d : Fin (n+2) → ℕ) (L : List ℝ) :=
    L.head! * (coeff g d * block (rest fun i => d i.succ) L.tail *
      Moments.both (d 0) (d 1) L.head!)
  have he (d : Fin (n+2) → ℕ) : OddPolynomial (n+1) (F d) :=
    ((odd_block (rest_length _)).scale _).both _ _
  refine (odd_sum (WP.degreeTuples g (n+2)) F (fun d _ => he d)).congr ?_
  intro L hl
  have ht : L.tail.length = n := by rw [List.length_tail, hl, Nat.add_sub_cancel]
  rw [handle_blocks g _ _ ht, Finset.mul_sum]

theorem odd_edge (g : ℕ) {j : ℕ} (hj : j < n) :
    OddPolynomial (n+1) (fun L => L.head! * (L.tail[j]! *
      edgeSum g L.head! L.tail[j]! (L.tail.eraseIdx j))) := by
  let F (d : Fin (n-1+1) → ℕ) (L : List ℝ) :=
    coeff g d * (L.head! * (L.tail[j]! * (block (rest d) (L.tail.eraseIdx j) *
      Moments.single (d 0) L.head! L.tail[j]!)))
  have he (d : Fin (n-1+1) → ℕ) : OddPolynomial (n+1) (F d) :=
    (odd_single hj _ (rest_length _)).scale _
  refine (odd_sum (WP.degreeTuples g (n-1+1)) F (fun d _ => he d)).congr ?_
  intro L hl
  have ht : L.tail.length = n := by rw [List.length_tail, hl, Nat.add_sub_cancel]
  have hu : (L.tail.eraseIdx j).length = n - 1 := by
    rw [List.length_eraseIdx_of_lt (ht.symm ▸ hj), ht]
  rw [edge_blocks g _ _ _ hu, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by unfold F; ring

end Cutting.Numerical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
