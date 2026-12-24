import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberOddSeparated

/-! Extracted numerical coefficients determine the weighted recurrence at all lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting.Numerical

variable {g n : ℕ} {f k : List ℝ → ℝ}

def weightedStep (g : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: L => x * finiteStep g x L

theorem odd_weightedStep (g n : ℕ) : OddPolynomial (n+1) (weightedStep g) := by
  let E (j : ℕ) (M : List ℝ) := M.head! * (M.tail[j]! *
    edgeSum g M.head! M.tail[j]! (M.tail.eraseIdx j))
  let H (M : List ℝ) := M.head! * (if g = 0 then 0 else handleSum (g-1) M.head! M.tail)
  let S (k : ℕ) (I : Finset ℕ) (M : List ℝ) := M.head! * pairSum k (g-k) M.head!
    (choose (fun i => decide (i ∈ I)) M.tail) (choose (fun i => !decide (i ∈ I)) M.tail)
  have he := odd_sum (n := n+1) (Finset.range n) E
    (fun _ hj => odd_edge g (Finset.mem_range.mp hj))
  have hh : OddPolynomial (n+1) H := by
    by_cases hg : g = 0
    · simpa [H, hg] using odd_zero (n+1)
    simpa [H, hg] using odd_handle (g-1) n
  have hs := odd_sum (n := n+1) (Finset.range (g+1))
    (fun k M => ∑ I ∈ (Finset.range n).powerset, S k I M)
    (fun k _ => odd_sum _ (S k) (fun I _ => odd_pair k (g-k) n _))
  refine (he.add ((hh.scale (1/2)).add (hs.scale (1/2)))).congr ?_
  rintro (_ | ⟨x,L⟩) hl
  · simp at hl
  have ht : L.length = n := by simpa using hl
  subst n
  rw [weightedStep, finiteStep, mul_add, Finset.mul_sum, mul_add,
    mul_left_comm x (1/2), mul_left_comm x (1/2)]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun j => E j (x :: L))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E, List.head!_cons, List.tail_cons, getElem!_pos L j.val j.isLt]
    rfl
  simp only [H, S, Finset.mul_sum, List.head!_cons, List.tail_cons]

theorem weightedStep_eq (g n : ℕ)
    (h : ∀ d : List ℕ, d.length = n+1 → extract d (weightedStep g) = coeff g d.get)
    (x : ℝ) (L : List ℝ) (hl : L.length = n) :
    lifted g (x :: L) = x * finiteStep g x L := by
  exact (odd_lifted g (n+1)).ext (odd_weightedStep g n)
    (fun d hd => (extract_lifted g d).trans (h d hd).symm) (x :: L) (by simp [hl])

end Cutting.Numerical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
