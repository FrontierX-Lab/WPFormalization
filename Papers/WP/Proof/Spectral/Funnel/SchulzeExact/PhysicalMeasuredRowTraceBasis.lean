import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The trace paired in the full signed end basis agrees with the same
absolutely summable pairing in the compact band basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace
open scoped ENNReal lp

namespace WP.V5.Spectral.SchulzeExact

variable {H E I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace H] in
private theorem actual_hilbert_basis_norm_square_sum (e : HilbertBasis I ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (e i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (e.repr x)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,e.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

set_option maxHeartbeats 800000 in
-- The two iterated Parseval sums elaborate in distinct Hilbert universes.
/-- The two actual Hilbert–Schmidt rows admit cyclic rearrangement
between their original compact and full-end Hilbert bases. -/
theorem physical_measured_row_trace_swap
    (e : HilbertBasis I ℂ H) (f : HilbertBasis J ℂ E) (A B : E →L[ℂ] H)
    (hA : Summable (fun j => ‖A (f j)‖ ^ 2)) (hB : Summable (fun j => ‖B (f j)‖ ^ 2)) :
    (∑' i, inner ℂ (e i) (B (A.adjoint (e i)))) =
      ∑' j, inner ℂ (A (f j)) (B (f j)) := by
  let P (j : J) (i : I) := inner ℂ (A (f j)) (e i) * inner ℂ (e i) (B (f j))
  let Q (p : J × I) := (‖inner ℂ (A (f p.1)) (e p.2)‖ ^ 2 +
    ‖inner ℂ (e p.2) (B (f p.1))‖ ^ 2) / 2
  have hQrow (j : J) : HasSum (fun i => Q (j,i)) ((‖A (f j)‖ ^ 2 + ‖B (f j)‖ ^ 2) / 2) := by
    have hFirst : HasSum (fun i => ‖inner ℂ (A (f j)) (e i)‖ ^ 2) (‖A (f j)‖ ^ 2) := by
      simpa only [norm_inner_symm (A (f j))] using actual_hilbert_basis_norm_square_sum e (A (f j))
    exact (hFirst.add (actual_hilbert_basis_norm_square_sum e (B (f j)))).div_const _
  have hQ : Summable Q := by
    apply (summable_prod_of_nonneg (fun _ => by dsimp only [Q]; positivity)).2
    refine ⟨fun j => (hQrow j).summable,?_⟩
    have hSumFn : (fun j => ∑' i, Q (j,i)) =
        fun j => (‖A (f j)‖ ^ 2 + ‖B (f j)‖ ^ 2) / 2 := funext fun j => (hQrow j).tsum_eq
    rw [hSumFn]
    exact (hA.add hB).div_const _
  have hAbs : Summable (fun p : J × I => ‖P p.1 p.2‖) := by
    refine hQ.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    dsimp only [P,Q]
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖inner ℂ (A (f p.1)) (e p.2)‖ -
      ‖inner ℂ (e p.2) (B (f p.1))‖)]
  have hCol (i : I) : HasSum (fun j => P j i) (inner ℂ (e i) (B (A.adjoint (e i)))) := by
    have h := f.hasSum_inner_mul_inner (B.adjoint (e i)) (A.adjoint (e i))
    rw [B.adjoint_inner_left] at h
    refine h.congr_fun fun j => ?_
    simp only [P,B.adjoint_inner_left,A.adjoint_inner_right,mul_comm]
  have hComm : (∑' j, ∑' i, P j i) = ∑' i, ∑' j, P j i :=
    ((show Summable (Function.uncurry P) from hAbs.of_norm).tsum_comm).symm
  calc
    _ = ∑' i, ∑' j, P j i := tsum_congr (fun i => (hCol i).tsum_eq.symm)
    _ = ∑' j, ∑' i, P j i := hComm.symm
    _ = _ := tsum_congr (fun j => (e.hasSum_inner_mul_inner (A (f j)) (B (f j))).tsum_eq)

end WP.V5.Spectral.SchulzeExact
