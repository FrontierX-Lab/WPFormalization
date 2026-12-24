import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaPick
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSumTerms

/-! Isolate the varying cut label in an actual finite edge sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open Finset

open Leading

def edgeFront (g k : ℕ) (L : List ℝ) := pick k (fun t => lifted g (t :: L))

theorem edge_front_sum (g B : ℕ) (L : List ℝ)
    (hB : WP.dimension g (L.length + 1) ≤ B) (x y : ℝ) :
    x * (y * edgeSum g x y L) =
      ∑ k ∈ range (B+1), x * (y * Moments.single k x y) * edgeFront g k L := by
  let I := WP.degreeTuples g (L.length + 1)
  let f (d : Fin (L.length+1) → ℕ) (x : ℝ) := oneCoeff g L d * D (d 0) x
  have he (k : ℕ) : edgeFront g k L =
      ∑ d ∈ I, oneCoeff g L d * (if d 0 = k then 1 else 0) := by
    unfold edgeFront
    simp_rw [lifted_one]
    refine (pick_sum k I f).trans (sum_congr rfl fun d _ => ?_)
    unfold f
    rw [pick_const,pick_D]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  rw [edgeSum,mul_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h : d 0 ≤ B :=
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ 0)).trans
      (((WP.mem_degreeTuples_iff _ _ _).mp hd).trans hB)
  rw [sum_eq_single_of_mem (d 0) (mem_range_succ_iff.mpr h)]
  · rw [ite_eq_left rfl]
    ring
  intro i _ hi
  rw [ite_eq_right hi.symm,mul_zero,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
