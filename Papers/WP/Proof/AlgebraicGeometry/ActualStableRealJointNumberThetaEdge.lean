import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberSumTerms
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberExtraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberCoeffLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaMerge

/-! Numerical one-cuff slices are supported up to the prescribed deficit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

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

theorem merge_beyond (g p : ℕ) (d : List ℕ) (j : ℕ) (hj : j < d.length)
    (l : ℕ) (hl : WP.deficit g (p :: d) < l) :
    (if p + l + d[j]! = 0 then 0 else
      coeff g ((p + l + d[j]! - 1) :: d.eraseIdx j).get) = 0 := by
  rw [← nat_merge g (p+l) d j hj]
  apply entry_excess
  rw [merged_deficit g (p+l) (d.map Int.ofNat) j (by simpa using hj)]
  simp only [WP.PositiveConvolution.signedDeficit,List.length_cons,List.length_map,
    List.sum_cons,WP.sum_map_int]
  rw [WP.deficit,List.length_cons,List.sum_cons,WP.dimension] at hl
  omega

theorem extract_edgeFront (g k : ℕ) (d : List ℕ) :
    extract d (edgeFront g k) = coeff g (k :: d).get := extract_lifted g (k :: d)

theorem tested_edge (g p : ℕ) (d : List ℕ) (j : ℕ) (hj : j < d.length)
    (m : ℕ) (hm : WP.deficit g (p :: d) ≤ m) :
    tested p d (fun x L => x * (L[j]! * edgeSum g x L[j]! (L.eraseIdx j))) =
      ∑ l ∈ range (m+1), kernelWeight l * ((2 * (d[j]! : ℝ) + 1) *
        (if p + l + d[j]! = 0 then 0 else
          coeff g ((p + l + d[j]! - 1) :: d.eraseIdx j).get)) := by
  let B := WP.dimension g d.length + (p + m + d[j]!)
  let I := range (B+1)
  let F (k : ℕ) (y : ℝ) := pick p (fun x => x * (y * Moments.single k x y))
  let A (k : ℕ) (L : List ℝ) := F k L[j]! * edgeFront g k (L.eraseIdx j)
  have H (L : List ℝ) (hl : L.length = d.length) :
      pick p (fun x => x * (L[j]! * edgeSum g x L[j]! (L.eraseIdx j))) =
        ∑ k ∈ I, A k L := by
    have hb : WP.dimension g ((L.eraseIdx j).length + 1) ≤ B := by
      rw [List.length_eraseIdx_of_lt (by omega : j < L.length),hl,
        Nat.sub_add_cancel (by omega)]
      exact Nat.le_add_right _ _
    simp_rw [edge_front_sum g B (L.eraseIdx j) hb]
    rw [pick_sum p I (fun k x => x * (L[j]! * Moments.single k x L[j]!) *
      edgeFront g k (L.eraseIdx j))]
    exact sum_congr rfl fun k _ => pick_factor _ _ (fun x => x * (L[j]! *
      Moments.single k x L[j]!))
  rw [tested,extract_congr d (fun L hl _ => H L hl),extract_sum d I A]
  refine Eq.trans (sum_congr rfl fun k _ => ?_)
    (merge_pick_sum p d[j]! m B (Nat.le_add_left _ _)
      (fun k => coeff g (k :: d.eraseIdx j).get)
      (fun l hl => merge_beyond g p d j hj l (hm.trans_lt hl)))
  unfold A
  rw [extract_erase _ _ hj (F k) (edgeFront g k),extract_edgeFront]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
