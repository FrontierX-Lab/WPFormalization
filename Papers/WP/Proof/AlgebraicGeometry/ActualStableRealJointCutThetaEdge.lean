import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaMerge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExtraction

/-! The weighted one-cuff term reads precisely the shifted labelled merge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open Finset

open Leading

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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
