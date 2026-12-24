import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberThetaEdge

/-! Numerical convolution over the complete list of surviving labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

theorem tested_edges (g p : ℕ) (d : List ℕ)
    (m : ℕ) (hm : WP.deficit g (p :: d) ≤ m) :
    tested p d (fun x L =>
      x * ∑ j : Fin L.length, L.get j * edgeSum g x (L.get j) (L.eraseIdx j.val)) =
      ∑ l ∈ range (m+1), kernelWeight l *
        ∑ j ∈ range d.length, (2 * (d[j]! : ℝ) + 1) *
          (if p + l + d[j]! = 0 then 0 else
            coeff g ((p + l + d[j]! - 1) :: d.eraseIdx j).get) := by
  let f (j : ℕ) (x : ℝ) (L : List ℝ) := x * (L[j]! * edgeSum g x L[j]! (L.eraseIdx j))
  have he (L : List ℝ) (hl : L.length = d.length) (x : ℝ) :
      x * (∑ j : Fin L.length, L.get j * edgeSum g x (L.get j) (L.eraseIdx j.val)) =
        ∑ j ∈ range d.length, f j x L := by
    rw [← hl,← Fin.sum_univ_eq_sum_range (fun j => f j x L),mul_sum]
    exact sum_congr rfl fun j _ => by rw [show L.get j = L[j.val]! by
      rw [getElem!_pos L j.val j.isLt]; rfl]
  calc
    _ = tested p d (fun x L => ∑ j ∈ range d.length, f j x L) :=
      extract_congr d (fun L hl _ => pick_congr p (fun x _ => he L hl x))
    _ = _ := by
      rw [tested_sum p d _ f]
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j hj => tested_edge g p d j (mem_range.mp hj) m hm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
