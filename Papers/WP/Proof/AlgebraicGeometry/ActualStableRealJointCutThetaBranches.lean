import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Sum every labelled partition, then put the convolution index on the outside. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def branches (g a : ℕ) (d : List ℕ) :=
  ∑ u ∈ Finset.range (a-1), ∑ k ∈ Finset.range (g+1),
    ∑ I ∈ (Finset.range d.length).powerset,
      coeff k (u :: choose (fun i => decide (i ∈ I)) d).get *
      coeff (g-k) ((a-2-u) :: choose (fun i => !decide (i ∈ I)) d).get

def crossed (g n : ℕ) (x : ℝ) (L : List ℝ) :=
  ∑ k ∈ Finset.range (g+1), ∑ I ∈ (Finset.range n).powerset,
    pairSum k (g-k) x (choose (fun i => decide (i ∈ I)) L)
      (choose (fun i => !decide (i ∈ I)) L)

theorem branches_eq (g a : ℕ) (d : List ℕ) :
    (∑ k ∈ Finset.range (g+1), ∑ I ∈ (Finset.range d.length).powerset,
      branch g k a d (fun i => decide (i ∈ I))) = branches g a d := by
  unfold branches branch
  rw [Finset.sum_comm (s := Finset.range (a-1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_comm

theorem probed_branches (g p m : ℕ) (d : List ℕ) (h : cutBound g d.length ≤ m) :
    tested p d (fun x L => x * (1 / 2 * crossed g d.length x L)) =
      ∑ l ∈ Finset.range (m+1), kernelWeight l * (1 / 2 * branches g (p+l) d) := by
  let f := fun (k : ℕ) (I : Finset ℕ) (x : ℝ) (L : List ℝ) =>
    x * pairSum k (g-k) x (choose (fun i => decide (i ∈ I)) L)
      (choose (fun i => !decide (i ∈ I)) L)
  let A := (Finset.range d.length).powerset
  have he (x : ℝ) (L : List ℝ) :
      x * (1/2 * crossed g d.length x L) =
        1/2 * ∑ k ∈ Finset.range (g+1), ∑ I ∈ A, f k I x L := by
    rw [mul_left_comm]
    simp only [crossed,f,Finset.mul_sum,A]
  simp_rw [he]
  have hc (w : ℝ → List ℝ → ℝ) :
      tested p d (fun x L => 1/2 * w x L) = 1/2 * tested p d w := by
    simp only [tested,pick_const,extract_const]
  rw [hc (fun x L => ∑ k ∈ Finset.range (g+1), ∑ I ∈ A, f k I x L),
    tested_sum p d _ (fun k x L => ∑ I ∈ A, f k I x L)]
  simp only [tested_sum p d A (f _)]
  simp_rw [← branches_eq,mul_left_comm (kernelWeight _) (1/2 : ℝ)]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (m+1))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm (s := Finset.range (m+1))]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact cross_test g k p m d h (Finset.mem_range_succ_iff.mp hk)
    (fun i => decide (i ∈ I))

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
