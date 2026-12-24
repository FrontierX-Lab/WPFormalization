import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaPairSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The same coefficient probe for two independent sets of markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Finset

theorem pair_pick_cross (g h p m : ℕ) (A B : List ℝ)
    (ha : cutBound g A.length ≤ m) (hb : cutBound h B.length ≤ m) :
    pick p (fun x => x * pairSum g h x A B) =
      ∑ l ∈ range (m+1), kernelWeight l *
        ∑ k ∈ range (p+l-1), pick (p+l-2-k) (fun s =>
          pick k (fun t => lifted g (t :: A) * lifted h (s :: B))) := by
  let I := WP.degreeTuples g (A.length + 1)
  let J := WP.degreeTuples h (B.length + 1)
  have hi : ∀ q ∈ I ×ˢ J, q.1 0 + q.2 0 + 2 ≤ m := by
    intro q hq
    have hu := tuple_bound (mem_product.mp hq).1 0
    have hv := tuple_bound (mem_product.mp hq).2 0
    unfold cutBound at ha hb
    omega
  have hh (t s : ℝ) : lifted g (t :: A) * lifted h (s :: B) =
      ∑ q ∈ I ×ˢ J, oneCoeff g A q.1 * oneCoeff h B q.2 *
        (D (q.1 0) t * D (q.2 0) s) := by
    rw [lifted_one,lifted_one,sum_product,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    change oneCoeff g A d * D (d 0) t * (oneCoeff h B f * D (f 0) s) = _
    ring
  refine Eq.trans ?_ (pick_cut_pair (I ×ˢ J)
    (fun q => oneCoeff g A q.1 * oneCoeff h B q.2) (fun q => q.1 0) (fun q => q.2 0)
    p m hi _ hh)
  apply pick_congr
  intro x _
  rw [sum_product]
  rfl

theorem chosen_bound {α : Type} [Inhabited α] (q : ℕ → Bool) (L : List α) :
    (Leading.choose q L).length ≤ L.length := by
  unfold Leading.choose
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_range

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
