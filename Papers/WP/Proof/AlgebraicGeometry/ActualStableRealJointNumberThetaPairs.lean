import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberFiniteLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaCross

/-! Pair extraction for the numerical bracket and its products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting.Numerical

open Finset

theorem handle_pick (g p m : ℕ) (L : List ℝ) (hb : cutBound g L.length ≤ m) :
    pick p (fun x => x * handleSum g x L) =
      ∑ l ∈ range (m+1), kernelWeight l *
        ∑ k ∈ range (p+l-1), pick (p+l-2-k) (fun s =>
          pick k (fun t => lifted g (t :: s :: L))) := by
  refine pick_cut_pair (WP.degreeTuples g (L.length+2)) (twoCoeff g L)
    (fun d => d 0) (fun d => d 1) p m ?_ _ (lifted_two g L)
  intro d hd
  have h := tuple_bound hd 0
  have k := tuple_bound hd 1
  unfold cutBound at hb
  omega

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

end Cutting.Numerical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
