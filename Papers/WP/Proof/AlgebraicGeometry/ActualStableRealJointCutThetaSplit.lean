import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaHandle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Extract both independent components of an ordered split. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def branch (g k a : ℕ) (d : List ℕ) (q : ℕ → Bool) :=
  ∑ u ∈ Finset.range (a-1), coeff k (u :: choose q d).get *
    coeff (g-k) ((a-2-u) :: choose (fun i => !q i) d).get

theorem cross_test (g k p m : ℕ) (d : List ℕ) (h : cutBound g d.length ≤ m) (hk : k ≤ g)
    (q : ℕ → Bool) :
    tested p d (fun x L => x * pairSum k (g-k) x (choose q L) (choose (fun i => !q i) L)) =
      ∑ l ∈ Finset.range (m+1), kernelWeight l * branch g k (p+l) d q := by
  let f := fun (a j : ℕ) (L : List ℝ) => pick j fun t => lifted a (t :: L)
  let G := fun (a j : ℕ) (L : List ℝ) =>
    f k j (choose q L) * f (g-k) (a-2-j) (choose (fun i => !q i) L)
  let H := fun (l : ℕ) (L : List ℝ) =>
    kernelWeight l * ∑ j ∈ Finset.range (p+l-1), G (p+l) j L
  unfold tested
  refine Eq.trans (extract_congr d (a := fun L => ∑ l ∈ Finset.range (m+1), H l L) ?_) ?_
  · intro L hl _
    have hb (z : ℕ → Bool) (r : ℕ) (hr : r ≤ g) : cutBound r (choose z L).length ≤ m := by
      have := chosen_bound z L
      unfold cutBound at *
      omega
    rw [pair_pick_cross k (g-k) p m _ _ (hb q k hk) (hb _ _ (Nat.sub_le _ _))]
    simp only [pick_factor,pick_const,H,G,f]
  rw [extract_sum d _ H]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold H
  rw [extract_const,extract_sum d _ (G (p+l)),branch]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold G
  rw [extract_partition d q (f k j) (f (g-k) (p+l-2-j))]
  exact congrArg₂ (· * ·) (extract_lifted k (j :: choose q d))
    (extract_lifted (g-k) ((p+l-2-j) :: choose (fun i => !q i) d))

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
