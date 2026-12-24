import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSumTerms
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The separated pieces have two independent degree indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def pairSum (g h : ℕ) (x : ℝ) (A B : List ℝ) :=
  ∑ d ∈ WP.degreeTuples g (A.length + 1), ∑ e ∈ WP.degreeTuples h (B.length + 1),
    (oneCoeff g A d * oneCoeff h B e) * Moments.both (d 0) (e 0) x

theorem pair_integral (g h : ℕ) {x : ℝ} (hx : 0 < x) (A B : List ℝ) :
    (∫ t, ∫ s, (lifted g (t :: A) * lifted h (s :: B)) * fourMarkedNormalizedGap x 0 (t+s)
      ∂ray ∂ray) = pairSum g h x A B := by
  let I := WP.degreeTuples g (A.length + 1)
  let J := WP.degreeTuples h (B.length + 1)
  have e := Moments.both_sum hx (I ×ˢ J) (fun q => oneCoeff g A q.1 * oneCoeff h B q.2)
    (fun q => q.1 0) (fun q => q.2 0)
  have hh (t s : ℝ) : lifted g (t :: A) * lifted h (s :: B) =
      ∑ q ∈ I ×ˢ J, oneCoeff g A q.1 * oneCoeff h B q.2 *
        (M (2 * q.1 0 + 1) t * M (2 * q.2 0 + 1) s) := by
    rw [lifted_one,lifted_one,Finset.sum_product,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  simp_rw [hh]
  exact e.trans (Finset.sum_product _ _ _)

theorem separated_eq (g k : ℕ) (p : ℕ → Bool) {x : ℝ} (hx : 0 < x) (L : List ℝ) :
    L.prod * splitTerm paired g k p x L =
      pairSum k (g-k) x (choose p L) (choose (fun i => !p i) L) := by
  rw [← pair_integral _ _ hx,splitTerm,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [lifted,lifted,List.prod_cons,List.prod_cons,choose_prod p L]
    ring

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
