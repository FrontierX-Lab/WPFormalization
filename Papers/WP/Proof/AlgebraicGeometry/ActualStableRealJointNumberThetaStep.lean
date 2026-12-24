import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberThetaBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberThetaEdges
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberOddStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaStep

/-! Recover the cutting law from numerical convolution in every stable genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting.Numerical

theorem test_step (g p : ℕ) (d : List ℕ) (m : ℕ)
    (hd : WP.deficit g (p :: d) ≤ m) (hb : cutBound g d.length ≤ m) :
    tested p d (fun x L => x * finiteStep g x L) =
      ∑ l ∈ Finset.range (m+1), kernelWeight l * natChildren g (p+l) d := by
  let f := fun x (L : List ℝ) =>
    x * ∑ j : Fin L.length, L.get j * edgeSum g x (L.get j) (L.eraseIdx j.val)
  let a := fun x (L : List ℝ) =>
    x * (1/2 * (if g = 0 then 0 else handleSum (g-1) x L))
  let b := fun x (L : List ℝ) => x * (1/2 * crossed g d.length x L)
  have he : tested p d (fun x L => x * finiteStep g x L) =
      tested p d (fun x L => f x L + a x L + b x L) := by
    refine extract_congr d fun L hl _ => pick_congr p fun x _ => ?_
    unfold f a b finiteStep crossed
    dsimp only
    rw [← hl,mul_add,mul_add x (1/2 * _),add_assoc]
  rw [he,test_add p d (fun x L => f x L + a x L) b,test_add p d f a]
  unfold f a b
  rw [tested_edges g p d m hd,probed_handle g p m d hb,probed_branches g p m d hb,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add,← mul_add]
  rfl

theorem lifted_test (g : ℕ) (h : CoeffLaw g) (p : ℕ) (d : List ℕ)
    (hc : 2 ≤ WP.complexity g (d.length + 1)) :
    extract (p :: d) (lifted g) = tested p d (fun x L => x * finiteStep g x L) := by
  let m := max (WP.deficit g (p :: d)) (cutBound g d.length)
  rw [extract_lifted,test_step g p d m (le_max_left _ _) (le_max_right _ _)]
  exact h p d hc _ (le_max_left _ _)

theorem law : Law paired := by
  apply finite_iff.mpr
  intro g x L hc _ _
  refine weightedStep_eq g L.length ?_ x L rfl
  rintro (_ | ⟨p,d⟩) hd
  · simp at hd
  have he : d.length = L.length := by simpa using hd
  rw [← extract_lifted]
  exact (lifted_test g (all_coeff g) p d (by rw [he]; exact hc)).symm

end Cutting.Numerical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
